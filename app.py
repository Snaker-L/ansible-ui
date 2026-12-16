"""Ansible-UI - schlanke deutsche Weboberflaeche fuer Ansible mit Maschinenliste.

Daten (Volume /data):
  hosts.json        Maschinen (Name, Adresse, Gruppe, Benutzer, Port, aktiv, Notiz)
  status.json       letzter Ping / Fakten-Zeitpunkt je Maschine
  facts/<name>.json gesammelte Ansible-Fakten
  secrets.json      Zugangsprofile + Standardprofil je Gruppe (0600, Passwoerter werden nie angezeigt)
  auth.json         Hash des Admin-Passworts (0600)
  ssh/id_ed25519    SSH-Schluessel fuer Linux (oeffentlicher Teil in den Einstellungen)
  playbooks/*.yml   Playbooks
  runs/             Protokolle aller Laeufe
  settings.json     Einstellungen (naechtliche Update-Pruefung)
"""
import base64
import datetime
import hashlib
import hmac
import ipaddress
import json
import os
import re
import secrets
import smtplib
import socket
import ssl
import struct
from email.message import EmailMessage
from concurrent.futures import ThreadPoolExecutor
import subprocess
import sys
import time
import tempfile
import threading
import urllib.error
import urllib.parse
import urllib.request
import uuid
from functools import wraps

import yaml
from flask import Flask, abort, flash, has_request_context, redirect, render_template, request, session, url_for
from werkzeug.security import check_password_hash, generate_password_hash
from jinja2 import DictLoader

__version__ = "1.4.26"

DATA = os.environ.get("DATA_DIR", "/data")
# Update-Hinweis: GitHub-Repo "besitzer/name" (leer = keine Pruefung), optional Token fuer private Repos
UPDATE_REPO = os.environ.get("ANSIBLE_UI_UPDATE_REPO", "").strip()
UPDATE_TOKEN = os.environ.get("ANSIBLE_UI_UPDATE_TOKEN", "").strip()
ADMIN_USER = os.environ.get("ADMIN_USER", "admin")
ADMIN_PASSWORD = os.environ.get("ADMIN_PASSWORD", "")
NAME_RE = re.compile(r"^[A-Za-z0-9][A-Za-z0-9._-]{0,62}$")
ADDR_RE = re.compile(r"^[A-Za-z0-9][A-Za-z0-9._:-]{0,252}$")
PB_RE = re.compile(r"^[A-Za-z0-9][A-Za-z0-9._-]{0,80}\.ya?ml$")
PID_RE = re.compile(r"^[a-z0-9][a-z0-9-]{0,40}$")
USER_RE = re.compile(r"^[A-Za-z0-9._@\\$-]{1,64}$")
GROUPS = ("linux", "windows")
DEFAULT_LOCATIONS = [
    {"name": "Standard", "nets": []},
]
LOCNAME_RE = re.compile(r"^[^<>\"'&/\\]{1,40}$")
NET_RE = re.compile(r"^[0-9]{1,3}(\.[0-9]{1,3}){0,3}\.?$")

app = Flask(__name__)
app.secret_key = os.environ.get("SECRET_KEY") or secrets.token_hex(32)
app.config.update(SESSION_COOKIE_HTTPONLY=True, SESSION_COOKIE_SAMESITE="Lax")
LOCK = threading.RLock()


# ---------------------------------------------------------------- Speicher
def p(*parts):
    return os.path.join(DATA, *parts)


def load(name, default):
    try:
        with open(p(name)) as f:
            return json.load(f)
    except (FileNotFoundError, json.JSONDecodeError):
        return default


def save(name, obj, mode=0o644):
    with LOCK:
        tmp = p(name + ".tmp")
        with open(tmp, "w") as f:
            json.dump(obj, f, indent=1, ensure_ascii=False)
        os.chmod(tmp, mode)
        os.replace(tmp, p(name))


def locations():
    """Standorte in Anzeige-Reihenfolge: [{"name", "nets": [Netz-Praefixe]}]."""
    with LOCK:
        locs = load("locations.json", None)
        if not locs:
            locs = [dict(x) for x in DEFAULT_LOCATIONS]
            save("locations.json", locs)
        return locs


def loc_names():
    return [x["name"] for x in locations()]


def addr_list(h):
    """Adressfeld -> Liste ("192.168.1.10, 192.168.1.11" = LAN, dann WLAN)."""
    return [a for a in re.split(r"[,;\s]+", h.get("address") or "") if a]


def default_port(h):
    return int(h.get("port") or (5985 if h.get("group") == "windows" else 22))


def tcp_ok(addr, port, timeout=1.5):
    try:
        with socket.create_connection((addr, port), timeout=timeout):
            return True
    except OSError:
        return False


def pick_addresses(hs):
    """Fuer Maschinen mit mehreren Adressen: alle gleichzeitig kurz pruefen, die erste erreichbare (in der eingetragenen
    Reihenfolge) nehmen. Ergebnis {name: (adresse, erreicht)}; wird in status.json als "via" vermerkt."""
    multi = [h for h in hs if len(addr_list(h)) > 1]
    if not multi:
        return {}
    jobs = [(h, a) for h in multi for a in addr_list(h)]
    with ThreadPoolExecutor(max_workers=min(32, len(jobs))) as ex:
        ok = dict(zip([(h["name"], a) for h, a in jobs], ex.map(lambda x: tcp_ok(x[1], default_port(x[0])), jobs)))
    out = {}
    for h in multi:
        hit = next((a for a in addr_list(h) if ok[(h["name"], a)]), None)
        out[h["name"]] = (hit or addr_list(h)[0], bool(hit))
    with LOCK:
        st = load("status.json", {})
        for n, (a, reached) in out.items():
            st.setdefault(n, {})["via"] = {"addr": a, "ok": reached, "time": now()}
        save("status.json", st)
    return out


def guess_location(h):
    """Standort aus Adresse bzw. Namen ableiten (fuer Maschinen ohne gesetzten Standort)."""
    locs = locations()
    addr = (addr_list(h) or [""])[0]
    text = (addr + " " + h.get("name", "")).lower()
    if valid_ip(addr):  # Netze aus dem Netzplan mit Standort
        n = net_of(addr, [x for x in load("ipplan.json", {}).get("nets", []) if x.get("location") in [y["name"] for y in locs]])
        if n:
            return n["location"]
    best = ""
    for x in locs:  # laengstes passendes Netz gewinnt
        for net in x.get("nets", []):
            if addr.startswith(net) and len(net) > len(best):
                best, site = net, x["name"]
    if best:
        return site
    for x in locs[1:]:
        if x["name"].lower() in text:
            return x["name"]
    return locs[0]["name"]


def slugify(text):
    """Technischen Namen (Ansible-Hostname) aus einem Anzeigenamen bilden."""
    s = text.lower()
    for a, b in (("ä", "ae"), ("ö", "oe"), ("ü", "ue"), ("ß", "ss")):
        s = s.replace(a, b)
    s = re.sub(r"[^a-z0-9._-]+", "-", s)
    s = re.sub(r"-{2,}", "-", s).strip("-._")
    return s[:63]


def display_name(h):
    return h.get("display") or h.get("name", "")


def loc_index(loc):
    names = loc_names()
    return names.index(loc) if loc in names else len(names)


def hosts():
    with LOCK:
        h = load("hosts.json", None)
        if h is None:
            with open("/app/seed.json") as f:
                h = json.load(f)["hosts"]
            save("hosts.json", h)
        if any(not x.get("location") for x in h):
            for x in h:
                x["location"] = x.get("location") or guess_location(x)
            save("hosts.json", h)
        return sorted(h, key=lambda x: (loc_index(x.get("location")), not x.get("enabled", True), x["group"], display_name(x).lower()))


def host(name):
    for h in hosts():
        if h["name"] == name:
            return h
    abort(404)


def now():
    return datetime.datetime.now().strftime("%Y-%m-%d %H:%M:%S")


def facts_of(name):
    try:
        with open(p("facts", name + ".json")) as f:
            return json.load(f)
    except (FileNotFoundError, json.JSONDecodeError):
        return {}


def summary(f):
    if not f:
        return {}
    if f.get("ansible_os_family") == "Windows" or "ansible_os_name" in f:
        os_name = f.get("ansible_os_name") or f.get("ansible_distribution", "")
    else:
        os_name = " ".join(x for x in (f.get("ansible_distribution"), f.get("ansible_distribution_version")) if x)
    mem = f.get("ansible_memtotal_mb")
    up = f.get("ansible_uptime_seconds")
    return {
        "os": os_name,
        "kernel": f.get("ansible_kernel", ""),
        "hostname": f.get("ansible_fqdn") or f.get("ansible_hostname", ""),
        "ips": ", ".join(x for x in f.get("ansible_all_ipv4_addresses", []) if not x.startswith("172.")),
        "cpu": f.get("ansible_processor_vcpus") or f.get("ansible_processor_cores") or "",
        "ram": f"{round(mem / 1024, 1)} GB" if mem else "",
        "uptime": f"{int(up) // 86400} T {int(up) % 86400 // 3600} h" if up else "",
        "virt": f.get("ansible_virtualization_type", ""),
        "arch": f.get("ansible_architecture", ""),
    }


# ---------------------------------------------------------------- Zugangsprofile
def blank_profile(kind):
    return {"id": "", "name": "", "type": kind, "user": "", "auth": "key" if kind == "linux" else "password",
            "password": "", "become": "sudo" if kind == "linux" else "none", "become_user": "root",
            "become_password": "", "transport": "ntlm"}


def profiles_data():
    """Zugangsprofile und Standardprofil je Gruppe; uebernimmt beim ersten Aufruf die alten Einzel-Einstellungen."""
    with LOCK:
        sec = load("secrets.json", {})
        if "profiles" not in sec:
            lin = blank_profile("linux")
            lin.update(id="linux-standard", name="Linux Standard (SSH-Schlüssel)",
                       become_password=sec.get("become_password", ""))
            win = blank_profile("windows")
            win.update(id="windows-standard", name="Windows Standard", user=sec.get("win_user", ""),
                       password=sec.get("win_password", ""), transport=sec.get("win_transport") or "ntlm")
            sec = {"profiles": [lin, win], "defaults": {"linux": "linux-standard", "windows": "windows-standard"}}
            save("secrets.json", sec, 0o600)
        return sec


def profile_for(h, sec=None):
    sec = sec or profiles_data()
    pid = h.get("profile") or sec["defaults"].get(h["group"])
    return next((x for x in sec["profiles"] if x["id"] == pid), None)


def profile_label(pr):
    if not pr:
        return "kein Profil"
    if pr["type"] == "windows":
        return f'{pr["user"] or "?"} (WinRM {pr["transport"]})'
    login = "Schlüssel" if pr["auth"] == "key" else "Passwort"
    rights = {"none": "", "sudo": " → sudo", "su": " → su"}[pr["become"]]
    if pr["become"] != "none":
        rights += f' {pr["become_user"] or "root"}'
    return f'{pr["user"] or "Standardbenutzer"} ({login}){rights}'


# ---------------------------------------------------------------- Ansible
def write_inventory(hs=None):
    """Inventar mit Zugangsdaten je Maschine als temporaere Datei (0600); Aufrufer loescht sie.
    hs: eigene Maschinenliste (z. B. Kandidaten aus dem Netzwerkscan), sonst alle aktiven Maschinen."""
    sec = profiles_data()
    ssh_args = "-o StrictHostKeyChecking=no -o UserKnownHostsFile=/dev/null -o LogLevel=ERROR -o ConnectTimeout=10"
    inv = {"all": {"children": {
        "linux": {"hosts": {}, "vars": {"ansible_ssh_common_args": ssh_args, "ansible_python_interpreter": "auto_silent"}},
        "windows": {"hosts": {}, "vars": {
            "ansible_connection": "winrm",
            "ansible_winrm_server_cert_validation": "ignore",
            "ansible_winrm_operation_timeout_sec": 20,
            "ansible_winrm_read_timeout_sec": 30}},
    }}}
    act = [h for h in (hosts() if hs is None else hs) if h.get("enabled", True) and h.get("address")]
    chosen = pick_addresses(act)
    for h in act:
        pr = profile_for(h, sec) or blank_profile(h["group"])
        hv = {"ansible_host": chosen[h["name"]][0] if h["name"] in chosen else addr_list(h)[0]}
        if h.get("port"):
            hv["ansible_port"] = int(h["port"])
        user = h.get("user") or pr.get("user")
        if user:
            hv["ansible_user"] = user
        if h["group"] == "windows":
            hv["ansible_winrm_transport"] = pr.get("transport") or "ntlm"
            if pr.get("password"):
                hv["ansible_password"] = pr["password"]
        else:
            if pr.get("auth") == "password":
                hv["ansible_password"] = pr.get("password", "")
                hv["ansible_ssh_common_args"] = ssh_args + " -o PubkeyAuthentication=no -o PreferredAuthentications=password,keyboard-interactive"
            else:
                hv["ansible_ssh_private_key_file"] = p("ssh", "id_ed25519")
            if pr.get("become") in ("sudo", "su"):
                hv["ansible_become_method"] = pr["become"]
                hv["ansible_become_user"] = pr.get("become_user") or "root"
                if pr.get("become_password"):
                    hv["ansible_become_password"] = pr["become_password"]
        inv["all"]["children"][h["group"]]["hosts"][h["name"]] = hv
    fd, path = tempfile.mkstemp(prefix="inv-", suffix=".yml")
    with os.fdopen(fd, "w") as f:
        yaml.safe_dump(inv, f)
    os.chmod(path, 0o600)
    return path


def new_run(kind, target, title, names=None):
    rid = datetime.datetime.now().strftime("%Y%m%d-%H%M%S-") + uuid.uuid4().hex[:4]
    with LOCK:
        runs = load("runs/index.json", [])
        runs.insert(0, {"id": rid, "kind": kind, "target": target, "title": title, "start": now(),
                        "end": None, "status": "laeuft", **({"hosts": list(names)} if names else {}),
                        "user": session.get("user", "") if has_request_context() else "automatisch"})
        save("runs/index.json", runs[:500])
    return rid


def finish_run(rid, status):
    with LOCK:
        runs = load("runs/index.json", [])
        for r in runs:
            if r["id"] == rid:
                r["status"], r["end"] = status, now()
        save("runs/index.json", runs)


def env_json():
    e = dict(os.environ)
    e.update(ANSIBLE_LOAD_CALLBACK_PLUGINS="1", ANSIBLE_STDOUT_CALLBACK="json")
    return e


def explain(raw):
    """Ansible-Fehlermeldung kuerzen (SSH-Warnungen raus) und einen deutschen Hinweis voranstellen."""
    lines = [x.strip() for x in str(raw).splitlines()
             if x.strip() and not x.strip().startswith(("Warning: Permanently added", "** WARNING"))]
    text = " ".join(lines).replace("Task failed: ", "").replace("Failed to connect to the host via ssh: ", "SSH: ")
    text = re.sub(r"Warning: Permanently added '[^']*' \([^)]*\) to the list of known hosts\.\s*", "", text).strip()
    hints = (("Permission denied", "Anmeldung abgelehnt – SSH-Schlüssel nicht eingetragen oder Benutzer/Passwort falsch. "),
             ("Connection timed out", "Keine Verbindung (Zeitüberschreitung) – Adresse, Port oder Firewall prüfen. "),
             ("Connection refused", "Port geschlossen – läuft SSH/WinRM auf dem angegebenen Port? "),
             ("No route to host", "Maschine nicht erreichbar (aus oder falsches Netz). "),
             ("credentials were rejected", "Windows-Anmeldung abgelehnt – Benutzer/Passwort im Profil prüfen. "),
             ("requires a password", "Kein Windows-Passwort – ein Zugangsprofil mit Benutzer und Passwort wählen. "),
             ("banner exchange", "Port offen, aber kein SSH-Dienst antwortet – ist das wirklich ein SSH-Server? "),
             ("Incorrect su password", "su-Passwort falsch. "),
             ("Fehler bei Authentifizierung", "su-/sudo-Passwort falsch oder fehlt im Profil. "),
             ("Authentication failure", "su-/sudo-Passwort falsch oder fehlt im Profil. "),
             ("Missing sudo password", "sudo verlangt ein Passwort – im Profil eintragen. "))
    hint = next((h for k, h in hints if k.lower() in text.lower()), "")
    return (hint + text)[:400]


def adhoc_job(rid, kind, names):
    """Ping oder Fakten fuer eine Liste von Maschinen; Ergebnis in status.json/facts."""
    inv = write_inventory()
    log = open(p("runs", rid + ".log"), "w")
    ok_all = True
    try:
        by_group = {}
        for n in names:
            h = host(n)
            by_group.setdefault(h["group"], []).append(n)
        for group, members in by_group.items():
            module = ("win_ping" if group == "windows" else "ping") if kind == "ping" else \
                     ("setup")
            if kind == "facts" and group == "windows":
                module = "ansible.windows.setup"
            cmd = ["ansible", ",".join(members), "-i", inv, "-m", module, "--forks", "10", "-T", "20"]
            log.write(f"$ ansible {','.join(members)} -m {module}\n")
            log.flush()
            r = subprocess.run(cmd, capture_output=True, text=True, env=env_json(), timeout=600)
            try:
                out = json.loads(r.stdout[r.stdout.index("{"):])
                results = out["plays"][0]["tasks"][0]["hosts"]
            except (ValueError, KeyError, IndexError):
                log.write(r.stdout[-5000:] + "\n" + r.stderr[-5000:] + "\n")
                ok_all = False
                results = {}
            with LOCK:
                st = load("status.json", {})
                for n in members:
                    res = results.get(n)
                    s = st.setdefault(n, {})
                    if res is None:
                        s.update(ping_ok=False, ping_time=now(), ping_msg="keine Antwort von Ansible")
                        ok_all = False
                        log.write(f"{n}: keine Antwort\n")
                        continue
                    bad = res.get("unreachable") or res.get("failed")
                    msg = explain(res.get("msg") or res.get("stderr") or "") if bad else "erreichbar"
                    s.update(ping_ok=not bad, ping_time=now(), ping_msg=msg)
                    log.write(f"{n}: {'FEHLER - ' + msg if bad else 'ok'}\n")
                    if bad:
                        ok_all = False
                    elif kind == "facts" and res.get("ansible_facts"):
                        with open(p("facts", n + ".json"), "w") as f:
                            json.dump(res["ansible_facts"], f, indent=1, default=str)
                        s["facts_time"] = now()
                save("status.json", st)
            log.flush()
    except Exception as ex:  # noqa: BLE001
        log.write(f"Fehler: {ex}\n")
        ok_all = False
    finally:
        log.close()
        os.unlink(inv)
        finish_run(rid, "ok" if ok_all else "Fehler")


# ---------------------------------------------------------------- Update-Pruefung
# Eingebautes Pruef-Playbook: sucht nur, installiert nichts. Linux: Paketverwaltung wird erkannt (apt, dnf/yum, zypper),
# Windows 10/11/Server: Windows Update im Suchmodus.
UPD_CHECK_PB = r"""
- name: Linux
  hosts: linux
  gather_facts: false
  strategy: free
  tasks:
    - name: Updates suchen (Linux)
      become: "{{ ansible_become_method is defined }}"
      changed_when: false
      ignore_errors: true
      ignore_unreachable: true
      register: upd_root
      ansible.builtin.shell: &upd_script |
        LC_ALL=C; export LC_ALL
        if command -v apt-get >/dev/null 2>&1; then
          echo "PM apt"
          timeout 180 apt-get update -qq >/dev/null 2>&1 || echo "WARN Paketlisten konnten nicht aktualisiert werden (Root-Rechte?) - Stand der letzten Aktualisierung"
          apt-get -s -o Debug::NoLocking=1 dist-upgrade 2>/dev/null | grep '^Inst ' | sed 's/^/APT /'
          [ -f /var/run/reboot-required ] && echo REBOOT
        elif command -v dnf >/dev/null 2>&1 || command -v yum >/dev/null 2>&1; then
          if command -v dnf >/dev/null 2>&1; then PM=dnf; else PM=yum; fi
          echo "PM $PM"
          $PM -q check-update 2>/dev/null | awk 'NF==3 && $1 ~ /\./ {print "RPM "$1" "$2" "$3}'
          $PM -q updateinfo list --security 2>/dev/null | awk 'NF>=3 {print "SEC "$3}'
          if command -v needs-restarting >/dev/null 2>&1; then
            needs-restarting -r >/dev/null 2>&1; [ $? -eq 1 ] && echo REBOOT
          fi
        elif command -v zypper >/dev/null 2>&1; then
          echo "PM zypper"
          timeout 180 zypper -q --non-interactive refresh >/dev/null 2>&1
          zypper -q --non-interactive lu 2>/dev/null | awk -F'|' 'NF>=6 && $1 ~ /v/ {gsub(/ /,"",$3); gsub(/ /,"",$4); gsub(/ /,"",$5); print "ZYP "$3" "$4" "$5}'
          zypper -q --non-interactive lp -g security 2>/dev/null | awk -F'|' 'NF>=5 && $1 !~ /Repository/ && $1 !~ /---/ {print "ZSEC"}'
          zypper -q needs-rebooting >/dev/null 2>&1; [ $? -eq 102 ] && echo REBOOT
        else
          echo "PM unbekannt"
        fi
        . /etc/os-release 2>/dev/null
        case "$ID" in
          debian|raspbian)
            NEW=$(python3 -c 'import urllib.request,re;t=urllib.request.urlopen("http://deb.debian.org/debian/dists/stable/Release",timeout=15).read(4000).decode();v=re.search(r"^Version: (\S+)",t,re.M);c=re.search(r"^Codename: (\S+)",t,re.M);print((v.group(1).split(".")[0] if v else "")+" "+(c.group(1) if c else ""))' 2>/dev/null)
            echo "REL $ID|$VERSION_ID|$VERSION_CODENAME|$NEW" ;;
          ubuntu)
            NEW=$(timeout 30 do-release-upgrade -c 2>/dev/null | sed -n "s/^New release '\(.*\)' available.*/\1/p")
            echo "REL ubuntu|$VERSION_ID|$VERSION_CODENAME|$NEW" ;;
          *)
            echo "REL $ID|$VERSION_ID|$VERSION_CODENAME|" ;;
        esac
        exit 0
    - name: Updates suchen ohne Root (Linux)
      when: upd_root is failed and not (upd_root.unreachable | default(false))
      changed_when: false
      ignore_errors: true
      ansible.builtin.shell: *upd_script
"""
# Windows: EINE Suche ueber alle Kategorien (jede Suche dauert Minuten); Funktionsupdates (Kategorie Upgrades)
# werden danach herausgefiltert. Laeuft als eigener Prozess parallel zu Linux.
UPD_CHECK_WIN_PB = r"""
- name: Windows
  hosts: windows
  gather_facts: false
  tasks:
    - name: Updates suchen (Windows)
      ignore_errors: true
      ignore_unreachable: true
      ansible.windows.win_updates:
        state: searched
        category_names: [SecurityUpdates, CriticalUpdates, UpdateRollups, Updates, Upgrades]
"""
UPD_TASKS = ("Updates suchen (Linux)", "Updates suchen (Windows)")
UPD_FALLBACK = "Updates suchen ohne Root (Linux)"
DISTRO_NAMES = {"debian": "Debian", "raspbian": "Raspberry Pi OS", "ubuntu": "Ubuntu"}


def parse_release(text):
    """REL-Zeile -> {"cur": "Debian 12 (bookworm)", "new": "Debian 13 (trixie)" oder ""}."""
    m = re.search(r"^REL ([^|]*)\|([^|]*)\|([^|]*)\|(.*)$", text, re.M)
    if not m:
        return None
    did, ver, code, new = (x.strip() for x in m.groups())
    name = DISTRO_NAMES.get(did, did.capitalize())
    cur = f"{name} {ver}" + (f" ({code})" if code else "")
    newer = ""
    if did in ("debian", "raspbian") and new:
        nv, _, ncode = new.partition(" ")
        try:
            if int(nv) > int(ver.split(".")[0]):
                newer = f"Debian {nv}" + (f" ({ncode})" if ncode else "")
        except ValueError:
            pass
    elif did == "ubuntu" and new:
        newer = f"Ubuntu {new}"
    return {"cur": cur, "new": newer}
UPD_MAX_ITEMS = 400


def parse_linux_updates(text):
    items, rpm_sec, zsec, reboot, pm, warn = [], [], 0, False, "", []
    for line in text.splitlines():
        line = line.rstrip()
        if line.startswith("PM "):
            pm = line[3:].strip()
        elif line == "REBOOT":
            reboot = True
        elif line.startswith("WARN "):
            warn.append(line[5:])
        elif line.startswith("APT Inst "):
            m = re.match(r"APT Inst (\S+) (?:\[(\S+)\] )?\((\S+) (.*?)\)", line)
            if m:
                items.append({"name": m[1], "from": m[2] or "neu", "to": m[3], "sec": "security" in m[4].lower()})
        elif line.startswith("RPM "):
            parts = line.split()
            if len(parts) >= 3:
                items.append({"name": parts[1].rsplit(".", 1)[0], "from": "", "to": parts[2], "sec": False})
        elif line.startswith("SEC "):
            rpm_sec.append(line[4:])
        elif line.startswith("ZYP "):
            parts = line.split()
            if len(parts) >= 4:
                items.append({"name": parts[1], "from": parts[2], "to": parts[3], "sec": False})
        elif line == "ZSEC":
            zsec += 1
    for it in items:  # dnf: Sicherheits-Updates kommen als NEVRA-Liste ("openssl-libs-1:3.0.7-27.el9.x86_64")
        if not it["sec"] and any(x.startswith(it["name"] + "-") for x in rpm_sec):
            it["sec"] = True
    security = max(sum(1 for x in items if x["sec"]), zsec)
    return {"pm": pm, "items": items, "count": len(items), "security": security, "reboot": reboot, "warn": " ".join(warn)}


def parse_windows_updates(res):
    items = []
    for u in (res.get("updates") or {}).values():
        kb = u.get("kb") or []
        cats = u.get("categories") or []
        items.append({"name": u.get("title", "?"), "from": "", "to": ("KB" + str(kb[0])) if kb else "",
                      "sec": any("security" in c.lower() or "sicherheit" in c.lower() for c in cats)})
    count = res.get("found_update_count", len(items))
    return {"pm": "Windows Update", "items": items, "count": count, "security": sum(1 for x in items if x["sec"]),
            "reboot": bool(res.get("reboot_required")), "warn": ""}


def _win_split(hr):
    """Windows-Suchergebnis in normale Updates und Funktionsupdates (Kategorie Upgrades) aufteilen."""
    ups = hr.get("updates") or {}
    feat = {k: v for k, v in ups.items() if any(str(c).lower() == "upgrades" for c in (v.get("categories") or []))}
    rest = {k: v for k, v in ups.items() if k not in feat}
    return {**hr, "updates": rest, "found_update_count": len(rest)}, {"updates": feat}


def updates_job(rid, names):
    """Updates suchen (installiert nichts); Ergebnis je Maschine in status.json -> upd.
    Linux und Windows laufen als zwei ansible-playbook-Prozesse gleichzeitig; wer fertig ist, wird sofort gespeichert."""
    inv = write_inventory()
    hs = {h["name"]: h for h in hosts()}
    win = [n for n in names if (hs.get(n) or {}).get("group") == "windows"]
    lin = [n for n in names if n not in win]
    log = open(p("runs", rid + ".log"), "w")
    log_lock = threading.Lock()
    oks = []
    log.write("$ Updates prüfen (nur suchen, nichts installieren): " + ", ".join(names) + "\n\n")
    log.flush()

    def part(pbtext, part_names, forks):
        fd, pb = tempfile.mkstemp(prefix="upd-", suffix=".yml")
        with os.fdopen(fd, "w") as f:
            f.write(pbtext)
        try:
            oks.append(_updates_part(inv, pb, part_names, forks, log, log_lock))
        except Exception as ex:  # noqa: BLE001
            with log_lock:
                log.write(f"Fehler: {ex}\n")
            oks.append(False)
        finally:
            os.unlink(pb)
    th = [threading.Thread(target=part, args=a, daemon=True) for a in
          ((UPD_CHECK_PB, lin, "25"), (UPD_CHECK_WIN_PB, win, "25")) if a[1]]
    try:
        for x in th:
            x.start()
        for x in th:
            x.join()
    finally:
        log.close()
        os.unlink(inv)
        finish_run(rid, "ok" if oks and all(oks) else "Fehler")


def _updates_part(inv, pb, names, forks, log, log_lock):
    ok_all = True
    cmd = ["ansible-playbook", "-i", inv, pb, "--limit", ",".join(names), "--forks", forks]
    r = subprocess.run(cmd, capture_output=True, text=True, env=env_json(), timeout=3600)
    try:
        out = json.loads(r.stdout[r.stdout.index("{"):])
    except ValueError:
        out = {}
        with log_lock:
            log.write(r.stdout[-5000:] + "\n" + r.stderr[-5000:] + "\n")
    res, fallback, feature = {}, {}, {}
    for play in out.get("plays", []):
        for t in play.get("tasks", []):
            tname = t.get("task", {}).get("name")
            if tname in UPD_TASKS:
                res.update(t.get("hosts", {}))
            elif tname == UPD_FALLBACK:
                fallback.update({k: v for k, v in t.get("hosts", {}).items() if not v.get("skipped")})
    for k, v in list(res.items()):
        if "updates" in v and not v.get("failed") and not v.get("unreachable"):
            res[k], feature[k] = _win_split(v)
    with LOCK, log_lock:
        st = load("status.json", {})
        for n in names:
            s = st.setdefault(n, {})
            prev = s.get("upd") or {}
            hr = res.get(n)
            root_err = ""
            fb = fallback.get(n)
            if hr is not None and hr.get("failed") and fb and not fb.get("failed"):
                # Root-Rechte (sudo/su) fehlgeschlagen, Pruefung ohne Root hat geklappt
                root_err = explain((hr.get("module_stdout") or "") + " " + (hr.get("msg") or ""))
                hr = fb
            if hr is None:
                u = {"ok": False, "msg": "keine Antwort von Ansible"}
            elif hr.get("unreachable") or hr.get("failed"):
                u = {"ok": False, "msg": explain(" ".join(x for x in (hr.get("module_stdout"), hr.get("msg"), hr.get("stderr"),
                                                                      hr.get("module_stderr")) if x))}
            elif "found_update_count" in hr or "updates" in hr:
                u = {"ok": True, **parse_windows_updates(hr)}
                fr = feature.get(n) or {}
                titles = [x.get("title", "") for x in (fr.get("updates") or {}).values()]
                u["release"] = {"cur": "", "new": titles[0] if titles else ""}
            else:
                u = {"ok": True, **parse_linux_updates(hr.get("stdout", "")), "release": parse_release(hr.get("stdout", ""))}
                if u["pm"] in ("", "unbekannt"):
                    u = {"ok": False, "msg": "Paketverwaltung nicht erkannt (unterstützt: apt, dnf/yum, zypper)"}
                elif root_err:
                    u["warn"] = ("Ohne Root-Rechte geprüft (" + root_err[:160] + ") – Paketlisten evtl. nicht aktuell. "
                                 "Root-Passwort im Zugangsprofil prüfen.")
            u["time"] = now()
            if u["ok"]:
                u["items"] = u["items"][:UPD_MAX_ITEMS]
                s["upd"] = u
                line = "aktuell" if not u["count"] else f'{u["count"]} Updates, davon {u["security"]} Sicherheit'
                log.write(f'{n}: {line}{" – Neustart nötig" if u["reboot"] else ""}\n')
            else:
                ok_all = False
                if prev.get("ok") and hr is not None and hr.get("unreachable"):
                    # nachts ausgeschaltet: letztes Ergebnis behalten, nur vermerken
                    prev["stale"] = f'{u["time"]}: nicht erreichbar'
                    s["upd"] = prev
                else:
                    s["upd"] = u
                log.write(f'{n}: FEHLER - {u["msg"]}\n')
        save("status.json", st)
        log.flush()
    return ok_all


REBOOT_PB = r"""
# Eine Maschine neu starten und warten, bis sie VOLLSTAENDIG wieder laeuft (sonst Fehler -> Kette bricht ab).
- name: Linux neu starten
  hosts: linux
  gather_facts: false
  tasks:
    - name: Neustart (Linux)
      become: "{{ ansible_become_method is defined }}"
      ansible.builtin.reboot:
        reboot_timeout: 900
        msg: "Neustart durch Ansible-UI"
    - name: Warten, bis das System vollstaendig gestartet ist (systemctl is-system-running)
      ansible.builtin.command: systemctl is-system-running
      register: sysstate
      changed_when: false
      failed_when: false
      until: sysstate.stdout in ['running', 'degraded'] or sysstate.rc == 127 or 'not found' in (sysstate.stderr | default(''))
      retries: 60
      delay: 10
    - name: System nicht vollstaendig gestartet
      ansible.builtin.fail:
        msg: "Systemzustand nach 10 Minuten: {{ sysstate.stdout | default('?') }} - Kette abgebrochen."
      when: not (sysstate.stdout in ['running', 'degraded'] or sysstate.rc == 127 or 'not found' in (sysstate.stderr | default('')))
    - name: Ausgefallene Dienste (System laeuft, aber "degraded")
      ansible.builtin.command: systemctl --failed --no-legend --no-pager
      register: failedunits
      changed_when: false
      when: sysstate.stdout == 'degraded'
    - name: Hinweis
      ansible.builtin.debug:
        msg: "ACHTUNG degraded - ausgefallene Dienste: {{ failedunits.stdout_lines | default([]) }}"
      when: sysstate.stdout == 'degraded'
- name: Windows neu starten
  hosts: windows
  gather_facts: false
  tasks:
    - name: Neustart (Windows)
      ansible.windows.win_reboot:
        reboot_timeout: 1800
        post_reboot_delay: 30
        msg: "Neustart durch Ansible-UI"
    - name: Warten, bis keine Dienste mehr starten
      ansible.windows.win_shell: "@(Get-Service | Where-Object { $_.Status -like '*Pending' }).Count"
      register: pend
      changed_when: false
      until: (pend.stdout | default('x') | trim) == '0'
      retries: 60
      delay: 10
    - name: Automatische Dienste, die nicht laufen (nur Info)
      ansible.windows.win_shell: "Get-CimInstance Win32_Service -Filter \"StartMode='Auto' AND State<>'Running'\" | Select-Object -ExpandProperty Name"
      register: autostopped
      changed_when: false
      failed_when: false
    - name: Hinweis
      ansible.builtin.debug:
        msg: "Automatische Dienste nicht gestartet (oft normal): {{ autostopped.stdout_lines | default([]) }}"
"""


DIST_UPGRADE_PB = r"""
- name: Distributions-Upgrade
  hosts: linux
  gather_facts: true
  become: "{{ ansible_become_method is defined }}"
  vars:
    debian_new: ""
    # Fester Pfad statt der erkannten Version (z.B. /usr/bin/python3.10): das Release-Upgrade entfernt
    # genau diesen Python, danach scheiterte jede Abfrage und die Warteschleife lief stundenlang weiter.
    ansible_python_interpreter: /usr/bin/python3
  environment:
    DEBIAN_FRONTEND: noninteractive
    APT_LISTCHANGES_FRONTEND: none
  tasks:
    - name: Vorab-Pruefung - kein Proxmox
      ansible.builtin.stat:
        path: /etc/pve
      register: pve
    - name: Abbruch bei Proxmox
      ansible.builtin.fail:
        msg: "Proxmox-Host - Upgrade nur mit den Proxmox-Anleitungen (pveXtoY), nicht hier."
      when: pve.stat.exists or 'pve' in ansible_facts['kernel']
    - name: Vorab-Pruefung - freier Platz auf /
      ansible.builtin.assert:
        that: (ansible_facts['mounts'] | selectattr('mount', 'equalto', '/') | map(attribute='size_available') | first) > 4294967296
        fail_msg: "Weniger als 4 GB frei auf / - Upgrade abgebrochen."
    - name: Sicherung von /etc/apt
      ansible.builtin.shell: "cp -a /etc/apt /root/apt-backup-$(date +%Y%m%d-%H%M%S)"
    - name: Aktuellen Stand komplett aktualisieren
      ansible.builtin.apt:
        update_cache: true
        upgrade: dist
        autoremove: true
        dpkg_options: force-confdef,force-confold
    - name: Neustart noetig vor dem Upgrade?
      ansible.builtin.stat:
        path: /var/run/reboot-required
      register: rr
    - name: Neustart vor dem Upgrade
      ansible.builtin.reboot:
        reboot_timeout: 900
      when: rr.stat.exists
    # ---- Ubuntu
    - name: Upgrade-Werkzeug (Ubuntu)
      ansible.builtin.apt:
        name: ubuntu-release-upgrader-core
        state: present
      when: ansible_facts['distribution'] == 'Ubuntu'
    # Start im Hintergrund (poll: 0) und eigene async_status-Abfragen: die eingebaute
    # Abfrageschleife (poll: 30) blieb bei einem Ubuntu-Host trotz fertigem Job auf "nicht fertig" haengen.
    - name: do-release-upgrade starten (Ubuntu, laeuft auf dem Host weiter, auch wenn die Verbindung abreisst)
      ansible.builtin.command: do-release-upgrade -f DistUpgradeViewNonInteractive
      async: 14400
      poll: 0
      register: dru_job
      when: ansible_facts['distribution'] == 'Ubuntu'
    # ansible_ssh_retries: kurzen SSH-Ausfall (Neustart von openssh-server) ueberstehen statt abzubrechen.
    # Scheitert die Abfrage selbst (module_stderr/exception), endet die Schleife sofort mit Fehler statt still weiterzuwarten.
    - name: Warten bis do-release-upgrade fertig ist (Ubuntu)
      ansible.builtin.async_status:
        jid: "{{ dru_job.ansible_job_id }}"
      register: dru
      vars:
        ansible_ssh_retries: 12
      until: (dru.finished | default(false)) or dru.module_stderr is defined or dru.exception is defined
      retries: 480
      delay: 30
      failed_when: not (dru.finished | default(false)) or (dru.rc | default(1)) != 0
      when: ansible_facts['distribution'] == 'Ubuntu'
    # ---- Debian / Raspberry Pi OS
    - name: Offizielle Debian-/Raspberry-Pi-Quellen auf {{ debian_new }} umstellen (fremde Quellen bleiben)
      ansible.builtin.shell: |
        set -e
        OLD={{ ansible_facts['distribution_release'] }}
        for f in /etc/apt/sources.list /etc/apt/sources.list.d/*.list /etc/apt/sources.list.d/*.sources; do
          [ -f "$f" ] || continue
          sed -i -E "/debian\.org|raspberrypi\.(com|org)/ s/\b${OLD}\b/{{ debian_new }}/g" "$f"
          case "$f" in *.sources)
            grep -qE "debian\.org|raspberrypi\.(com|org)" "$f" && sed -i -E "/^Suites:/ s/\b${OLD}(-security|-updates|-backports)?\b/{{ debian_new }}\1/g" "$f" ;;
          esac
        done
        grep -rhE "^(deb |Suites:)" /etc/apt/sources.list /etc/apt/sources.list.d/ 2>/dev/null || true
      when: ansible_facts['distribution'] != 'Ubuntu' and debian_new | length > 0
    - name: full-upgrade auf {{ debian_new }} (laeuft auf dem Host weiter, auch wenn die Verbindung abreisst)
      ansible.builtin.shell: |
        apt-get update && apt-get -y -o Dpkg::Options::=--force-confdef -o Dpkg::Options::=--force-confold full-upgrade && apt-get -y autoremove
      async: 14400
      poll: 0
      register: dfu_job
      when: ansible_facts['distribution'] != 'Ubuntu' and debian_new | length > 0
    - name: Warten bis full-upgrade fertig ist (Debian)
      ansible.builtin.async_status:
        jid: "{{ dfu_job.ansible_job_id }}"
      register: dfu
      vars:
        ansible_ssh_retries: 12
      until: (dfu.finished | default(false)) or dfu.module_stderr is defined or dfu.exception is defined
      retries: 480
      delay: 30
      failed_when: not (dfu.finished | default(false)) or (dfu.rc | default(1)) != 0
      when: ansible_facts['distribution'] != 'Ubuntu' and debian_new | length > 0
    - name: Neustart nach dem Upgrade
      ansible.builtin.reboot:
        reboot_timeout: 1200
    - name: Neue Version
      ansible.builtin.shell: ". /etc/os-release; echo $PRETTY_NAME"
      register: osr
      changed_when: false
    - name: Ergebnis
      ansible.builtin.debug:
        msg: "Jetzt: {{ osr.stdout }}"
"""


def upgrade_job(rid, name, debian_new):
    """Distributions-Upgrade einer Maschine, danach Fakten + Updates neu holen."""
    inv = write_inventory()
    fd, pb = tempfile.mkstemp(prefix="dist-", suffix=".yml")
    with os.fdopen(fd, "w") as f:
        f.write(DIST_UPGRADE_PB)
    try:
        with open(p("runs", rid + ".log"), "w") as log:
            log.write(f"$ Distributions-Upgrade {name}" + (f" -> {debian_new}" if debian_new else "") + "\n\n")
            log.flush()
            r = subprocess.run(["ansible-playbook", "-i", inv, pb, "--limit", name, "-e", json.dumps({"debian_new": debian_new})],
                               stdout=log, stderr=subprocess.STDOUT, text=True, timeout=21600)
        finish_run(rid, "ok" if r.returncode == 0 else f"Fehler (rc {r.returncode})")
    except Exception as ex:  # noqa: BLE001
        with open(p("runs", rid + ".log"), "a") as log:
            log.write(f"\nFehler: {ex}\n")
        finish_run(rid, "Fehler")
    finally:
        os.unlink(inv)
        os.unlink(pb)
    adhoc_job(new_run("facts", name, f"Info Device nach Upgrade: {name}"), "facts", [name])
    updates_job(new_run("updates", name, f"Updates prüfen nach Upgrade: {name}"), [name])


RECAP_RE = re.compile(r"^(?:\[\w+\] )?(\S+)\s*:\s*ok=(\d+)\s+changed=\d+\s+unreachable=(\d+)\s+failed=(\d+)", re.M)


def reboot_job(rid, stages, wait_min=0):
    """Neustart in Stufen: alle Maschinen einer Stufe gleichzeitig (Linux und Windows parallel), die naechste Stufe erst,
    wenn ALLE der vorigen vollstaendig wieder laufen (Playbook ohne ignore_errors). Scheitert eine, bricht die Kette ab."""
    if stages and isinstance(stages[0], str):  # alte Aufrufe: flache Liste = eine Maschine je Stufe
        stages = [[n] for n in stages]
    inv = write_inventory()
    fd, pb = tempfile.mkstemp(prefix="reboot-", suffix=".yml")
    with os.fdopen(fd, "w") as f:
        f.write(REBOOT_PB)
    hmap = {h["name"]: h for h in hosts()}
    disp = {n: display_name(h) for n, h in hmap.items()}
    dn = lambda xs: ", ".join(disp.get(x, x) for x in xs)  # noqa: E731
    done, failed = [], []
    try:
        with open(p("runs", rid + ".log"), "w") as log:
            log.write("Neustart in Stufen: " + " → ".join(f"[{dn(st)}]" for st in stages)
                      + (f"\nZusätzliche Wartezeit zwischen den Stufen: {wait_min} min" if wait_min else "") + "\n")
            log.flush()
            for i, stage in enumerate(stages, 1):
                log.write(f"\n===== Stufe {i}/{len(stages)}: {dn(stage)} – {now()} =====\n")
                log.flush()
                parts = {}
                wlock = threading.Lock()
                by_group = {}
                for n in stage:
                    by_group.setdefault(hmap.get(n, {}).get("group", "linux"), []).append(n)
                multi = len(by_group) > 1

                def one(group, names):
                    # Ausgabe sofort ins Protokoll (bei mehreren Gruppen mit Praefix) - so bleibt sie auch erhalten,
                    # wenn ansible-ui mittendrin beendet wird (z.B. weil der eigene Docker-Host neu startet)
                    pre = f"[{group}] " if multi else ""
                    buf = []
                    try:
                        proc = subprocess.Popen(["ansible-playbook", "-i", inv, pb, "--limit", ",".join(names), "--forks", "20"],
                                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, bufsize=1)
                        killer = threading.Timer(5400, proc.kill)
                        killer.start()
                        for line in proc.stdout:
                            buf.append(line)
                            with wlock:
                                log.write(pre + line)
                                log.flush()
                        rc = proc.wait()
                        killer.cancel()
                    except Exception as ex:  # noqa: BLE001
                        rc = -1
                        with wlock:
                            log.write(f"{pre}✗ Fehler beim Starten von ansible-playbook: {ex}\n")
                    parts[group] = (rc, "".join(buf))
                if multi:
                    log.write("".join(f"[{g}] = {dn(ns)}\n" for g, ns in by_group.items()))
                log.flush()
                ths = [threading.Thread(target=one, args=(g, ns)) for g, ns in by_group.items()]
                for t in ths:
                    t.start()
                for t in ths:
                    t.join()
                good = set()
                for g, (rc, text) in parts.items():
                    for m in RECAP_RE.finditer(text):
                        if int(m[2]) > 0 and m[3] == "0" and m[4] == "0":
                            good.add(m[1])
                bad = [n for n in stage if n not in good]
                done += [n for n in stage if n in good]
                if bad:
                    failed = bad
                    rest = [n for st in stages[i:] for n in st]
                    log.write(f"\n✗ Nicht vollständig zurückgekommen: {dn(bad)} – Kette abgebrochen."
                              + (f"\n  NICHT neu gestartet: {dn(rest)}" if rest else "") + "\n")
                    break
                log.write(f"\n✓ Stufe {i} läuft wieder vollständig: {dn(stage)} ({now()}).\n")
                if wait_min and i < len(stages):
                    log.write(f"  warte noch {wait_min} min …\n")
                    log.flush()
                    time.sleep(wait_min * 60)
            total = sum(len(st) for st in stages)
            log.write("\nFertig: " + (f"{len(done)} von {total} neu gestartet." if failed else f"alle {total} neu gestartet.") + "\n")
        finish_run(rid, "Fehler" if failed else "ok")
    except Exception as ex:  # noqa: BLE001
        with open(p("runs", rid + ".log"), "a") as log:
            log.write(f"\nFehler: {ex}\n")
        finish_run(rid, "Fehler")
    finally:
        os.unlink(inv)
        os.unlink(pb)
    again = done + failed
    if again:
        adhoc_job(new_run("facts", ",".join(again), "Info Device nach Neustart: " + ", ".join(again), again), "facts", again)
        updates_job(new_run("updates", ",".join(again), "Updates prüfen nach Neustart: " + ", ".join(again), again), again)


def settings_data():
    s = load("settings.json", {})
    s.setdefault("upd_nightly", True)
    s.setdefault("upd_time", "04:00")
    return s


def nightly_loop():
    """Naechtliche Update-Pruefung aller aktiven Maschinen (einmal pro Tag zur eingestellten Uhrzeit)."""
    while True:
        time.sleep(60)
        try:
            s = settings_data()
            today = datetime.date.today().isoformat()
            hh, mm = map(int, s["upd_time"].split(":"))
            due = datetime.datetime.now().replace(hour=hh, minute=mm, second=0, microsecond=0)
            # nur im Fenster bis 3 h nach der Pruefzeit - kein Nachholen beim Start am Tag
            if not s["upd_nightly"] or s.get("upd_last") == today or not (due <= datetime.datetime.now() < due + datetime.timedelta(hours=3)):
                continue
            s["upd_last"] = today
            save("settings.json", s)
            names = [h["name"] for h in hosts() if h.get("enabled", True) and h.get("address")]
            if names:
                adhoc_job(new_run("facts", "all", "Info Device (nächtlich): alle"), "facts", names)
                updates_job(new_run("updates", "all", "Updates prüfen (nächtlich): alle"), names)
        except Exception:  # noqa: BLE001
            pass


def playbook_job(rid, playbook, target, check):
    inv = write_inventory()
    try:
        with open(p("runs", rid + ".log"), "w") as log:
            cmd = ["ansible-playbook", "-i", inv, p("playbooks", playbook), "--limit", target]
            if check:
                cmd.append("--check")
            log.write("$ ansible-playbook " + playbook + " --limit " + target + (" --check" if check else "") + "\n\n")
            log.flush()
            r = subprocess.run(cmd, stdout=log, stderr=subprocess.STDOUT, text=True, timeout=7200)
        finish_run(rid, "ok" if r.returncode == 0 else f"Fehler (rc {r.returncode})")
        if playbook.startswith("updates-installieren") and not check:
            # Spalte "Updates" gleich aktualisieren
            tset = set(target.split(","))
            names = [h["name"] for h in hosts() if h.get("enabled", True) and h.get("address")
                     and (tset & {"all", h["group"], h["name"]})]
            if names:
                adhoc_job(new_run("facts", target, f"Info Device nach Installation: {target}"), "facts", names)
                updates_job(new_run("updates", target, f"Updates prüfen nach Installation: {target}"), names)
    except Exception as ex:  # noqa: BLE001
        with open(p("runs", rid + ".log"), "a") as log:
            log.write(f"\nFehler: {ex}\n")
        finish_run(rid, "Fehler")
    finally:
        os.unlink(inv)


def start(fn, *args):
    threading.Thread(target=fn, args=args, daemon=True).start()


# ---------------------------------------------------------------- Web
def login_required(fn):
    @wraps(fn)
    def wrapper(*a, **kw):
        if not session.get("user"):
            return redirect(url_for("login", next=request.path))
        if not is_admin():
            cu = cur_user()
            if not cu:  # Benutzer wurde geloescht
                session.clear()
                return redirect(url_for("login"))
            if cu.get("must_change") and cu.get("source") != "ad" and request.endpoint not in ("own_password", "logout"):
                return redirect(url_for("own_password"))
        if request.method == "POST" and request.form.get("csrf") != session.get("csrf"):
            abort(400)
        return fn(*a, **kw)
    return wrapper


_UPD = {"t": 0.0, "latest": "", "url": ""}


def _ver_tuple(v):
    return tuple(int(x) for x in re.findall(r"\d+", v or "")[:3])


def update_info():
    """Neueste Version auf GitHub (Releases), hoechstens alle 6 h abgefragt, im Hintergrund."""
    if not UPDATE_REPO:
        return {}
    now = time.time()
    if now - _UPD["t"] > 6 * 3600:
        _UPD["t"] = now

        def fetch():
            import urllib.request
            req = urllib.request.Request(f"https://api.github.com/repos/{UPDATE_REPO}/releases/latest",
                                         headers={"Accept": "application/vnd.github+json", "User-Agent": "ansible-ui"})
            if UPDATE_TOKEN:
                req.add_header("Authorization", f"Bearer {UPDATE_TOKEN}")
            try:
                with urllib.request.urlopen(req, timeout=10) as r:
                    d = json.load(r)
                _UPD.update(latest=str(d.get("tag_name", "")).lstrip("v"), url=d.get("html_url", ""))
            except (OSError, ValueError):
                pass
        threading.Thread(target=fetch, daemon=True).start()
    if _UPD["latest"] and _ver_tuple(_UPD["latest"]) > _ver_tuple(__version__):
        return {"latest": _UPD["latest"], "url": _UPD["url"]}
    return {}


@app.context_processor
def ctx():
    if not session.get("user"):
        return {"csrf": "", "groups": GROUPS, "locations": [], "admin": False, "can_run": False, "can": {k: False for k in ACTIONS},
                "version": __version__, "upd": {}}
    adm = is_admin()
    return {"csrf": session.get("csrf", ""), "groups": GROUPS, "locations": visible_locs(), "admin": adm,
            "can_run": can_run(), "can": can_map(), "version": __version__, "upd": update_info() if adm else {}}


def check_admin(pw):
    """Gehashtes Passwort aus auth.json; ohne Datei gilt das Start-Passwort aus ADMIN_PASSWORD."""
    auth = load("auth.json", {})
    if auth.get("hash"):
        return check_password_hash(auth["hash"], pw)
    return bool(ADMIN_PASSWORD) and secrets.compare_digest(pw, ADMIN_PASSWORD)


# ---------------------------------------------------------------- Ersteinrichtung und Zwei-Faktor (TOTP, RFC 6238)
# auth.json: {"user", "hash", "created", "changed", "totp": <Base32-Geheimnis>, "totp_last": <zuletzt benutzter Zaehler>}
# Benutzer: dieselben Felder "totp"/"totp_last" in users.json.
def admin_user():
    return load("auth.json", {}).get("user") or ADMIN_USER


def setup_needed():
    """Noch kein Admin-Passwort: weder in auth.json (Ersteinrichtung) noch per ADMIN_PASSWORD."""
    return not load("auth.json", {}).get("hash") and not ADMIN_PASSWORD


def totp_secret():
    return base64.b32encode(secrets.token_bytes(20)).decode()


def totp_at(secret, counter):
    key = base64.b32decode(secret + "=" * (-len(secret) % 8))
    h = hmac.new(key, struct.pack(">Q", counter), hashlib.sha1).digest()
    o = h[-1] & 15
    return f"{(struct.unpack('>I', h[o:o + 4])[0] & 0x7FFFFFFF) % 1000000:06d}"


def totp_check(secret, code, last=None):
    """Gueltiger Zaehler (Toleranz +-30 s) oder None. Ein Code gilt nur einmal (last = zuletzt benutzter Zaehler)."""
    code = re.sub(r"\s", "", code or "")
    if not secret or not re.fullmatch(r"\d{6}", code):
        return None
    cur = int(time.time()) // 30
    for c in (cur - 1, cur, cur + 1):
        if (last is None or c > last) and hmac.compare_digest(totp_at(secret, c), code):
            return c
    return None


def totp_uri(secret, user):
    return (f"otpauth://totp/{urllib.parse.quote('Ansible-UI:' + user)}?secret={secret}"
            "&issuer=Ansible-UI&algorithm=SHA1&digits=6&period=30")


def qr_svg(text):
    try:
        import qrcode
        import qrcode.image.svg
        return qrcode.make(text, image_factory=qrcode.image.svg.SvgPathImage, box_size=8, border=2).to_string(encoding="unicode")
    except Exception:  # noqa: BLE001 - ohne QR-Bibliothek bleibt das Geheimnis zum Abtippen
        return ""


def acct_get(name, role):
    if role == "admin":
        return load("auth.json", {})
    return find_user(name) or {}


def acct_set(name, role, **kw):
    """Felder eines Kontos setzen (None = entfernen)."""
    with LOCK:
        if role == "admin":
            items, fn = [load("auth.json", {})], "auth.json"
            obj = items[0]
        else:
            items, fn = users_data(), "users.json"
            obj = next((x for x in items if x["name"] == name), None)
        if obj is None:
            return
        for k, v in kw.items():
            if v is None:
                obj.pop(k, None)
            else:
                obj[k] = v
        save(fn, items[0] if role == "admin" else items, 0o600)


_PENDING = {}  # Einrichtung/2FA in Arbeit: Token -> Daten (bleibt im Server, nicht im Cookie)
_FAILS = {}    # Fehlversuche je IP (Anmeldung, Code)


def pending_put(data):
    tok = secrets.token_urlsafe(16)
    for k in [k for k, v in _PENDING.items() if v["t"] < time.time() - 900]:
        _PENDING.pop(k, None)
    _PENDING[tok] = {**data, "t": time.time()}
    return tok


def pending_get(tok):
    v = _PENDING.get(tok or "")
    return v if v and v["t"] > time.time() - 900 else None


def too_many_fails():
    ip = request.remote_addr or "?"
    _FAILS[ip] = [t for t in _FAILS.get(ip, []) if t > time.time() - 300]
    return len(_FAILS[ip]) >= 10


def note_fail():
    _FAILS.setdefault(request.remote_addr or "?", []).append(time.time())


def safe_next(n):
    return n if n and n.startswith("/") and not n.startswith("//") and "\\" not in n else "/"


def finish_login(name, role, nxt="/"):
    session.clear()
    session.update(user=name, role=role, csrf=secrets.token_hex(16))
    session.permanent = True
    u = find_user(name) if role == "user" else None
    if u and u.get("must_change") and u.get("source") != "ad":
        flash("Bitte jetzt ein eigenes Passwort festlegen.", "ok")
        return redirect(url_for("own_password"))
    return redirect(safe_next(nxt))


@app.before_request
def require_setup():
    if setup_needed() and request.endpoint not in ("setup", "health", "static"):
        return redirect(url_for("setup"))
    return None


@app.route("/einrichtung", methods=["GET", "POST"])
def setup():
    """Ersteinrichtung: Admin-Benutzer und -Passwort festlegen, optional gleich Zwei-Faktor-Anmeldung."""
    if not setup_needed():
        return redirect(url_for("login"))
    if request.method == "GET" or not session.get("setup_csrf"):
        session["setup_csrf"] = session.get("setup_csrf") or secrets.token_hex(16)
    pend = pending_get(session.get("setup_tok"))
    if request.method == "POST":
        if request.form.get("csrf") != session.get("setup_csrf"):
            abort(400)
        if request.form.get("step") == "back":
            session.pop("setup_tok", None)
            return redirect(url_for("setup"))
        if request.form.get("step") == "1":
            un = request.form.get("user", "").strip()
            pw, rep_ = request.form.get("password", ""), request.form.get("password2", "")
            err = ("Benutzername ungültig (2–41 Zeichen: Buchstaben, Ziffern, . _ @ -)." if not USERNAME_RE.match(un)
                   else "Diesen Namen hat schon ein Benutzer." if find_user(un) else pw_problem(pw, rep_))
            if err:
                flash(err, "err")
                return render_template("setup.html", step=1, user=un, tfa=bool(request.form.get("tfa")))
            data = {"user": un, "hash": generate_password_hash(pw)}
            if not request.form.get("tfa"):
                return setup_save(data)
            data["secret"] = totp_secret()
            session["setup_tok"] = pending_put(data)
            pend = data
        elif request.form.get("step") == "2" and pend:
            if too_many_fails():
                flash("Zu viele Fehlversuche – bitte 5 Minuten warten.", "err")
            else:
                c = totp_check(pend["secret"], request.form.get("code"))
                if c is not None:
                    return setup_save({**pend, "totp_last": c})
                note_fail()
                flash("Der Code stimmt nicht. Uhrzeit von Handy und Server prüfen und den aktuellen Code eingeben.", "err")
    if pend and pend.get("secret"):
        uri = totp_uri(pend["secret"], pend["user"])
        return render_template("setup.html", step=2, user=pend["user"], secret=pend["secret"], qr=qr_svg(uri), uri=uri)
    return render_template("setup.html", step=1, user="admin", tfa=True)


def setup_save(data):
    with LOCK:
        if not setup_needed():  # jemand anderes war schneller
            return redirect(url_for("login"))
        a = {"user": data["user"], "hash": data["hash"], "created": now(), "changed": now()}
        if data.get("secret"):
            a.update(totp=data["secret"], totp_last=data["totp_last"])
        save("auth.json", a, 0o600)
    _PENDING.pop(session.get("setup_tok", ""), None)
    flash("Einrichtung abgeschlossen. Willkommen!" + ("" if data.get("secret") else
          " Tipp: Die Zwei-Faktor-Anmeldung lässt sich jederzeit unter Einstellungen einschalten."), "ok")
    return finish_login(data["user"], "admin")


# ---------------------------------------------------------------- Benutzer und Rechte
# users.json: [{"name", "hash", "can_run": bool, "perms": {"<Standort>": "*" | ["<Maschine>", ...]}, "created", "changed"}]
# Der Admin (ADMIN_USER) steht nicht in users.json und sieht/darf alles.
def users_data():
    return load("users.json", [])


def find_user(name):
    return next((u for u in users_data() if u["name"] == name), None)


def is_admin():
    return bool(session.get("user")) and session.get("user") == admin_user() and session.get("role", "admin") == "admin"


def cur_user():
    return None if is_admin() else find_user(session.get("user", ""))


# Rechte fuer Aktionen (pro Benutzer und/oder Benutzergruppe; wirksam = Vereinigung)
ACTIONS = {"ping": "Ping", "facts": "Info Device", "upd_check": "Updates prüfen und Update Check",
           "upd_install": "Updates installieren", "plan": "Updates / Neustarts planen", "reboot": "Neustart"}


def groups_data():
    """groups.json: [{"id", "name", "actions": [...], "perms": {...}, "created", "changed"}]"""
    return load("groups.json", [])


def user_groups(u):
    ids = set(u.get("groups") or [])
    return [g for g in groups_data() if g["id"] in ids]


def own_actions(u):
    if "actions" in u:
        return set(u.get("actions") or [])
    return set(ACTIONS) if u.get("can_run") else set()  # aeltere Eintraege: "darf bedienen"


def eff_actions(u):
    out = own_actions(u)
    for g in user_groups(u):
        out |= set(g.get("actions") or [])
    return out & set(ACTIONS)


def perm_allows(perms, h):
    v = (perms or {}).get(h.get("location") or "")
    return v == "*" or v == "group:" + h.get("group", "") or (isinstance(v, list) and h["name"] in v)


def can_see(h, u=None):
    if u is None:
        if is_admin():
            return True
        u = cur_user()
    if not u:
        return False
    return perm_allows(u.get("perms"), h) or any(perm_allows(g.get("perms"), h) for g in user_groups(u))


def visible_hosts():
    hs = hosts()
    if is_admin():
        return hs
    u = cur_user()
    return [h for h in hs if can_see(h, u)]


def visible_locs():
    if is_admin():
        return loc_names()
    names = {h.get("location") or "" for h in visible_hosts()}
    return [x for x in loc_names() if x in names]


def can_do(action):
    return is_admin() or action in eff_actions(cur_user() or {})


def can_map():
    if is_admin():
        return {k: True for k in ACTIONS}
    eff = eff_actions(cur_user() or {})
    return {k: k in eff for k in ACTIONS}


def can_run():
    """Irgendeine Aktion erlaubt (Grundvoraussetzung fuer die Aktions-Routen; Details prueft can_do)."""
    return is_admin() or bool(eff_actions(cur_user() or {}))


def run_hosts(r):
    """Maschinen eines Laufs: gespeichert (neu) oder aus dem Ziel abgeleitet (Name, Namensliste, Gruppe, all)."""
    if r.get("hosts"):
        return set(r["hosts"])
    hs = hosts()
    out = set()
    for t in str(r.get("target", "")).split(","):
        t = t.strip()
        if t == "all":
            return {h["name"] for h in hs}
        if t in GROUPS:
            out |= {h["name"] for h in hs if h["group"] == t}
        elif any(h["name"] == t for h in hs):
            out.add(t)
    return out


def can_see_run(r):
    if is_admin():
        return True
    names = run_hosts(r)
    vis = {h["name"] for h in visible_hosts()}
    return bool(names) and names <= vis


def admin_required(fn):
    @wraps(fn)
    def wrapper(*a, **kw):
        if not is_admin():
            abort(403)
        return fn(*a, **kw)
    return login_required(wrapper)


def run_required(fn):
    @wraps(fn)
    def wrapper(*a, **kw):
        if not can_run():
            abort(403)
        return fn(*a, **kw)
    return login_required(wrapper)


def rename_in_perms(kind, old, new):
    """Standort/Maschine umbenannt (new) oder geloescht (new=None): Rechte der Benutzer und Gruppen nachziehen."""
    for fn in ("users.json", "groups.json"):
        with LOCK:
            items = load(fn, [])
            changed = False
            for u in items:
                pm = u.get("perms") or {}
                if kind == "location" and old in pm:
                    v = pm.pop(old)
                    if new is not None:
                        pm[new] = v
                    changed = True
                elif kind == "host":
                    for k, v in pm.items():
                        if isinstance(v, list) and old in v:
                            pm[k] = [x for x in v if x != old] + ([new] if new else [])
                            changed = True
                u["perms"] = pm
            if changed:
                save(fn, items, 0o600)
    if kind == "host":  # Update-Optionen (Stufe/Nacheinander) mitnehmen
        with LOCK:
            d = load("updorder.json", {})
            ho = d.get("hosts") or {}
            ch = old in ho
            if ch:
                v = ho.pop(old)
                if new:
                    ho[new] = v
            for v in ho.values():  # Verweise "nach <Maschine>" und Gruppennamen
                for k in ("after", "seq"):
                    if v.get(k) == old and (new or k == "after"):  # Gruppenname bleibt beim Loeschen gueltig
                        v[k], ch = new or "", True
            if ch:
                d["hosts"] = ho
                save("updorder.json", d)


@app.route("/login", methods=["GET", "POST"])
def login():
    if request.method == "POST":
        if too_many_fails():
            flash("Zu viele Fehlversuche – bitte 5 Minuten warten.", "err")
            return render_template("login.html")
        un, pw = request.form.get("user", "").strip(), request.form.get("password", "")
        nxt = request.args.get("next", "/")
        u = find_login(un) if un != admin_user() else None
        ok = False
        if u and pw:
            if u.get("source") == "ad":
                ok, why = ad_authenticate(u, pw)
                if not ok and why:
                    app.logger.warning("AD-Anmeldung %s: %s", u["name"], why)
            else:
                ok = bool(u.get("hash")) and check_password_hash(u["hash"], pw)
        who = (u["name"], "user") if ok else (admin_user(), "admin") if un == admin_user() and check_admin(pw) else None
        if who:
            if acct_get(*who).get("totp"):  # zweiter Schritt: Code aus der Authenticator-App
                session.clear()
                session["pre"] = {"user": who[0], "role": who[1], "next": safe_next(nxt), "t": time.time()}
                return redirect(url_for("login_code"))
            return finish_login(who[0], who[1], nxt)
        note_fail()
        flash("Benutzer oder Passwort falsch.", "err")
    return render_template("login.html")


@app.route("/login/code", methods=["GET", "POST"])
def login_code():
    pre = session.get("pre")
    if not pre or time.time() - pre["t"] > 300:
        session.pop("pre", None)
        flash("Anmeldung abgelaufen – bitte erneut anmelden.", "err")
        return redirect(url_for("login"))
    if request.method == "POST":
        if too_many_fails():
            flash("Zu viele Fehlversuche – bitte 5 Minuten warten.", "err")
        else:
            acc = acct_get(pre["user"], pre["role"])
            c = totp_check(acc.get("totp"), request.form.get("code"), acc.get("totp_last"))
            if c is not None:
                acct_set(pre["user"], pre["role"], totp_last=c)
                return finish_login(pre["user"], pre["role"], pre["next"])
            note_fail()
            flash("Code falsch oder schon benutzt – bitte den aktuellen Code eingeben.", "err")
    return render_template("login_code.html", user=pre["user"])


@app.route("/zwei-faktor", methods=["GET", "POST"])
@login_required
def two_factor():
    """Eigene Zwei-Faktor-Anmeldung ein-/ausschalten (Admin und Benutzer)."""
    name, role = session["user"], session.get("role", "admin")
    acc = acct_get(name, role)
    pend = pending_get(session.get("tfa_tok"))
    if request.method == "POST":
        act = request.form.get("act")
        if act == "start" and not acc.get("totp"):
            session["tfa_tok"] = pending_put({"secret": totp_secret(), "user": name})
            return redirect(url_for("two_factor"))
        if act == "confirm" and pend and pend["user"] == name:
            c = totp_check(pend["secret"], request.form.get("code"))
            if c is None:
                flash("Der Code stimmt nicht – bitte den aktuellen Code aus der App eingeben.", "err")
            else:
                acct_set(name, role, totp=pend["secret"], totp_last=c)
                _PENDING.pop(session.pop("tfa_tok", ""), None)
                flash("Zwei-Faktor-Anmeldung ist eingeschaltet.", "ok")
            return redirect(url_for("two_factor"))
        if act == "cancel":
            _PENDING.pop(session.pop("tfa_tok", ""), None)
            return redirect(url_for("two_factor"))
        if act == "off" and acc.get("totp"):
            if totp_check(acc["totp"], request.form.get("code"), acc.get("totp_last")) is None:
                flash("Code falsch – zum Ausschalten den aktuellen Code eingeben.", "err")
            else:
                acct_set(name, role, totp=None, totp_last=None)
                flash("Zwei-Faktor-Anmeldung ist ausgeschaltet.", "ok")
            return redirect(url_for("two_factor"))
    qr = uri = ""
    if pend and pend["user"] == name and not acc.get("totp"):
        uri = totp_uri(pend["secret"], name)
        qr = qr_svg(uri)
    return render_template("two_factor.html", on=bool(acc.get("totp")), pend=pend if qr or uri else None, qr=qr, uri=uri)


@app.route("/logout")
def logout():
    session.clear()
    return redirect(url_for("login"))


@app.route("/")
@login_required
def index():
    st = load("status.json", {})
    sec = profiles_data()
    rows = []
    for h in visible_hosts():
        pr = profile_for(h, sec)
        rows.append({**h, "st": st.get(h["name"], {}), "sum": summary(facts_of(h["name"])), "addrs": addr_list(h),
                     "prof": pr["name"] if pr else "kein Profil", "prof_own": bool(h.get("profile"))})
    grp = request.args.get("gruppe", "")
    loc = request.args.get("standort", "")
    stat = request.args.get("status", "")
    updf = request.args.get("updates", "")
    for r in rows:
        r["skey"] = status_key(r, r["st"])
        r["ukeys"] = upd_keys(r, r["st"])
    counts = {x: sum(1 for r in rows if r.get("location") == x and (not grp or r["group"] == grp)
                     and (not stat or r["skey"] == stat) and (not updf or updf in r["ukeys"])) for x in visible_locs()}
    if grp:
        rows = [r for r in rows if r["group"] == grp]
    if loc:
        rows = [r for r in rows if r.get("location") == loc]
    scounts = {k: sum(1 for r in rows if r["skey"] == k and (not updf or updf in r["ukeys"])) for k in STATUS_LABELS}
    if stat:
        rows = [r for r in rows if r["skey"] == stat]
    ucounts = {k: sum(1 for r in rows if k in r["ukeys"]) for k in UPD_LABELS}
    if updf:
        rows = [r for r in rows if updf in r["ukeys"]]
    running = [r for r in load("runs/index.json", []) if r["status"] == "laeuft" and can_see_run(r)]
    allruns = load("runs/index.json", [])
    for r in rows:  # letzter Update-/Check-Lauf der Maschine: Fehler sichtbar lassen, bis ein spaeterer Lauf klappt
        last = next((x for x in allruns if x["kind"] in ("playbook", "upgrade", "reboot") and x["status"] != "laeuft"
                     and set(str(x.get("target", "")).split(",")) & {r["name"], r["group"], "all"}), None)
        u = r["st"].get("upd") or {}
        later = u.get("ok") and u.get("time", "") > (last or {}).get("end", "")
        if (last or {}).get("kind") == "upgrade":  # Upgrade erledigt = keine neuere Version mehr
            settled = later and not (u.get("release") or {}).get("new")
        else:  # Update erledigt = danach "aktuell" geprueft
            settled = later and not u.get("count")
        if last and last["status"] not in ("ok",) and not settled and run_host_ok(last["id"], r["name"]) is not True:
            r["lastfail"] = {"id": last["id"], "what": {"upgrade": "Upgrade", "reboot": "Neustart"}.get(
                                 last["kind"], "Update Check" if "Probelauf" in last["title"] else "Update"),
                             "time": (last.get("end") or last["start"])[11:16], "why": run_reason(last["id"], r["name"]),
                             "verb": "abgebrochen" if last["status"] == "abgebrochen" else "fehlgeschlagen"}
    for r in rows:  # laufende Aktion je Maschine (Ziel = Name, Namensliste, Gruppe oder "all")
        for x in running:
            t = set(str(x.get("target", "")).split(","))
            if t & {r["name"], r["group"], "all"}:
                if x["kind"] == "playbook":
                    what = "Update Check läuft" if "Probelauf" in x["title"] else "Update läuft"
                else:
                    what = {"updates": "Prüfung läuft", "ping": "Ping läuft", "facts": "Info Device läuft", "reboot": "Neustart läuft", "upgrade": "Upgrade läuft"}.get(x["kind"], "läuft")
                r["run"] = {"id": x["id"], "what": what, "start": x["start"]}
                break
    uo = upd_opts()
    return render_template("index.html", rows=rows, grp=grp, loc=loc, stat=stat, counts=counts, scounts=scounts,
                           slabels=STATUS_LABELS, updf=updf, ucounts=ucounts, ulabels=UPD_LABELS, running=running, pbs=set(playbooks()),
                           n_check=sum(1 for r in rows if r.get("enabled", True) and r.get("address")),
                           n_reboot=sum(1 for r in rows if r.get("enabled", True) and r.get("address") and not r.get("no_mass")
                                        and (r["st"].get("upd") or {}).get("reboot")),
                           n_upd=sum(1 for r in rows if r.get("enabled", True) and r.get("address") and not r.get("no_mass")
                                     and (r["st"].get("upd") or {}).get("ok") and r["st"]["upd"].get("count")),
                           reboot_rows=[r for r in rows if r.get("enabled", True) and r.get("address") and (r["st"].get("upd") or {}).get("reboot")],
                           upd_rows=[r for r in rows if r.get("enabled", True) and r.get("address")
                                     and (r["st"].get("upd") or {}).get("ok") and r["st"]["upd"].get("count")],
                           plans=sorted([x for x in load("schedule.json", []) if is_admin()
                                         or set(x["names"]) <= {h["name"] for h in visible_hosts()}], key=lambda x: x["when"]),
                           now_min=datetime.datetime.now().strftime("%Y-%m-%dT%H:%M"),
                           disp={h["name"]: display_name(h) for h in hosts()}, udisp=upd_disp(), updopt=uo,
                           opt_rows=[r for r in rows if r.get("enabled", True) and r.get("address")])


STATUS_LABELS = {"ok": "erreichbar", "fehler": "Fehler", "unbekannt": "unbekannt", "inaktiv": "inaktiv"}
UPD_LABELS = {"offen": "Updates verfügbar", "sicherheit": "mit Sicherheits-Updates", "neustart": "Neustart nötig",
              "aktuell": "aktuell", "version": "Neue Version verfügbar", "fehler": "Fehler / nicht geprüft"}


def upd_keys(h, st):
    """Update-Filterkategorien einer Maschine."""
    u = (st or {}).get("upd") or {}
    if not h.get("enabled", True) or not h.get("address"):
        return set()
    if not u.get("ok"):
        return {"fehler"}
    k = {"offen"} if u.get("count") else {"aktuell"}
    if u.get("security"):
        k.add("sicherheit")
    if u.get("reboot"):
        k.add("neustart")
    if (u.get("release") or {}).get("new"):
        k.add("version")
    return k


def status_key(h, st):
    if not h.get("enabled", True):
        return "inaktiv"
    if not st.get("ping_time"):
        return "unbekannt"
    return "ok" if st.get("ping_ok") else "fehler"


_RECAP_CACHE = {}


def run_host_ok(rid, name):
    """Ergebnis einer Maschine laut PLAY RECAP eines Laufs: True (ok), False (failed/unreachable) oder None (nicht drin)."""
    try:
        mt = os.path.getmtime(p("runs", rid + ".log"))
    except OSError:
        return None
    key = (rid, mt)
    if key not in _RECAP_CACHE:
        with open(p("runs", rid + ".log")) as f:
            text = f.read()
        res = {}
        for m in RECAP_RE.finditer(text):
            res[m[1]] = res.get(m[1], True) and m[3] == "0" and m[4] == "0"
        if len(_RECAP_CACHE) > 500:
            _RECAP_CACHE.clear()
        _RECAP_CACHE[key] = res
    return _RECAP_CACHE[key].get(name)


def run_reason(rid, name):
    """Kurzer Grund aus dem Protokoll eines Laufs fuer eine Maschine (fatal/unreachable-Zeile)."""
    try:
        with open(p("runs", rid + ".log")) as f:
            text = f.read()[-60000:]
    except OSError:
        return ""
    line = None
    for mm in re.finditer(r"(?:fatal|unreachable): \[" + re.escape(name) + r"\].*", text):
        # Ausgabe kann mehrzeilig sein ("FAILED! => {" ...): nur eingerueckte Folgezeilen bis zur schliessenden "}"
        # gehoeren dazu, sonst landen Meldungen anderer Maschinen/Tasks im Grund
        rows = text[mm.start():mm.start() + 3000].split("\n")
        block = [rows[0]]
        for r in rows[1:]:
            if r.startswith((" ", "\t")):
                block.append(r)
            elif r.startswith("}"):
                block.append(r)
                break
            else:
                break
        line = "\n".join(block)
    if line:
        parts = [x for k in ("module_stdout", "msg") for x in re.findall(r'"' + k + r'": "(.*?)(?<!\\)"', line)]
        return explain(" ".join(x.replace("\\r", " ").replace("\\n", " ") for x in parts) or line)[:140]
    return "abgebrochen" if "abgebrochen" in text else ""


def qs(**kw):
    """Query-String fuer die Filterknoepfe."""
    return "?" + urllib.parse.urlencode({k: v for k, v in kw.items() if v}) if any(kw.values()) else "/"


app.jinja_env.globals["qs"] = qs


@app.post("/aktion")
@run_required
def action():
    kind = request.form.get("kind")
    target = request.form.get("target", "")
    grp, loc, stat = request.form.get("gruppe", ""), request.form.get("standort", ""), request.form.get("status", "")
    updf = request.form.get("updates", "")
    if kind not in ("ping", "facts", "updates"):
        abort(400)
    if not can_do({"ping": "ping", "facts": "facts", "updates": "upd_check"}[kind]):
        abort(403)
    act = [h for h in visible_hosts() if h.get("enabled", True) and h.get("address")]
    if target and target != "all":
        names = [h["name"] for h in act if h["name"] == target or h["group"] == target]
    else:
        st = load("status.json", {})
        names = [h["name"] for h in act if (not grp or h["group"] == grp) and (not loc or h.get("location") == loc)
                 and (not stat or status_key(h, st.get(h["name"], {})) == stat)
                 and (not updf or updf in upd_keys(h, st.get(h["name"], {})))]
        target = " / ".join(x for x in (loc, grp, STATUS_LABELS.get(stat, ""), UPD_LABELS.get(updf, "")) if x) or "all"
    if not names:
        flash("Keine aktive Maschine mit Adresse ausgewaehlt.", "err")
        return redirect(request.referrer or "/")
    title = {"ping": "Ping", "facts": "Info Device", "updates": "Updates prüfen"}[kind] + ": " + (target or "alle")
    rid = new_run(kind, target or "all", title, names)
    if kind == "updates":
        start(updates_job, rid, names)
        flash(f"{title} gestartet - dauert je nach System einige Sekunden bis Minuten (Windows Update ist langsam).", "ok")
    else:
        start(adhoc_job, rid, kind, names)
        flash(f"{title} gestartet - Ergebnis in wenigen Sekunden.", "ok")
    return redirect(request.referrer or "/")


@app.post("/upgrade")
@admin_required
def upgrade_action():
    name = request.form.get("target", "")
    h = next((x for x in hosts() if x["name"] == name and x.get("enabled", True) and x.get("address")), None)
    u = (load("status.json", {}).get(name, {}).get("upd") or {})
    rel = u.get("release") or {}
    if not h or h["group"] != "linux" or not rel.get("new"):
        flash("Für diese Maschine ist kein Distributions-Upgrade verfügbar.", "err")
        return redirect(request.referrer or "/")
    if "pve" in summary(facts_of(name)).get("kernel", ""):
        flash("Proxmox-Hosts werden nicht über diesen Knopf aktualisiert.", "err")
        return redirect(request.referrer or "/")
    m = re.match(r"Debian (\d+) \((\w+)\)", rel["new"])
    debian_new = m.group(2) if m else ""
    if not rel["new"].startswith("Ubuntu") and not debian_new:
        flash("Zielversion nicht erkannt.", "err")
        return redirect(request.referrer or "/")
    rid = new_run("upgrade", name, f"Distributions-Upgrade: {display_name(h)} → {rel['new']}")
    start(upgrade_job, rid, name, debian_new)
    return redirect(url_for("run_view", rid=rid))


@app.post("/neustart")
@run_required
def reboot_action():
    """Neustart einer Maschine (target) oder aus dem Dialog: angehakte Maschinen in der gewaehlten Reihenfolge,
    sofort oder geplant."""
    target = request.form.get("target", "")
    if not can_do("reboot") or (not target and request.form.get("mode") == "plan" and not can_do("plan")):
        abort(403)
    act = {h["name"]: h for h in visible_hosts() if h.get("enabled", True) and h.get("address")}
    if target:
        names = [target] if target in act else []
        stages = [names]
        wait_min = 0
    else:
        names = list(dict.fromkeys(n for n in request.form.getlist("host") if n in act))
        def stage_of(n):
            try:
                return max(1, int(request.form.get("st_" + n) or 0))
            except ValueError:
                return 999
        stages = [[n for n in names if stage_of(n) == k] for k in sorted({stage_of(n) for n in names})]
        try:
            wait_min = max(0, min(120, int(request.form.get("wait") or 0)))
        except ValueError:
            wait_min = 0
    if not names:
        flash("Keine Maschine zum Neustarten ausgewählt.", "err")
        return redirect(request.referrer or "/")
    if not target and request.form.get("mode") == "plan":
        try:
            when = datetime.datetime.strptime(request.form.get("when", ""), "%Y-%m-%dT%H:%M")
        except ValueError:
            flash("Bitte Datum und Uhrzeit für den geplanten Neustart angeben.", "err")
            return redirect(request.referrer or "/")
        if when <= datetime.datetime.now():
            flash("Der geplante Zeitpunkt liegt in der Vergangenheit.", "err")
            return redirect(request.referrer or "/")
        with LOCK:
            plans = load("schedule.json", [])
            plans.append({"id": uuid.uuid4().hex[:8], "kind": "reboot", "when": when.strftime("%Y-%m-%d %H:%M"),
                          "names": [n for st in stages for n in st], "stages": stages, "wait": wait_min, "created": now(), "status": "geplant"})
            save("schedule.json", plans)
        flash(f"Neustart von {len(names)} Maschine(n) geplant für {when.strftime('%d.%m.%Y %H:%M')}.", "ok")
        return redirect(request.referrer or "/")
    start_reboot(stages, wait_min)
    flash(("Neustart gestartet: " + display_name(act[names[0]])) if len(names) == 1 else
          f"Neustart von {len(names)} Maschine(n) in {len(stages)} Stufe(n) gestartet – die nächste Stufe erst, wenn die vorige vollständig läuft.", "ok")
    return redirect(request.referrer or "/")


def start_reboot(stages, wait_min=0):
    if stages and isinstance(stages[0], str):
        stages = [[n] for n in stages]
    disp = {h["name"]: display_name(h) for h in hosts()}
    names = [n for st in stages for n in st]
    title = "Neustart: " + " → ".join(" + ".join(disp.get(n, n) for n in st) for st in stages)
    rid = new_run("reboot", ",".join(names), title[:200], names)
    start(reboot_job, rid, stages, wait_min)
    return rid


def launch_mass(kind, sel, label):
    """Je Gruppe ein Lauf des Update-Playbooks (kind check = Probelauf). Rueckgabe: ["linux: 3", ...]."""
    started = []
    for g in GROUPS:
        pb = f"updates-installieren-{g}.yml"
        names = [h["name"] for h in sel if h["group"] == g]
        if not names or pb not in playbooks():
            continue
        title = f"{'Update Check' if kind == 'check' else 'Update'} {g} ({label}): {len(names)} Maschine(n)"
        rid = new_run("playbook", ",".join(names), title + (" (Probelauf)" if kind == "check" else ""), names)
        start(playbook_job, rid, pb, ",".join(names), kind == "check")
        started.append(f"{g}: {len(names)} Maschine(n)")
    return started


def upd_opts():
    """Update-Optionen je Maschine: st = Stufe (kleinere zuerst), seq = Nacheinander-Gruppe, pos = Reihenfolge darin."""
    return load("updorder.json", {}).get("hosts") or {}


def upd_disp():
    """Anzeigenamen; mehrfach vorkommende (z. B. je Standort ein Unifi-Controller) mit Standort dahinter."""
    hl = hosts()
    dd = {h["name"]: display_name(h) for h in hl}
    cnt = {}
    for v in dd.values():
        cnt[v] = cnt.get(v, 0) + 1
    return {h["name"]: dd[h["name"]] + (f" ({h['location']})" if cnt[dd[h["name"]]] > 1 and h.get("location") else "") for h in hl}


def upd_plan(names):
    """Ausgewaehlte Maschinen nach den Update-Optionen in Stufen: [{"par": [...], "seq": [[a, b], ...]}, ...].
    par = gleichzeitig, jede seq-Liste streng nacheinander; die naechste Stufe erst, wenn die vorige ohne Fehler fertig ist."""
    o = upd_opts()
    idx = {n: i for i, n in enumerate(names)}

    def stage(n):
        try:
            return max(1, int((o.get(n) or {}).get("st") or 1))
        except (TypeError, ValueError):
            return 1
    out = []
    for k in sorted({stage(n) for n in names}):
        par, seqs = [], {}
        for n in names:
            if stage(n) == k:
                g = ((o.get(n) or {}).get("seq") or "").strip().lower()
                (seqs.setdefault(g, []) if g else par).append(n)
        lanes = []
        for ns in seqs.values():
            ns.sort(key=lambda n: ((o.get(n) or {}).get("pos", 9999), idx[n]))
            if len(ns) > 1:
                lanes.append(ns)
            else:
                par += ns
        out.append({"par": par, "seq": lanes})
    return out


def upd_plan_text(plan, disp, sep=" → "):
    d = lambda n: disp.get(n, n)  # noqa: E731
    return sep.join((f"Stufe {i}: " if len(plan) > 1 else "") + " + ".join([d(n) for n in s["par"]] + ["(" + " → ".join(d(n) for n in ln) + ")" for ln in s["seq"]])
                    for i, s in enumerate(plan, 1))


def launch_update(sel, label):
    """Updates installieren unter Beachtung der Update-Optionen; ohne Stufen/Nacheinander wie bisher alles gleichzeitig."""
    plan = upd_plan([h["name"] for h in sel])
    if len(plan) <= 1 and not any(s["seq"] for s in plan):
        return launch_mass("update", sel, label)
    names = [n for s in plan for n in s["par"] + [x for ln in s["seq"] for x in ln]]
    rid = new_run("playbook", ",".join(names), (f"Update in Stufen ({label}): " + upd_plan_text(plan, upd_disp()))[:200], names)
    start(update_staged_job, rid, plan)
    return [f"{len(names)} Maschine(n) in {len(plan)} Stufe(n)" + (" mit Nacheinander-Gruppen" if any(s["seq"] for s in plan) else "")]


def update_staged_job(rid, plan):
    """Update-Playbooks nach Plan (upd_plan): je Stufe die freien Maschinen gleichzeitig (Linux und Windows parallel),
    jede Nacheinander-Gruppe einzeln hintereinander. Schlaegt etwas fehl, folgen die Abhaengigen (Rest der Gruppe,
    alle spaeteren Stufen) nicht."""
    inv = write_inventory()
    hmap = {h["name"]: h for h in hosts()}
    disp = upd_disp()
    dn = lambda xs: ", ".join(disp.get(x, x) for x in xs)  # noqa: E731
    pbs = set(playbooks())
    wlock = threading.Lock()
    good, ran, skipped = set(), [], []
    try:
        with open(p("runs", rid + ".log"), "w") as log:
            def w(s):
                with wlock:
                    log.write(s)
                    log.flush()

            def run_one(g, ns, pre):
                pb = f"updates-installieren-{g}.yml"
                with wlock:
                    ran.extend(ns)
                if pb not in pbs:
                    w("".join(f'{pre}fatal: [{n}] => {{"msg": "Playbook {pb} fehlt"}}\n' for n in ns))
                    return set()
                w(f"{pre}$ ansible-playbook {pb} --limit {','.join(ns)}   ({now()})\n")
                buf = []
                try:
                    proc = subprocess.Popen(["ansible-playbook", "-i", inv, p("playbooks", pb), "--limit", ",".join(ns)],
                                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, bufsize=1)
                    killer = threading.Timer(7200, proc.kill)
                    killer.start()
                    for line in proc.stdout:
                        buf.append(line)
                        w(pre + line)
                    proc.wait()
                    killer.cancel()
                except Exception as ex:  # noqa: BLE001
                    w(f"{pre}✗ Fehler beim Starten von ansible-playbook: {ex}\n")
                ok = {m[1] for m in RECAP_RE.finditer("".join(buf)) if m[3] == "0" and m[4] == "0"} & set(ns)
                with wlock:
                    good.update(ok)
                return ok

            def lane(ns, pre):
                for j, n in enumerate(ns):
                    if n not in run_one(hmap.get(n, {}).get("group", "linux"), [n], pre):
                        if ns[j + 1:]:
                            w(f"{pre}✗ {dn([n])} fehlgeschlagen – danach NICHT aktualisiert: {dn(ns[j + 1:])}\n")
                            with wlock:
                                skipped.extend(ns[j + 1:])
                        return

            w("Update in Stufen: " + upd_plan_text(plan, disp) + "\n")
            stop = False
            for i, s in enumerate(plan, 1):
                names = s["par"] + [n for ln in s["seq"] for n in ln]
                if stop:
                    skipped.extend(names)
                    continue
                w(f"\n===== Stufe {i}/{len(plan)}: {dn(names)} – {now()} =====\n")
                by_group = {}
                for n in s["par"]:
                    by_group.setdefault(hmap.get(n, {}).get("group", "linux"), []).append(n)
                jobs = [(run_one, (g, ns, f"[{g}] ")) for g, ns in by_group.items()]
                jobs += [(lane, (ln, f"[kette{k}] ")) for k, ln in enumerate(s["seq"], 1)]
                w("".join(f"[{g}] = gleichzeitig: {dn(ns)}\n" for g, ns in by_group.items())
                  + "".join(f"[kette{k}] = nacheinander: {' → '.join(disp.get(n, n) for n in ln)}\n" for k, ln in enumerate(s["seq"], 1)))
                ths = [threading.Thread(target=fn, args=a) for fn, a in jobs]
                for t in ths:
                    t.start()
                for t in ths:
                    t.join()
                bad = [n for n in names if n not in good]
                if bad:
                    stop = i < len(plan)
                    w(f"\n✗ Stufe {i} nicht fehlerfrei: {dn(bad)}"
                      + (" – spätere Stufen werden nicht ausgeführt." if stop else "") + "\n")
                else:
                    w(f"\n✓ Stufe {i} fertig: {dn(names)} ({now()}).\n")
            for n in skipped:  # fuer die Maschinenliste: Grund je Maschine
                w(f'fatal: [{n}] => {{"msg": "nicht aktualisiert – vorherige Maschine bzw. Stufe fehlgeschlagen"}}\n')
            total = sum(len(s["par"]) + sum(len(ln) for ln in s["seq"]) for s in plan)
            w(f"\nFertig: {len(good)} von {total} aktualisiert"
              + (f", {len(skipped)} wegen Abhängigkeit übersprungen" if skipped else "") + ".\n")
        finish_run(rid, "ok" if len(good) == total else "Fehler")
    except Exception as ex:  # noqa: BLE001
        with open(p("runs", rid + ".log"), "a") as log:
            log.write(f"\nFehler: {ex}\n")
        finish_run(rid, "Fehler")
    finally:
        os.unlink(inv)
    names = list(dict.fromkeys(ran))
    if names:  # Spalte "Updates" gleich aktualisieren
        adhoc_job(new_run("facts", ",".join(names), "Info Device nach Installation: " + ", ".join(names), names), "facts", names)
        updates_job(new_run("updates", ",".join(names), "Updates prüfen nach Installation: " + ", ".join(names), names), names)


@app.post("/update-optionen")
@admin_required
def upd_options():
    """Update-Optionen speichern: Stufe und "nach <Maschine>" je Maschine, dazu "nur einzeln".
    Aus den "nach"-Angaben entstehen Nacheinander-Gruppen (alle verbundenen Maschinen, nie gleichzeitig);
    die Reihenfolge darin ergibt sich aus der Kette (erst die Maschine, nach der eine andere kommt)."""
    f = request.form
    known = {h["name"] for h in hosts()}
    names = [n for n in dict.fromkeys(f.getlist("n")) if n in known]
    after = {n: f.get("after_" + n) for n in names if f.get("after_" + n) in set(names) and f.get("after_" + n) != n}
    grp = {n: n for n in names}  # verbundene Maschinen = eine Gruppe (Name der Gruppe: erste in der Liste)

    def find(n):
        while grp.get(n, n) != n:
            n = grp[n]
        return n
    for a_, b_ in after.items():
        ra, rb = find(a_), find(b_)
        if ra != rb:
            keep, drop = (ra, rb) if names.index(ra) < names.index(rb) else (rb, ra)
            grp[drop] = keep

    def depth(n):
        k, seen = 0, set()
        while n in after and n not in seen:
            seen.add(n)
            n, k = after[n], k + 1
        return k
    linked = set(after) | set(after.values())

    def stage(n):
        try:
            return max(1, min(99, int(f.get("st_" + n) or 1)))
        except ValueError:
            return 1

    def head(n):  # Anfang der Kette: deren Stufe gilt fuer alle "nach"-Maschinen
        seen = set()
        while n in after and n not in seen:
            seen.add(n)
            n = after[n]
        return n
    with LOCK:
        d = load("updorder.json", {})
        ho = {k: v for k, v in (d.get("hosts") or {}).items() if k in known}
        for i, n in enumerate(names):
            st = stage(head(n))
            if n in linked:
                ho[n] = {"st": st, "seq": find(n), "after": after.get(n, ""), "pos": depth(n) * 1000 + i}
            elif st == 1:
                ho.pop(n, None)
            else:
                ho[n] = {"st": st, "seq": "", "pos": i}
        d["hosts"] = ho
        save("updorder.json", d)
        hl = load("hosts.json", [])
        for h in hl:
            if h["name"] in names:
                h["no_mass"] = bool(f.get("nm_" + h["name"]))
        save("hosts.json", hl)
    flash("Update-Optionen gespeichert.", "ok")
    return redirect((request.referrer or "/").split("#")[0] + "#upd")


@app.post("/massen")
@run_required
def mass_action():
    """Check (Probelauf) oder Update fuer alle bzw. die gefilterte Auswahl; Update nur dort, wo Updates offen sind.
    Aus dem Update-Dialog (pick=1): explizit angehakte Maschinen, sofort oder geplant (when)."""
    kind = request.form.get("kind")
    if kind not in ("check", "update"):
        abort(400)
    if not can_do("upd_check" if kind == "check" else "upd_install") or \
            (kind == "update" and request.form.get("mode") == "plan" and not can_do("plan")):
        abort(403)
    grp, loc, stat = request.form.get("gruppe", ""), request.form.get("standort", ""), request.form.get("status", "")
    updf = request.form.get("updates", "")
    st = load("status.json", {})
    label = " / ".join(x for x in (loc, STATUS_LABELS.get(stat, ""), UPD_LABELS.get(updf, "")) if x) or "alle"
    if kind == "update" and request.form.get("pick"):
        picked = set(request.form.getlist("host"))
        sel = [h for h in visible_hosts() if h.get("enabled", True) and h.get("address") and h["name"] in picked]
        if not sel:
            flash("Keine Maschine angehakt.", "err")
            return redirect(request.referrer or "/")
        if request.form.get("mode") == "plan":
            try:
                when = datetime.datetime.strptime(request.form.get("when", ""), "%Y-%m-%dT%H:%M")
            except ValueError:
                flash("Bitte Datum und Uhrzeit für den geplanten Lauf angeben.", "err")
                return redirect(request.referrer or "/")
            if when <= datetime.datetime.now():
                flash("Der geplante Zeitpunkt liegt in der Vergangenheit.", "err")
                return redirect(request.referrer or "/")
            with LOCK:
                plans = load("schedule.json", [])
                plans.append({"id": uuid.uuid4().hex[:8], "when": when.strftime("%Y-%m-%d %H:%M"),
                              "names": [h["name"] for h in sel], "created": now(), "status": "geplant"})
                save("schedule.json", plans)
            flash(f"Update von {len(sel)} Maschine(n) geplant für {when.strftime('%d.%m.%Y %H:%M')}.", "ok")
            return redirect(request.referrer or "/")
        started = launch_update(sel, "Auswahl")
    else:
        sel = [h for h in visible_hosts() if h.get("enabled", True) and h.get("address") and (not grp or h["group"] == grp)
               and (not loc or h.get("location") == loc) and (not stat or status_key(h, st.get(h["name"], {})) == stat)
               and (not updf or updf in upd_keys(h, st.get(h["name"], {})))]
        # Update und Update Check nur dort, wo Updates offen sind (ohne Updates gibt es nichts zu pruefen)
        sel = [h for h in sel if (st.get(h["name"], {}).get("upd") or {}).get("ok") and st[h["name"]]["upd"].get("count")
               and (kind == "check" or not h.get("no_mass"))]
        started = launch_update(sel, label) if kind == "update" else launch_mass(kind, sel, label)
    if not started:
        flash("Keine passende Maschine mit offenen Updates.", "err")
    else:
        flash(("Probelauf" if kind == "check" else "Installation") + " gestartet – " + ", ".join(started)
              + ". Fortschritt unter „Läufe“.", "ok")
    return redirect(request.referrer or "/")


@app.post("/geplant/loeschen")
@run_required
def plan_delete():
    pid = request.form.get("id", "")
    if not can_do("plan"):
        abort(403)
    vis = {h["name"] for h in visible_hosts()}
    with LOCK:
        save("schedule.json", [x for x in load("schedule.json", []) if x["id"] != pid
                               or not (is_admin() or set(x["names"]) <= vis)])
    flash("Geplanter Update-Lauf gelöscht.", "ok")
    return redirect(request.referrer or "/")


def schedule_loop():
    """Geplante Update-Laeufe starten (schedule.json). Mehr als 6 h verpasst (Container war aus) -> "verpasst"."""
    while True:
        time.sleep(30)
        try:
            due = []
            with LOCK:
                plans = load("schedule.json", [])
                nowdt = datetime.datetime.now()
                for x in plans:
                    if x.get("status") != "geplant":
                        continue
                    w = datetime.datetime.strptime(x["when"], "%Y-%m-%d %H:%M")
                    if w > nowdt:
                        continue
                    x["status"] = "verpasst" if nowdt - w > datetime.timedelta(hours=6) else "gestartet"
                    x["started"] = now()
                    if x["status"] == "gestartet":
                        due.append(x)
                save("schedule.json", [x for x in plans if x["status"] == "geplant"
                                       or x.get("started", "") >= (nowdt - datetime.timedelta(days=2)).strftime("%Y-%m-%d")])
            for x in due:
                act = {h["name"] for h in hosts() if h.get("enabled", True) and h.get("address")}
                if x.get("kind") == "reboot":
                    stages = [[n for n in st if n in act] for st in (x.get("stages") or [[n] for n in x["names"]])]
                    stages = [st for st in stages if st]
                    if stages:
                        start_reboot(stages, int(x.get("wait") or 0))
                    continue
                sel = [h for h in hosts() if h["name"] in act and h["name"] in set(x["names"])]
                launch_update(sel, "geplant " + x["when"][8:10] + "." + x["when"][5:7] + ". " + x["when"][11:])
        except Exception:  # noqa: BLE001
            pass


@app.route("/maschine/neu", methods=["GET", "POST"])
@app.route("/maschine/<name>", methods=["GET", "POST"])
@login_required
def machine(name=None):
    if (request.method == "POST" or not name) and not is_admin():
        abort(403)
    if name and not can_see(host(name)):
        abort(404)
    h = host(name) if name else {"name": "", "address": "", "group": "linux", "user": "root", "port": 22,
                                 "enabled": True, "notes": "", "location": request.args.get("standort") or loc_names()[0]}
    if request.method == "POST":
        if request.form.get("delete") and name:
            with LOCK:
                save("hosts.json", [x for x in load("hosts.json", []) if x["name"] != name])
                st = load("status.json", {})
                st.pop(name, None)
                save("status.json", st)
            rename_in_perms("host", name, None)
            plan_host_changed(name, None, addr_list(h), [])
            try:
                os.unlink(p("facts", name + ".json"))
            except FileNotFoundError:
                pass
            flash(f"{display_name(h)} gelöscht.", "ok")
            return redirect("/")
        display = re.sub(r"\s+", " ", request.form.get("display", "")).strip()[:80]
        tech = request.form.get("name", "").strip() or (name if name else slugify(display))
        new = {
            "name": tech,
            "display": display if display and display != tech else "",
            "address": ", ".join(re.split(r"[,;\s]+", request.form.get("address", "").strip())).strip(", "),
            "group": request.form.get("group", "linux"),
            "user": request.form.get("user", "").strip(),
            "port": int(request.form.get("port") or (5985 if request.form.get("group") == "windows" else 22)),
            "enabled": bool(request.form.get("enabled")),
            "no_mass": bool(request.form.get("no_mass")),
            "notes": request.form.get("notes", "").strip()[:300],
            "profile": request.form.get("profile", ""),
            "location": request.form.get("location") if request.form.get("location") in loc_names() else loc_names()[0],
        }
        err = None
        if not display and not request.form.get("name", "").strip():
            err = "Bitte einen Anzeigenamen angeben."
        elif not NAME_RE.match(new["name"]):
            err = "Technischer Name: nur Buchstaben, Ziffern, Punkt, Minus, Unterstrich (kein Leerzeichen)."
        elif new["address"] and not all(ADDR_RE.match(a) for a in addr_list(new)):
            err = "Adresse ungueltig (mehrere Adressen mit Komma trennen)."
        elif len(addr_list(new)) > 5:
            err = "Höchstens 5 Adressen."
        elif new["group"] not in GROUPS:
            err = "Gruppe ungueltig."
        elif new["user"] and not USER_RE.match(new["user"]):
            err = "Benutzer ungueltig."
        elif new["profile"] and not any(x["id"] == new["profile"] and x["type"] == new["group"]
                                        for x in profiles_data()["profiles"]):
            err = "Das Zugangsprofil passt nicht zur Gruppe."
        with LOCK:
            all_h = load("hosts.json", [])
            if not err and new["name"] != name and any(x["name"] == new["name"] for x in all_h):
                err = "Diesen Namen gibt es schon."
            if err:
                flash(err, "err")
                return render_template("machine.html", h=new, name=name, f={}, s={}, st={}, playbooks=playbooks(),
                                       profiles=profiles_data())
            all_h = [x for x in all_h if x["name"] != name] + [new]
            save("hosts.json", all_h)
            if name:
                plan_host_changed(name, new["name"], addr_list(h), addr_list(new))
            if name and name != new["name"]:
                rename_in_perms("host", name, new["name"])
                st = load("status.json", {})
                if name in st:
                    st[new["name"]] = st.pop(name)
                    save("status.json", st)
                if os.path.exists(p("facts", name + ".json")):
                    os.replace(p("facts", name + ".json"), p("facts", new["name"] + ".json"))
        flash(f"{display_name(new)} gespeichert.", "ok")
        return redirect(url_for("machine", name=new["name"]))
    f = facts_of(name) if name else {}
    st = load("status.json", {}).get(name, {}) if name else {}
    runs = [r for r in load("runs/index.json", []) if name and (name in run_hosts(r) if r.get("hosts") else r["target"] in (name, h["group"], "all"))
            and can_see_run(r)][:15]
    pbs = playbooks_for(h) if name else []
    if not is_admin():  # Benutzer: nur die Update-Playbooks
        pbs = [x for x in pbs if x.startswith("updates-installieren-")]
    plan = [r for r in plan_rows()[1] if (r.get("host") == name or name in (r.get("vhosts") or [])) and r["src"] != "ziel"] if name and is_admin() else []
    return render_template("machine.html", h=h, name=name, f=f, s=summary(f), st=st, playbooks=pbs, plan=plan, kinds=IP_KINDS,
                           pb_default=f"updates-installieren-{h['group']}.yml", runs=runs, profiles=profiles_data(), plabel=profile_label(profile_for(h)) if name else "", facts_json=json.dumps(f, indent=1, ensure_ascii=False, default=str)[:400000])


def playbooks():
    try:
        return sorted(x for x in os.listdir(p("playbooks")) if PB_RE.match(x))
    except FileNotFoundError:
        return []


def playbook_targets(fn):
    """Ziele aus den hosts:-Zeilen eines Playbooks ("linux", "windows", "all", Maschinennamen)."""
    try:
        with open(p("playbooks", fn)) as f:
            plays = yaml.safe_load(f) or []
    except (OSError, yaml.YAMLError):
        return set()
    out = set()
    for play in plays if isinstance(plays, list) else []:
        if isinstance(play, dict) and play.get("hosts"):
            hs = play["hosts"] if isinstance(play["hosts"], list) else re.split(r"[,:]", str(play["hosts"]))
            out.update(x.strip() for x in hs if x.strip())
    return out


def playbooks_for(h):
    """Nur Playbooks, die fuer diese Maschine gelten (ihre Gruppe, "all"/"*" oder ihr Name)."""
    return [fn for fn in playbooks() if playbook_targets(fn) & {h["group"], h["name"], "all", "*"}]


@app.route("/playbooks", methods=["GET", "POST"])
@admin_required
def playbook_list():
    if request.method == "POST":
        fn = request.form.get("filename", "").strip()
        if not PB_RE.match(fn):
            flash("Dateiname muss auf .yml oder .yaml enden (nur Buchstaben, Ziffern, . _ -).", "err")
        elif request.form.get("delete"):
            try:
                os.unlink(p("playbooks", fn))
                flash(f"{fn} geloescht.", "ok")
            except FileNotFoundError:
                pass
            return redirect(url_for("playbook_list"))
        else:
            content = request.form.get("content", "").replace("\r\n", "\n")
            try:
                yaml.safe_load(content)
            except yaml.YAMLError as ex:
                flash(f"YAML-Fehler: {ex}", "err")
                return render_template("playbooks.html", items=playbooks(), edit=fn, content=content)
            with open(p("playbooks", fn), "w") as f:
                f.write(content)
            flash(f"{fn} gespeichert.", "ok")
            return redirect(url_for("playbook_list", datei=fn))
    edit = request.args.get("datei", "")
    content = ""
    if edit and PB_RE.match(edit) and os.path.exists(p("playbooks", edit)):
        with open(p("playbooks", edit)) as f:
            content = f.read()
    return render_template("playbooks.html", items=playbooks(), edit=edit, content=content)


@app.post("/playbook/start")
@run_required
def playbook_start():
    pb = request.form.get("playbook", "")
    target = request.form.get("target", "")
    if pb not in playbooks():
        abort(400)
    if is_admin():
        valid = {"all", *GROUPS, *(h["name"] for h in hosts() if h.get("enabled", True))}
    else:  # Benutzer: nur Update-Playbooks auf einzelne sichtbare Maschinen
        valid = {h["name"] for h in visible_hosts() if h.get("enabled", True)} if pb.startswith("updates-installieren-") else set()
    if target not in valid:
        abort(400 if is_admin() else 403)
    check = bool(request.form.get("check"))
    if not is_admin() and not can_do("upd_check" if check else "upd_install"):
        abort(403)
    rid = new_run("playbook", target, f"{pb} auf {target}" + (" (Probelauf)" if check else ""),
                  [target] if target not in ("all", *GROUPS) else None)
    start(playbook_job, rid, pb, target, check)
    return redirect(url_for("run_view", rid=rid))


@app.route("/laeufe")
@login_required
def runs():
    return render_template("runs.html", runs=[r for r in load("runs/index.json", []) if can_see_run(r)][:200])


@app.route("/laeufe/<rid>")
@login_required
def run_view(rid):
    if not re.match(r"^[0-9a-f-]+$", rid):
        abort(404)
    r = next((x for x in load("runs/index.json", []) if x["id"] == rid), None)
    if not r or not can_see_run(r):
        abort(404)
    try:
        with open(p("runs", rid + ".log")) as f:
            text = f.read()[-300000:]
    except FileNotFoundError:
        text = ""
    back = next((h for h in visible_hosts() if h["name"] == r.get("target")), None)
    lines = [(log_line_class(x), x) for x in text.splitlines()]
    probs = run_problems(text) if r["status"] not in ("ok", "laeuft") else []
    return render_template("run.html", r=r, text=text, lines=lines, probs=probs, back=back)


def log_line_class(line):
    s = re.sub(r"^\[\w+\] ", "", line).lstrip()
    if s.startswith(("fatal:", "unreachable:", "failed:", "ERROR!", "✗", "Fehler", "[ERROR]")) or "FAILED!" in s:
        return "lg-err"
    if s.startswith(("[WARNING]", "ACHTUNG", "  NICHT", "  Mögliche", "  Letzte", "  Bei ", "  Dann ", "  Ob ")):
        return "lg-warn"
    if s.startswith("✓"):
        return "lg-ok"
    if s.startswith(("TASK [", "PLAY [", "PLAY RECAP", "=====", "RUNNING HANDLER")):
        return "lg-head"
    return ""


def run_problems(text):
    """Fehler eines Laufs fuer die Zusammenfassung: je Maschine letzter fehlgeschlagener Task mit Meldung,
    dazu Abbruch-/Kettenmeldungen der UI selbst."""
    probs, task = {}, {}
    lines = text.splitlines()
    for i, line in enumerate(lines):
        pm = re.match(r"^(\[\w+\] )?", line)
        pre, s = pm[1] or "", line[pm.end():]
        tm = re.match(r"TASK \[(.*?)\]", s)
        if tm:
            task[pre] = tm[1]
            continue
        fm = re.match(r"(fatal|unreachable|failed): \[([^\]]+)\]", s)
        if fm:
            chunk = "\n".join(x[len(pre):] if pre and x.startswith(pre) else x for x in lines[i:i + 60])[:4000]
            parts = [x for k in ("msg", "module_stdout", "stderr", "stdout")
                     for x in re.findall(r'"' + k + r'": "(.*?)(?<!\\)"', chunk) if x.strip()]
            msg = " ".join(x.replace("\\r", " ").replace("\\n", " ").replace('\\"', '"') for x in parts[:3]) or s[fm.end():]
            probs[fm[2]] = {"host": fm[2], "task": task.get(pre, ""),
                            "kind": "nicht erreichbar" if fm[1] == "unreachable" else "fehlgeschlagen",
                            "msg": explain(msg)}
    out = list(probs.values())
    for i, line in enumerate(lines):
        s = re.sub(r"^\[\w+\] ", "", line)
        if s.startswith("✗") or s.startswith("ERROR!") or s.startswith("Fehler:"):
            more = []
            for x in lines[i + 1:i + 8]:  # eingerueckte Folgezeilen (Ursachen/Hinweise) mitnehmen
                if not x.startswith("  "):
                    break
                more.append(x.strip())
            out.append({"host": "", "task": "", "kind": "", "msg": " ".join([s.lstrip("✗ ").strip()] + more)})
    if not out:
        tail = [x for x in lines if x.strip()][-5:]
        out.append({"host": "", "task": "", "kind": "",
                    "msg": "Keine Fehlermeldung im Protokoll gefunden. Letzte Ausgabe: " + (" | ".join(tail) or "keine")})
    return out


@app.route("/einstellungen", methods=["GET", "POST"])
@admin_required
def settings():
    loc_nets_migrate()
    sec = load("secrets.json", {})
    if request.method == "POST" and request.form.get("form") == "password":
        old, new, rep_ = (request.form.get(k, "") for k in ("old_password", "new_password", "new_password2"))
        if not check_admin(old):
            flash("Aktuelles Passwort ist falsch.", "err")
        elif len(new) < 10:
            flash("Das neue Passwort muss mindestens 10 Zeichen haben.", "err")
        elif new != rep_:
            flash("Die beiden neuen Passwörter stimmen nicht überein.", "err")
        else:
            with LOCK:
                a = load("auth.json", {})
                a.update(hash=generate_password_hash(new), changed=now(), user=admin_user())
                save("auth.json", a, 0o600)
            flash("Admin-Passwort geändert.", "ok")
        return redirect(url_for("settings"))
    if request.method == "POST" and request.form.get("form") == "updates":
        with LOCK:
            s = settings_data()
            s["upd_nightly"] = bool(request.form.get("upd_nightly"))
            t = request.form.get("upd_time", "")
            if re.match(r"^([01][0-9]|2[0-3]):[0-5][0-9]$", t):
                s["upd_time"] = t
            save("settings.json", s)
        flash("Update-Prüfung gespeichert.", "ok")
        return redirect(url_for("settings") + "#updates")
    if request.method == "POST" and request.form.get("form") == "prep":
        nets, bad = parse_cidrs(request.form.get("fw_net"))
        if bad:
            flash("Ungültige Netze: " + ", ".join(bad) + " (Format z. B. 192.168.1.0/24)", "err")
        else:
            with LOCK:
                s = settings_data()
                s["fw_net"] = ", ".join(nets)
                save("settings.json", s)
            flash("Netz für die Freigaben gespeichert.", "ok")
        return redirect(url_for("settings") + "#vorbereiten")
    if request.method == "POST" and request.form.get("form") == "location":
        location_action(request.form)
        return redirect(url_for("settings") + "#standorte")
    if request.method == "POST" and request.form.get("form") == "defaults":
        with LOCK:
            sec = profiles_data()
            for g in GROUPS:
                v = request.form.get("default_" + g, "")
                if any(x["id"] == v and x["type"] == g for x in sec["profiles"]):
                    sec["defaults"][g] = v
            save("secrets.json", sec, 0o600)
        flash("Standardprofile gespeichert.", "ok")
        return redirect(url_for("settings"))
    try:
        with open(p("ssh", "id_ed25519.pub")) as f:
            pub = f.read().strip()
    except FileNotFoundError:
        pub = "(noch kein Schluessel)"
    try:
        ver = subprocess.run(["ansible", "--version"], capture_output=True, text=True, timeout=30).stdout.splitlines()[:1]
    except (OSError, subprocess.TimeoutExpired):
        ver = []
    sec = profiles_data()
    conf = settings_data()
    used = {}
    for h in hosts():
        pr = profile_for(h, sec)
        if pr:
            used.setdefault(pr["id"], []).append(h["name"])
    loc_count = {}
    for h in hosts():
        loc_count[h.get("location")] = loc_count.get(h.get("location"), 0) + 1
    return render_template("settings.html", pub=pub, sec=sec, ver=ver[0] if ver else "", auth=load("auth.json", {}),
                           used=used, label=profile_label, locs=locations(), loc_count=loc_count, pnets=loc_net_choices(suggest=False), dev_count=loc_device_count(), conf=conf,
                           fwn=fw_nets(conf), fwn_list=[x.strip() for x in fw_nets(conf).split(",")])


def parse_cidrs(raw):
    """Komma-/Leerzeichen-getrennte IPv4-Netze (CIDR) pruefen und normalisieren."""
    ok, bad = [], []
    for x in [x.strip() for x in re.split(r"[,\s;]+", raw or "") if x.strip()]:
        try:
            ok.append(str(ipaddress.ip_network(x, strict=False)))
        except ValueError:
            bad.append(x)
    return ok, bad


def fw_nets(conf):
    """Netze fuer die Firewall-Freigaben: Einstellung, sonst Praefixe des ersten Standorts, sonst Beispiel."""
    if conf.get("fw_net"):
        return conf["fw_net"]
    out = []
    for loc in locations()[:1]:
        out += [x["cidr"] for x in load("ipplan.json", {}).get("nets", []) if x.get("location") == loc["name"]]
        for pre in loc.get("nets", []):
            parts = [x for x in pre.split(".") if x]
            if 1 <= len(parts) <= 4 and all(x.isdigit() for x in parts):
                net = ".".join(parts + ["0"] * (4 - len(parts))) + "/" + str(8 * len(parts))
                if net not in out:
                    out.append(net)
    return ", ".join(out) or "192.168.1.0/24"


def parse_nets(raw):
    nets = [x.strip() for x in re.split(r"[,\s;]+", raw or "") if x.strip()]
    bad = [x for x in nets if not NET_RE.match(x)]
    return nets, bad


def location_action(f):
    """Standort anlegen / umbenennen / Netze aendern / verschieben / loeschen."""
    act = f.get("act", "")
    with LOCK:
        locs = locations()
        names = [x["name"] for x in locs]
        idx = int(f.get("idx", -1)) if f.get("idx", "").lstrip("-").isdigit() else -1
        if act == "add":
            name = f.get("name", "").strip()
            nets, bad = parse_nets(f.get("nets", ""))
            if not LOCNAME_RE.match(name) or name in names:
                flash("Name fehlt, ist ungültig oder existiert schon.", "err")
            elif bad:
                flash("Ungültige Netze: " + ", ".join(bad) + " (Beispiel: 192.168.2.)", "err")
            else:
                locs.append({"name": name, "nets": nets})
                save("locations.json", locs)
                flash(f"Standort „{name}“ angelegt.", "ok")
            return
        if not 0 <= idx < len(locs):
            abort(400)
        old = locs[idx]["name"]
        if act == "nets":  # Netze aus dem Netzplan zuordnen; ein Netz gehoert hoechstens zu einem Standort
            want = set(f.getlist("net"))
            d = load("ipplan.json", {})
            for n in d.get("nets", []):
                if n["id"] in want and n.get("location") in (None, "", old):
                    n["location"] = old
                elif n["id"] not in want and n.get("location") == old:
                    n["location"] = ""
            added = take_new_nets(d, {k: old for k in want if k.startswith("new:")})
            save("ipplan.json", d)
            loc_prefix_cleanup(d)
            flash(f"Standort „{old}“: {sum(1 for n in d.get('nets', []) if n.get('location') == old)} Netz(e) zugeordnet"
                  + (f", davon {len(added)} neu in den Netzplan übernommen" if added else "") + ".", "ok")
            return
        if act == "save":
            name = f.get("name", "").strip()
            nets, bad = parse_nets(f.get("nets") if "nets" in f else ", ".join(locs[idx].get("nets", [])))
            if not LOCNAME_RE.match(name) or (name != old and name in names):
                flash("Name ungültig oder schon vergeben.", "err")
                return
            if bad:
                flash("Ungültige Netze: " + ", ".join(bad) + " (Beispiel: 192.168.2.)", "err")
                return
            locs[idx] = {"name": name, "nets": nets}
            save("locations.json", locs)
            if name != old:
                hs = load("hosts.json", [])
                for h in hs:
                    if h.get("location") == old:
                        h["location"] = name
                save("hosts.json", hs)
                d = load("ipplan.json", {})
                for n in d.get("nets", []):
                    if n.get("location") == old:
                        n["location"] = name
                save("ipplan.json", d)
                rename_in_perms("location", old, name)
            flash(f"Standort „{name}“ gespeichert.", "ok")
        elif act in ("up", "down"):
            j = idx - 1 if act == "up" else idx + 1
            if 0 <= j < len(locs):
                locs[idx], locs[j] = locs[j], locs[idx]
                save("locations.json", locs)
        elif act == "delete":
            if len(locs) == 1:
                flash("Der letzte Standort kann nicht gelöscht werden.", "err")
                return
            hs = load("hosts.json", [])
            affected = [h for h in hs if h.get("location") == old]
            target = f.get("move_to", "")
            if affected and (target not in names or target == old):
                flash(f"„{old}“ hat noch {len(affected)} Maschine(n) – bitte wählen, wohin sie verschoben werden.", "err")
                return
            for h in affected:
                h["location"] = target
            if affected:
                save("hosts.json", hs)
            d = load("ipplan.json", {})
            for n in d.get("nets", []):
                if n.get("location") == old:
                    n["location"] = target if target in names and target != old else ""
            save("ipplan.json", d)
            del locs[idx]
            save("locations.json", locs)
            rename_in_perms("location", old, None)
            flash(f"Standort „{old}“ gelöscht" + (f", {len(affected)} Maschine(n) nach „{target}“ verschoben." if affected else "."), "ok")


@app.route("/profil/neu", methods=["GET", "POST"])
@app.route("/profil/<pid>", methods=["GET", "POST"])
@admin_required
def profile_edit(pid=None):
    sec = profiles_data()
    pr = next((x for x in sec["profiles"] if x["id"] == pid), None) if pid else blank_profile(request.args.get("typ", "linux"))
    if pr is None or pr["type"] not in GROUPS:
        abort(404)
    if request.method == "POST":
        if request.form.get("delete") and pid:
            users = [h["name"] for h in hosts() if h.get("profile") == pid]
            if pid in sec["defaults"].values():
                flash("Das ist ein Standardprofil – erst ein anderes als Standard wählen.", "err")
            elif users:
                flash("Wird noch verwendet von: " + ", ".join(users), "err")
            else:
                with LOCK:
                    sec["profiles"] = [x for x in sec["profiles"] if x["id"] != pid]
                    save("secrets.json", sec, 0o600)
                flash("Profil gelöscht.", "ok")
                return redirect(url_for("settings"))
            return redirect(url_for("profile_edit", pid=pid))
        f = request.form
        new = dict(pr)
        new.update(name=f.get("name", "").strip()[:80], user=f.get("user", "").strip())
        if pr["type"] == "linux":
            new.update(auth=f.get("auth") if f.get("auth") in ("key", "password") else "key",
                       become=f.get("become") if f.get("become") in ("none", "sudo", "su") else "none",
                       become_user=f.get("become_user", "").strip() or "root")
        else:
            new.update(transport=f.get("transport") if f.get("transport") in ("ntlm", "kerberos", "credssp", "basic") else "ntlm")
        for k in ("password", "become_password"):
            if f.get(k):
                new[k] = f[k]
            if f.get("clear_" + k):
                new[k] = ""
        if new["auth"] != "password" and pr["type"] == "linux":
            new["password"] = ""
        if new["become"] == "none":
            new["become_password"] = ""
        err = None
        if not new["name"]:
            err = "Bitte einen Namen angeben."
        elif new["user"] and not USER_RE.match(new["user"]):
            err = "Benutzer ungültig."
        elif not USER_RE.match(new["become_user"] or "root"):
            err = "Zielbenutzer ungültig."
        if err:
            flash(err, "err")
            return render_template("profile.html", pr=new, pid=pid)
        with LOCK:
            sec = profiles_data()
            if not pid:
                base = re.sub(r"[^a-z0-9]+", "-", new["name"].lower()).strip("-")[:30] or "profil"
                new["id"] = base
                i = 2
                while any(x["id"] == new["id"] for x in sec["profiles"]):
                    new["id"] = f"{base}-{i}"
                    i += 1
                sec["profiles"].append(new)
            else:
                sec["profiles"] = [new if x["id"] == pid else x for x in sec["profiles"]]
            save("secrets.json", sec, 0o600)
        flash(f'Profil „{new["name"]}“ gespeichert.', "ok")
        return redirect(url_for("settings"))
    return render_template("profile.html", pr=pr, pid=pid)



USERNAME_RE = re.compile(r"^[A-Za-z0-9][A-Za-z0-9._@-]{1,40}$")


def pw_problem(new, rep_):
    if len(new) < 10:
        return "Das Passwort muss mindestens 10 Zeichen haben."
    if new != rep_:
        return "Die beiden Passwörter stimmen nicht überein."
    return None


def perms_summary(u):
    out = []
    for loc, v in (u.get("perms") or {}).items():
        what = {"*": "alle", "group:linux": "alle Linux", "group:windows": "alle Windows"}.get(v) if isinstance(v, str) else f"{len(v)} Maschine(n)"
        out.append(f"{loc or 'ohne Standort'}: {what}")
    return out


@app.route("/benutzer")
@admin_required
def user_list():
    gname = {g["id"]: g["name"] for g in groups_data()}
    return render_template("users.html", users=users_data(), summary=perms_summary, now_ts=time.time(), actions=ACTIONS,
                           eff_actions=eff_actions, gname=gname)


@app.route("/benutzer/neu", methods=["GET", "POST"])
@app.route("/benutzer/<uname>", methods=["GET", "POST"])
@admin_required
def user_edit(uname=None):
    u = find_user(uname) if uname else {"name": "", "source": "local", "email": "", "actions": [], "groups": [], "perms": {}}
    if u is None:
        abort(404)
    hs = hosts()
    locs = loc_names() + ([""] if any(not h.get("location") for h in hs) else [])

    def store(name, **kw):
        with LOCK:
            us = users_data()
            for x in us:
                if x["name"] == name:
                    x.update(kw)
                    for k, v in kw.items():
                        if v is None:
                            x.pop(k, None)
            save("users.json", us, 0o600)

    if request.method == "POST":
        act = request.form.get("act", "save")
        if act == "delete" and uname:
            with LOCK:
                save("users.json", [x for x in users_data() if x["name"] != uname], 0o600)
            flash(f"Benutzer {uname} gelöscht.", "ok")
            return redirect(url_for("user_list"))
        if act == "reset2fa" and uname:
            store(uname, totp=None, totp_last=None)
            flash(f"Zwei-Faktor-Anmeldung für {uname} zurückgesetzt – Anmeldung jetzt nur mit Passwort.", "ok")
            return redirect(url_for("user_edit", uname=uname))
        if act == "resetpw" and uname and u.get("source") != "ad":  # Zufallspasswort, einmal anzeigen, beim Login aendern
            pw = gen_password()
            store(uname, hash=generate_password_hash(pw), must_change=True, invite=None, changed=now())
            flash(f"Neues Passwort für {uname}: {pw}   – nur jetzt sichtbar; muss beim nächsten Login geändert werden.", "ok")
            return redirect(url_for("user_edit", uname=uname))
        if act in ("invite", "resetmail") and uname:
            if not u.get("email"):
                flash("Für diesen Benutzer ist keine E-Mail-Adresse eingetragen.", "err")
                return redirect(url_for("user_edit", uname=uname))
            try:
                tok = None
                if u.get("source") != "ad":
                    tmp = dict(u)
                    tok = make_invite(tmp)
                    store(uname, invite=tmp["invite"])
                invite_mail(u, tok)
                flash(f"E-Mail an {u['email']} gesendet.", "ok")
            except Exception as ex:  # noqa: BLE001
                flash(f"E-Mail konnte nicht gesendet werden: {ex}", "err")
            return redirect(url_for("user_edit", uname=uname))
        name = uname or request.form.get("name", "").strip()
        email = request.form.get("email", "").strip()
        perms = parse_perms(request.form, locs, hs)
        actions = [k for k in ACTIONS if request.form.get("a_" + k)]
        gids = {g["id"] for g in groups_data()}
        ugroups = [x for x in request.form.getlist("grp") if x in gids]
        is_ad = u.get("source") == "ad"
        new_pw, rep_ = request.form.get("password", ""), request.form.get("password2", "")
        send_inv = bool(request.form.get("send_invite")) and not uname
        err = None
        if not uname and (not USERNAME_RE.match(name) or name == admin_user() or find_user(name) or find_login(name)):
            err = "Benutzername ungültig oder schon vergeben (2–41 Zeichen: Buchstaben, Ziffern, . _ @ -)."
        elif email and not re.match(r"^[^@\s]+@[^@\s]+\.[^@\s]+$", email):
            err = "E-Mail-Adresse ungültig."
        elif send_inv and not email:
            err = "Für die Einladung wird eine E-Mail-Adresse gebraucht."
        elif not is_ad and not send_inv and (new_pw or not uname) and pw_problem(new_pw, rep_):
            err = pw_problem(new_pw, rep_)
        if err:
            flash(err, "err")
            return render_template("user.html", u={**u, "name": name, "email": email, "actions": actions, "groups": ugroups,
                                                    "perms": perms}, uname=uname, locs=locs, hs=hs, **user_ctx())
        with LOCK:
            us = users_data()
            cur = next((x for x in us if x["name"] == name), None)
            if cur is None:
                cur = {"name": name, "source": "local", "created": now()}
                us.append(cur)
            cur.update(actions=actions, groups=ugroups, perms=perms, email=email, changed=now())
            cur.pop("can_run", None)
            if new_pw and not is_ad:
                cur["hash"] = generate_password_hash(new_pw)
                cur.pop("must_change", None)
                if request.form.get("must_change"):
                    cur["must_change"] = True
            tok = make_invite(cur) if send_inv else None
            save("users.json", us, 0o600)
        msg = f"Benutzer {name} gespeichert."
        if send_inv:
            try:
                invite_mail(cur, tok)
                msg += f" Einladung an {email} gesendet."
            except Exception as ex:  # noqa: BLE001
                flash(f"Benutzer angelegt, aber die Einladung konnte nicht gesendet werden: {ex}", "err")
        if not perms and not ugroups:
            flash(msg + " Achtung: weder Standorte noch Gruppe – sieht nichts.", "err")
        else:
            flash(msg, "ok")
        return redirect(url_for("user_edit", uname=name))
    return render_template("user.html", u=u, uname=uname, locs=locs, hs=hs, **user_ctx())


def user_ctx():
    return {"mail_ok": bool(dir_conf()["mail"]["host"]), "now_ts": time.time(), "actions": ACTIONS, "all_groups": groups_data(),
            "own_actions": own_actions, "eff_actions": eff_actions}


def parse_perms(form, locs, hs):
    perms = {}
    for i, loc in enumerate(locs):
        mode = form.get(f"m{i}", "")
        if mode == "all":
            perms[loc] = "*"
        elif mode in ("linux", "windows"):
            perms[loc] = "group:" + mode
        elif mode == "sel":
            names = [x for x in form.getlist(f"h{i}") if any(h["name"] == x and (h.get("location") or "") == loc for h in hs)]
            if names:
                perms[loc] = names
    return perms


@app.route("/benutzer/gruppen")
@admin_required
def group_list():
    us = users_data()
    members = {g["id"]: [u["name"] for u in us if g["id"] in (u.get("groups") or [])] for g in groups_data()}
    return render_template("groups.html", grps=groups_data(), members=members, summary=perms_summary, actions=ACTIONS)


@app.route("/benutzer/gruppe/neu", methods=["GET", "POST"])
@app.route("/benutzer/gruppe/<gid>", methods=["GET", "POST"])
@admin_required
def group_edit(gid=None):
    g = next((x for x in groups_data() if x["id"] == gid), None) if gid else {"id": "", "name": "", "actions": [], "perms": {}}
    if g is None:
        abort(404)
    hs = hosts()
    locs = loc_names() + ([""] if any(not h.get("location") for h in hs) else [])
    us = users_data()
    if request.method == "POST":
        if request.form.get("act") == "delete" and gid:
            with LOCK:
                save("groups.json", [x for x in groups_data() if x["id"] != gid], 0o600)
                us = users_data()
                for u in us:
                    if gid in (u.get("groups") or []):
                        u["groups"] = [x for x in u["groups"] if x != gid]
                save("users.json", us, 0o600)
            flash(f"Gruppe {g['name']} gelöscht.", "ok")
            return redirect(url_for("group_list"))
        name = re.sub(r"\s+", " ", request.form.get("name", "")).strip()[:60]
        new = {"name": name, "actions": [k for k in ACTIONS if request.form.get("a_" + k)], "perms": parse_perms(request.form, locs, hs)}
        if not name or not LOCNAME_RE.match(name) or any(x["name"].lower() == name.lower() and x["id"] != gid for x in groups_data()):
            flash("Name fehlt, ist ungültig oder schon vergeben.", "err")
            return render_template("group.html", g={**g, **new}, gid=gid, locs=locs, hs=hs, actions=ACTIONS, us=us,
                                   members=set(request.form.getlist("member")))
        with LOCK:
            gs = groups_data()
            cur = next((x for x in gs if x["id"] == gid), None)
            if cur is None:
                cur = {"id": uuid.uuid4().hex[:8], "created": now()}
                gs.append(cur)
            cur.update(new, changed=now())
            save("groups.json", gs, 0o600)
            mem = set(request.form.getlist("member"))
            us = users_data()
            for u in us:
                have = cur["id"] in (u.get("groups") or [])
                if (u["name"] in mem) != have:
                    u["groups"] = [x for x in (u.get("groups") or []) if x != cur["id"]] + ([cur["id"]] if u["name"] in mem else [])
            save("users.json", us, 0o600)
        flash(f"Gruppe {name} gespeichert.", "ok")
        return redirect(url_for("group_edit", gid=cur["id"]))
    return render_template("group.html", g=g, gid=gid, locs=locs, hs=hs, actions=ACTIONS, us=us,
                           members={u["name"] for u in us if gid and gid in (u.get("groups") or [])})


# ---------------------------------------------------------------- E-Mail und Active Directory
# directory.json (0600): {"mail": {...}, "ad": {...}}; Passwoerter darin im Klartext (wie secrets.json), nur im Daten-Volume.
MAIL_DEFAULT = {"host": "", "port": 587, "security": "starttls", "user": "", "password": "", "sender": "", "base_url": ""}
AD_DEFAULT = {"enabled": False, "servers": "", "port": 389, "security": "starttls", "verify": False, "base_dn": "",
              "bind_user": "", "bind_password": "", "domain": "", "user_filter": ""}
INVITE_HOURS = 72


def dir_conf():
    d = load("directory.json", {})
    return {"mail": {**MAIL_DEFAULT, **(d.get("mail") or {})}, "ad": {**AD_DEFAULT, **(d.get("ad") or {})}}


def base_url():
    b = dir_conf()["mail"]["base_url"].strip().rstrip("/")
    return b or (request.url_root.rstrip("/") if has_request_context() else "")


def send_mail(to, subject, body):
    m = dir_conf()["mail"]
    if not m["host"] or not m["sender"]:
        raise RuntimeError("E-Mail ist nicht eingerichtet (Benutzer › E-Mail & AD).")
    msg = EmailMessage()
    msg["From"], msg["To"], msg["Subject"] = m["sender"], to, subject
    msg.set_content(body)
    ctx = ssl.create_default_context()
    port = int(m["port"] or 0)
    if m["security"] == "ssl":
        srv = smtplib.SMTP_SSL(m["host"], port or 465, timeout=20, context=ctx)
    else:
        srv = smtplib.SMTP(m["host"], port or 587, timeout=20)
        if m["security"] == "starttls":
            srv.starttls(context=ctx)
    with srv:
        if m["user"]:
            srv.login(m["user"], m["password"])
        srv.send_message(msg)


def gen_password(n=16):
    alpha = "ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz23456789"
    while True:
        pw = "".join(secrets.choice(alpha + "!#%+-=?") for _ in range(n))
        if re.search(r"[A-Z]", pw) and re.search(r"[a-z]", pw) and re.search(r"[0-9]", pw) and re.search(r"[!#%+\-=?]", pw):
            return pw


def make_invite(u):
    t = secrets.token_urlsafe(32)
    u["invite"] = {"hash": hashlib.sha256(t.encode()).hexdigest(), "expires": int(time.time()) + INVITE_HOURS * 3600}
    return t


def invite_mail(u, token=None):
    """Einladung bzw. Passwort-Link (lokal) oder Zugangsinfo (AD) per E-Mail."""
    url = base_url()
    if u.get("source") == "ad":
        body = (f"Hallo {u.get('display') or u['name']},\n\ndu hast jetzt Zugriff auf die Ansible-UI:\n{url}/\n\n"
                f"Anmeldung mit deinem Domänen-Benutzer „{u['name']}“ und deinem gewohnten Windows-Passwort.\n")
        subject = "Zugang zur Ansible-UI"
    else:
        body = (f"Hallo {u['name']},\n\nfür dich wurde ein Zugang zur Ansible-UI eingerichtet bzw. zurückgesetzt.\n"
                f"Über diesen Link legst du dein Passwort fest (gültig {INVITE_HOURS} Stunden):\n\n{url}/einladung/{token}\n\n"
                f"Benutzername: {u['name']}\n\nWenn du das nicht erwartet hast, kannst du diese E-Mail ignorieren.\n")
        subject = "Einladung zur Ansible-UI"
    send_mail(u["email"], subject, body)


def find_login(name):
    """Anmeldename -> Benutzer; AD-Benutzer ohne Gross-/Kleinschreibung und auch als DOMAENE\\name oder name@domain."""
    u = find_user(name)
    if u:
        return u
    short = name.split("\\")[-1].split("@")[0].lower()
    return next((x for x in users_data() if x.get("source") == "ad" and x["name"].lower() == short), None)


def _ldap():
    import ldap3  # noqa: PLC0415 - nur noetig, wenn AD benutzt wird
    return ldap3


def ad_connection(conf, user=None, password=None):
    """Verbindung zum ersten erreichbaren DC; Rueckgabe (conn, fehler)."""
    ldap3 = _ldap()
    hosts_ = [h.strip() for h in re.split(r"[,\s;]+", conf["servers"]) if h.strip()]
    if not hosts_:
        return None, "Kein Domänencontroller eingetragen."
    tls = ldap3.Tls(validate=ssl.CERT_REQUIRED if conf["verify"] else ssl.CERT_NONE)
    last = ""
    for h in hosts_:
        try:
            srv = ldap3.Server(h, port=int(conf["port"] or (636 if conf["security"] == "ldaps" else 389)),
                               use_ssl=conf["security"] == "ldaps", tls=tls, get_info=ldap3.NONE, connect_timeout=5)
            c = ldap3.Connection(srv, user=user, password=password, receive_timeout=10, raise_exceptions=False,
                                 authentication=ldap3.SIMPLE if user else ldap3.ANONYMOUS)
            c.open()  # gibt nichts zurueck - Zustand ueber c.closed pruefen
            if c.closed:
                last = f"{h}: nicht erreichbar ({c.last_error or 'keine Verbindung'})"
                continue
            if conf["security"] == "starttls" and not c.start_tls():
                last = f"{h}: StartTLS fehlgeschlagen ({c.result.get('description')})"
                continue
            if not c.bind():
                return None, f"{h}: Anmeldung abgelehnt ({c.result.get('description')})"
            return c, ""
        except Exception as ex:  # noqa: BLE001
            last = f"{h}: {ex}"
    return None, last or "keine Verbindung"


def ad_service():
    conf = dir_conf()["ad"]
    if not conf["enabled"]:
        return None, "AD ist nicht aktiviert."
    if not conf["bind_user"] or not conf["bind_password"]:
        return None, "Dienstkonto (Benutzer/Passwort) fehlt."
    return ad_connection(conf, conf["bind_user"], conf["bind_password"])


AD_ATTRS = ["sAMAccountName", "displayName", "mail", "userPrincipalName", "distinguishedName", "userAccountControl"]


def ad_entry(e):
    a = e.entry_attributes_as_dict
    one = lambda k: (a.get(k) or [""])[0]  # noqa: E731
    return {"sam": str(one("sAMAccountName")), "display": str(one("displayName")), "mail": str(one("mail")),
            "upn": str(one("userPrincipalName")), "dn": str(e.entry_dn),
            "disabled": bool(int(one("userAccountControl") or 0) & 2)}


def ad_filter(inner):
    extra = dir_conf()["ad"]["user_filter"].strip()
    if extra and not extra.startswith("("):
        extra = f"({extra})"
    return f"(&(objectCategory=person)(objectClass=user){inner}{extra})"


def ad_search(q, limit=50):
    c, err = ad_service()
    if not c:
        return [], err
    esc = _ldap().utils.conv.escape_filter_chars(q.strip())
    inner = f"(|(sAMAccountName=*{esc}*)(displayName=*{esc}*)(mail=*{esc}*))" if esc else "(sAMAccountName=*)"
    try:
        c.search(dir_conf()["ad"]["base_dn"], ad_filter(inner), attributes=AD_ATTRS, size_limit=limit)
        return sorted((ad_entry(e) for e in c.entries), key=lambda x: (x["display"] or x["sam"]).lower()), ""
    finally:
        c.unbind()


def ad_lookup(sam):
    c, err = ad_service()
    if not c:
        return None, err
    esc = _ldap().utils.conv.escape_filter_chars(sam)
    try:
        c.search(dir_conf()["ad"]["base_dn"], ad_filter(f"(sAMAccountName={esc})"), attributes=AD_ATTRS, size_limit=2)
        return (ad_entry(c.entries[0]) if len(c.entries) == 1 else None), ("" if c.entries else "nicht gefunden (oder durch Filter ausgeschlossen)")
    finally:
        c.unbind()


def ad_authenticate(u, pw):
    """AD-Anmeldung: Konto per Dienstkonto suchen (aktuell, aktiv, Filter), dann mit seinem DN und Passwort binden."""
    if not pw:  # leeres Passwort = anonymer Bind, wuerde "klappen"
        return False, "leeres Passwort"
    try:
        e, err = ad_lookup(u["name"])
        if not e:
            return False, err
        if e["disabled"]:
            return False, "Konto im AD deaktiviert"
        c, err = ad_connection(dir_conf()["ad"], e["dn"], pw)
        if not c:
            return False, err
        c.unbind()
        with LOCK:  # Anzeigename/E-Mail aktuell halten
            us = users_data()
            for x in us:
                if x["name"] == u["name"]:
                    x.update(ad_dn=e["dn"], display=e["display"] or x.get("display", ""), email=x.get("email") or e["mail"])
            save("users.json", us, 0o600)
        return True, ""
    except Exception as ex:  # noqa: BLE001
        return False, str(ex)


@app.route("/benutzer/verzeichnis", methods=["GET", "POST"])
@admin_required
def directory_settings():
    if request.method == "POST":
        form = request.form.get("form")
        d = load("directory.json", {})
        if form == "mail":
            m = {**MAIL_DEFAULT, **(d.get("mail") or {})}
            for k in ("host", "user", "sender", "base_url"):
                m[k] = request.form.get(k, "").strip()
            m["port"] = int(request.form.get("port") or 0) or (465 if request.form.get("security") == "ssl" else 587)
            m["security"] = request.form.get("security") if request.form.get("security") in ("starttls", "ssl", "none") else "starttls"
            if request.form.get("password"):
                m["password"] = request.form.get("password")
            if request.form.get("clear_password"):
                m["password"] = ""
            d["mail"] = m
            save("directory.json", d, 0o600)
            flash("E-Mail-Einstellungen gespeichert.", "ok")
            if request.form.get("test_to"):
                try:
                    send_mail(request.form["test_to"].strip(), "Ansible-UI: Test-E-Mail", "Die E-Mail-Einstellungen der Ansible-UI funktionieren.\n")
                    flash(f"Test-E-Mail an {request.form['test_to'].strip()} gesendet.", "ok")
                except Exception as ex:  # noqa: BLE001
                    flash(f"Test-E-Mail fehlgeschlagen: {ex}", "err")
            return redirect(url_for("directory_settings") + "#mail")
        if form == "ad":
            a = {**AD_DEFAULT, **(d.get("ad") or {})}
            for k in ("servers", "base_dn", "bind_user", "domain", "user_filter"):
                a[k] = request.form.get(k, "").strip()
            a["security"] = request.form.get("security") if request.form.get("security") in ("starttls", "ldaps", "none") else "starttls"
            a["port"] = int(request.form.get("port") or 0) or (636 if a["security"] == "ldaps" else 389)
            a["verify"] = bool(request.form.get("verify"))
            a["enabled"] = bool(request.form.get("enabled"))
            if request.form.get("bind_password"):
                a["bind_password"] = request.form.get("bind_password")
            d["ad"] = a
            save("directory.json", d, 0o600)
            flash("AD-Einstellungen gespeichert.", "ok")
            if request.form.get("test"):
                try:
                    found, err = ad_search("", limit=500)
                    if err:
                        flash(f"AD-Test fehlgeschlagen: {err}", "err")
                    else:
                        flash(f"AD-Verbindung ok – {len(found)} Benutzer gefunden (max. 500 gezählt).", "ok")
                except Exception as ex:  # noqa: BLE001
                    flash(f"AD-Test fehlgeschlagen: {ex}", "err")
            return redirect(url_for("directory_settings") + "#ad")
    c = dir_conf()
    return render_template("directory.html", mail=c["mail"], ad=c["ad"])


@app.route("/benutzer/ad", methods=["GET", "POST"])
@admin_required
def ad_add():
    if request.method == "POST":
        sam = request.form.get("sam", "")
        e, err = ad_lookup(sam)
        if not e:
            flash(f"AD-Benutzer nicht übernommen: {err}", "err")
            return redirect(url_for("ad_add", q=sam))
        if e["sam"] == admin_user() or find_user(e["sam"]) or find_login(e["sam"]):
            flash(f"Einen Benutzer „{e['sam']}“ gibt es schon.", "err")
            return redirect(url_for("ad_add", q=sam))
        with LOCK:
            us = users_data()
            us.append({"name": e["sam"], "source": "ad", "display": e["display"], "email": e["mail"], "ad_dn": e["dn"],
                       "actions": [], "groups": [], "perms": {}, "created": now(), "changed": now()})
            save("users.json", us, 0o600)
        flash(f"AD-Benutzer {e['display'] or e['sam']} übernommen – jetzt die Rechte festlegen.", "ok")
        return redirect(url_for("user_edit", uname=e["sam"]))
    q = request.args.get("q", "")
    res, err = ([], "")
    if "q" in request.args:
        try:
            res, err = ad_search(q)
        except Exception as ex:  # noqa: BLE001
            err = str(ex)
    have = {u["name"].lower() for u in users_data()}
    return render_template("ad_add.html", q=q, res=res, err=err, have=have, conf=dir_conf()["ad"])


@app.route("/einladung/<token>", methods=["GET", "POST"])
def invite(token):
    th = hashlib.sha256(token.encode()).hexdigest()
    u = next((x for x in users_data() if (x.get("invite") or {}).get("hash") == th), None)
    if not u or u["invite"]["expires"] < time.time():
        return render_template("invite.html", u=None)
    if request.method == "POST":
        new, rep_ = request.form.get("new_password", ""), request.form.get("new_password2", "")
        if pw_problem(new, rep_):
            flash(pw_problem(new, rep_), "err")
        else:
            with LOCK:
                us = users_data()
                for x in us:
                    if x["name"] == u["name"]:
                        x["hash"], x["changed"] = generate_password_hash(new), now()
                        x.pop("invite", None)
                        x.pop("must_change", None)
                save("users.json", us, 0o600)
            flash("Passwort gespeichert – jetzt anmelden.", "ok")
            return redirect(url_for("login"))
    return render_template("invite.html", u=u)

@app.route("/passwort", methods=["GET", "POST"])
@login_required
def own_password():
    if is_admin():
        return redirect(url_for("settings") + "#passwort")
    if (cur_user() or {}).get("source") == "ad":
        flash("Du meldest dich mit deinem Domänen-Konto an – das Passwort änderst du in Windows bzw. im AD.", "ok")
        return redirect("/")
    if request.method == "POST":
        u = cur_user()
        old, new, rep_ = (request.form.get(k, "") for k in ("old_password", "new_password", "new_password2"))
        if not check_password_hash(u["hash"], old):
            flash("Aktuelles Passwort ist falsch.", "err")
        elif pw_problem(new, rep_):
            flash(pw_problem(new, rep_), "err")
        else:
            with LOCK:
                us = users_data()
                for x in us:
                    if x["name"] == u["name"]:
                        x["hash"], x["changed"] = generate_password_hash(new), now()
                        x.pop("must_change", None)
                save("users.json", us, 0o600)
            flash("Passwort geändert.", "ok")
            return redirect("/")
    return render_template("password.html")


# ---------------------------------------------------------------- Netzwerkscan
# Sucht Geraete per TCP-Port (und Ping, falls im Container vorhanden). Gefundene Geraete lassen sich mit Gruppe,
# Zugangsprofil und Standort versehen, per Ansible-Ping testen (ohne sie anzulegen) und dann als Maschinen uebernehmen.
SCAN_PORTS = {22: "SSH", 5985: "WinRM", 5986: "WinRM-TLS", 3389: "RDP", 445: "SMB", 80: "HTTP", 443: "HTTPS",
              8006: "Proxmox", 9443: "Portainer", 8123: "Home Assistant",
              21: "FTP", 25: "SMTP", 53: "DNS", 389: "LDAP", 636: "LDAPS", 902: "VMware", 1433: "MS-SQL", 3306: "MySQL",
              5432: "PostgreSQL", 5900: "VNC", 8080: "HTTP-Alt", 8443: "HTTPS-Alt", 9100: "Drucker"}
SCAN = {"running": False}  # Zustand im Speicher; Ergebnis zusaetzlich in scan.json


def scan_state():
    with LOCK:
        if "hosts" not in SCAN and not SCAN.get("running"):
            SCAN.update(load("scan.json", {}))
        SCAN.setdefault("tests", {})
        SCAN.setdefault("choice", {})
        return SCAN


def scan_save():
    with LOCK:
        save("scan.json", {k: v for k, v in SCAN.items() if k != "running"}, 0o600)


def nb_status(ip, timeout=1.0):
    """NetBIOS-Namensabfrage (UDP 137, wie "nbtstat -A"): (Rechnername, MAC) - antworten v. a. Windows und Samba."""
    q = secrets.token_bytes(2) + b"\x00\x00\x00\x01\x00\x00\x00\x00\x00\x00\x20" + b"CK" + b"A" * 30 + b"\x00\x00\x21\x00\x01"
    sk = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
    sk.settimeout(timeout)
    try:
        sk.sendto(q, (ip, 137))
        data = sk.recvfrom(2048)[0]
        off, name = 57, ""
        for _ in range(data[56]):
            ent = data[off:off + 18]
            off += 18
            if ent[15] == 0 and not ent[16] & 0x80 and not name:  # Rechnername (Suffix 00, keine Gruppe)
                name = ent[:15].decode("ascii", "ignore").strip()
        mac = data[off:off + 6]
        return name, ":".join(f"{x:02X}" for x in mac) if len(mac) == 6 and any(mac) else ""
    except (OSError, IndexError):
        return "", ""
    finally:
        sk.close()


DISCOVER_PORTS = (22, 80, 443, 445, 3389, 5985)


def discover(ips, st, dns_servers=None):
    """Geraete in einer Adressliste finden: offene Ports, Ping, DNS-Name (PTR), NetBIOS-Name, MAC (ARP/NetBIOS).
    st: dict fuer den Fortschritt (phase/done/total)."""
    import shutil
    found, pinged, ttls, flock = {}, set(), {}, threading.Lock()
    # Viele gleichzeitige Verbindungen ueber Router/Firewall hinweg gehen verloren (Flood-Schutz, NAT des Containers):
    # deshalb erst mit Ping (zwei Durchgaenge) und wenigen typischen Ports die erreichbaren Geraete finden,
    # dann nur bei diesen alle Ports mit wenigen gleichzeitigen Verbindungen pruefen.
    have_ping = bool(shutil.which("ping"))

    def ping(ip):
        try:
            r = subprocess.run(["ping", "-c", "1", "-W", "1", ip], capture_output=True, timeout=5, text=True)
            if r.returncode == 0:
                m = re.search(r"ttl=(\d+)", r.stdout, re.I)
                with flock:
                    pinged.add(ip)
                    if m:
                        ttls[ip] = int(m.group(1))
        except (OSError, subprocess.TimeoutExpired):
            pass

    def probe(job):
        ip, port, tmo = job
        if tcp_ok(ip, port, tmo):
            with flock:
                found.setdefault(ip, set()).add(port)

    def run(fn, jobs, workers, phase, total, per=1):
        st.update(phase=phase, done=0, total=total)
        with ThreadPoolExecutor(max_workers=workers) as ex:
            for i, _ in enumerate(ex.map(fn, jobs), 1):
                st["done"] = i // per
    probe_ports = [p for p in DISCOVER_PORTS if p in SCAN_PORTS]
    if have_ping:
        run(ping, ips, 48, "Geräte suchen (Ping)", len(ips))
        todo = [ip for ip in ips if ip not in pinged]
        run(ping, todo, 32, "Geräte suchen (Ping) – 2. Durchgang", len(todo))
    todo = [ip for ip in ips if ip not in pinged]
    run(probe, [(ip, p, 1.0) for ip in todo for p in probe_ports], 128, "Geräte suchen (Ports)", len(todo), len(probe_ports))
    alive = sorted(set(found) | pinged, key=ip_int)
    if len(ttls) >= 3 and len(set(ttls.values())) == 1:  # ueberall gleich (z. B. NAT von Docker Desktop) -> nicht aussagekraeftig
        ttls.clear()
    jobs = [(ip, p, 1.5) for ip in alive for p in SCAN_PORTS if p not in found.get(ip, ())]
    run(probe, jobs, 24, "Dienste prüfen", len(jobs))
    # Geraete ganz ohne offenen Port noch einmal langsam pruefen (verlorene Antworten)
    jobs = [(ip, p, 2.5) for ip in alive if not found.get(ip) for p in SCAN_PORTS]
    run(probe, jobs, 8, "Dienste prüfen – 2. Durchgang", len(jobs))
    st.update(phase="Namen auflösen", done=0, total=len(alive))

    def names(ip):
        ptr = dns_ptr(ip, dns_servers)
        dns, al = (ptr[0], ptr[1:]) if ptr else ("", [])
        nb = nb_status(ip)
        with flock:
            st["done"] += 1
        return dns, al, nb
    with ThreadPoolExecutor(max_workers=32) as ex:
        nm = dict(zip(alive, ex.map(names, alive)))
    arp = {}
    try:
        with open("/proc/net/arp") as f:
            for line in f.read().splitlines()[1:]:
                c = line.split()
                if len(c) >= 4 and c[2] != "0x0" and c[3] != "00:00:00:00:00:00":
                    arp[c[0]] = c[3].upper()
    except OSError:
        pass
    out = []
    for ip in alive:
        ports = sorted(found.get(ip, ()))
        dns, al, (nb, nbmac) = nm[ip]
        guess = ("windows" if {5985, 5986} & set(ports) or ({3389, 445} & set(ports) and 22 not in ports) or (nb and 22 not in ports)
                 else "linux" if 22 in ports else "")
        out.append({"ip": ip, "ports": ports, "ping": ip in pinged, "dns": dns, "nb": nb, "aliases": [a for a in al if a != dns],
                    "mac": arp.get(ip) or nbmac, "guess": guess, "ttl": ttls.get(ip), "os": os_guess(ports, nb, ttls.get(ip))})
    return out


def full_ports(ip):
    """Die 1000 haeufigsten TCP-Ports eines Geraets pruefen (nmap-Liste) -> ([Port], {Port: Dienstname}). Alle 65535
    dauern bei Geraeten mit Firewall (verworfene Pakete) zehn Minuten und mehr je Geraet; zu schnell gehen Antworten
    verloren. Ergebnis wird mit der eigenen Portliste aus dem ersten Durchgang zusammengefuehrt."""
    import shutil
    import xml.etree.ElementTree as ET
    if shutil.which("nmap"):
        r = subprocess.run(["nmap", "-sT", "-Pn", "-n", "--top-ports", "1000", "-T4", "--max-retries", "2", "--host-timeout", "8m",
                            "--open", "-oX", "-", ip], capture_output=True, text=True, timeout=600)
        ports, names = [], {}
        for pe in ET.fromstring(r.stdout).iter("port"):
            st = pe.find("state")
            if pe.get("protocol") == "tcp" and st is not None and st.get("state") == "open":
                pn = int(pe.get("portid"))
                ports.append(pn)
                sv = pe.find("service")
                if sv is not None and sv.get("name") and sv.get("name") != "unknown":
                    names[pn] = sv.get("name")
        return sorted(ports), names
    return [], {}  # ohne nmap bleibt es bei der eigenen Portliste


def _der(tag, body):
    n = len(body)
    ln = bytes([n]) if n < 128 else (bytes([0x81, n]) if n < 256 else bytes([0x82, n >> 8, n & 255]))
    return bytes([tag]) + ln + body


def ntlm_negotiate_token():
    """SPNEGO-verpacktes NTLMSSP_NEGOTIATE (nur Anfrage, keine Anmeldung)."""
    ntlm = b"NTLMSSP\0" + struct.pack("<II", 1, 0xE2088297) + b"\0" * 16 + b"\x0a\x00\x63\x45\x00\x00\x00\x0f"
    oid = bytes.fromhex("060a2b06010401823702020a")
    init = _der(0x30, _der(0xA0, _der(0x30, oid)) + _der(0xA2, _der(0x04, ntlm)))
    return _der(0x60, bytes.fromhex("06062b0601050502") + _der(0xA0, init))


WIN_BUILDS = [  # (Build, Client, Server)
    (7601, "Windows 7", "Windows Server 2008 R2"), (9200, "Windows 8", "Windows Server 2012"),
    (9600, "Windows 8.1", "Windows Server 2012 R2"), (14393, "Windows 10 1607", "Windows Server 2016"),
    (17763, "Windows 10 1809", "Windows Server 2019"), (19041, "Windows 10 2004", ""), (19042, "Windows 10 20H2", ""),
    (19043, "Windows 10 21H1", ""), (19044, "Windows 10 21H2", ""), (19045, "Windows 10 22H2", ""),
    (20348, "", "Windows Server 2022"), (22000, "Windows 11 21H2", ""), (22621, "Windows 11 22H2", ""),
    (22631, "Windows 11 23H2", ""), (25398, "", "Windows Server 23H2"), (26100, "Windows 11 24H2", "Windows Server 2025"),
    (26200, "Windows 11 25H2", "")]


def ntlm_version(blob, server=None):
    """Windows-Version aus einer NTLMSSP-Challenge lesen ('' wenn keine/unbrauchbar, z. B. Samba)."""
    i = blob.find(b"NTLMSSP\0\x02\0\0\0")
    if i < 0 or len(blob) < i + 56:
        return ""
    c = blob[i:]
    if not struct.unpack("<I", c[20:24])[0] & 0x02000000:
        return ""
    major, minor, build = c[48], c[49], struct.unpack("<H", c[50:52])[0]
    if major < 5 or not build:
        return ""
    names = next(((cl, sv) for b, cl, sv in WIN_BUILDS if b == build), None)
    if not names:
        return f"Windows {major}.{minor} (Build {build})"
    cl, sv = names
    name = (sv if server else cl) if (sv if server else cl) else (cl or sv)
    if server is None and cl and sv:
        name = f"{cl} / {sv.replace('Windows ', '')}"
    return f"{name} (Build {build})"


def smb_ntlm(ip, t=4):
    """SMB2 Negotiate + Session-Setup mit NTLM-Negotiate: Windows antwortet mit seiner Version (ohne Anmeldung)."""
    def hdr(cmd, mid):
        return struct.pack("<4sHHIHHIIQIIQ16s", b"\xfeSMB", 64, 0, 0, cmd, 31, 0, 0, mid, 0, 0, 0, b"\0" * 16)

    def send(sk, pkt):
        sk.sendall(struct.pack(">I", len(pkt)) + pkt)
        ln = struct.unpack(">I", sk.recv(4).rjust(4, b"\0"))[0] & 0xFFFFFF
        data = b""
        while len(data) < ln:
            ch = sk.recv(ln - len(data))
            if not ch:
                break
            data += ch
        return data
    with socket.create_connection((ip, 445), t) as sk:
        sk.settimeout(t)
        neg = struct.pack("<HHHHI16sQ", 36, 2, 1, 0, 0, os.urandom(16), 0) + struct.pack("<HH", 0x0202, 0x0210)
        r = send(sk, hdr(0, 0) + neg)
        if r[:4] != b"\xfeSMB":
            return ""
        tok = ntlm_negotiate_token()
        ss = struct.pack("<HBBIIHHQ", 25, 0, 1, 0, 0, 88, len(tok), 0) + tok
        return send(sk, hdr(1, 1) + ss)


def winrm_ntlm(ip, t=4):
    import base64 as b64
    req = urllib.request.Request(f"http://{ip}:5985/wsman", data=b"", method="POST",
                                 headers={"Authorization": "Negotiate " + b64.b64encode(ntlm_negotiate_token()).decode(),
                                          "Content-Type": "application/soap+xml;charset=UTF-8"})
    try:
        urllib.request.urlopen(req, timeout=t)
    except urllib.error.HTTPError as e:
        for v in e.headers.get_all("WWW-Authenticate") or []:
            if v.startswith("Negotiate ") and len(v) > 20:
                return b64.b64decode(v.split()[1])
    return b""


def vmware_about(ip, t=5):
    """VMware ESXi / vCenter: Version ueber die Web-Service-Schnittstelle (ServiceContent ist ohne Anmeldung lesbar)."""
    body = ('<?xml version="1.0" encoding="UTF-8"?><soapenv:Envelope xmlns:soapenv="http://schemas.xmlsoap.org/soap/envelope/" '
            'xmlns:vim25="urn:vim25"><soapenv:Body><vim25:RetrieveServiceContent><vim25:_this type="ServiceInstance">'
            'ServiceInstance</vim25:_this></vim25:RetrieveServiceContent></soapenv:Body></soapenv:Envelope>')
    req = urllib.request.Request(f"https://{ip}/sdk", data=body.encode(), method="POST",
                                 headers={"Content-Type": "text/xml; charset=utf-8", "SOAPAction": "urn:vim25/6.0"})
    try:
        x = urllib.request.urlopen(req, timeout=t, context=ssl._create_unverified_context()).read(300000).decode("utf-8", "replace")
    except Exception:  # noqa: BLE001
        return ""
    m = re.search(r"<fullName>([^<]+)</fullName>", x)
    return m.group(1).strip() if m else ""


UBUNTU_SSH = {"7.2": "16.04", "7.6": "18.04", "8.2": "20.04", "8.9": "22.04", "9.6": "24.04", "9.7": "24.10", "9.9": "25.04", "10.0": "25.10"}
DEBIAN_SSH = {"7.4": "9", "7.9": "10", "8.4": "11", "9.2": "12", "10.0": "13"}


def ssh_os(ip, t=3):
    """Betriebssystem aus dem SSH-Begruessungsbanner (z. B. 'SSH-2.0-OpenSSH_9.2p1 Debian-2+deb12u3')."""
    with socket.create_connection((ip, 22), t) as sk:
        sk.settimeout(t)
        b = sk.recv(256).decode("latin1").splitlines()[0].strip()
    m = re.match(r"SSH-[\d.]+-(\S+)\s*(.*)", b)
    if not m:
        return ""
    soft, com = m.group(1), m.group(2)
    v = re.match(r"OpenSSH_(\d+\.\d+)", soft)
    ov = v.group(1) if v else ""
    deb = re.search(r"deb(\d+)u", com)
    if soft.startswith("OpenSSH_for_Windows"):
        return "Windows (OpenSSH " + soft.split("_")[-1] + ")"
    if "Raspbian" in com:
        return "Raspberry Pi OS" + (f" (Debian {deb.group(1)})" if deb else "")
    if "Ubuntu" in com:
        return "Ubuntu" + (f" {UBUNTU_SSH[ov]}" if ov in UBUNTU_SSH else "")
    if "Debian" in com:
        n = deb.group(1) if deb else DEBIAN_SSH.get(ov, "")
        return "Debian" + (f" {n}" if n else "")
    if "FreeBSD" in com or "FreeBSD" in soft:
        return "FreeBSD"
    if soft.lower().startswith("dropbear"):
        return "Linux (Embedded, Dropbear)"
    if soft.startswith("Cisco"):
        return "Cisco"
    return ""


def os_detail(ip, ports):
    """Genauere Betriebssystem-Erkennung ueber die Dienste selbst (ohne Anmeldung); '' wenn nichts eindeutig."""
    ps = set(ports)
    tries = []
    if 902 in ps or (443 in ps and not {445, 3389} & ps):
        tries.append(lambda: vmware_about(ip))
    if 445 in ps:
        tries.append(lambda: ntlm_version(smb_ntlm(ip), server=True if {53, 389} <= ps else None))
    if 5985 in ps:
        tries.append(lambda: ntlm_version(winrm_ntlm(ip), server=True if {53, 389} <= ps else None))
    if 22 in ps:
        tries.append(lambda: ssh_os(ip))
    for fn in tries:
        try:
            r = fn()
        except Exception:  # noqa: BLE001 - Dienst antwortet nicht wie erwartet
            r = ""
        if r:
            return r
    return ""


def os_guess(ports, nb=None, ttl=None):
    """Betriebssystem aus offenen Ports und der TTL der Ping-Antwort schaetzen (Linux/Unix 64, Windows 128, Netzgeraete 255)."""
    ps = set(ports)
    if 902 in ps:
        return "VMware ESXi"
    if 8006 in ps:
        return "Proxmox VE"
    win = bool({5985, 5986, 3389} & ps) or (ttl and 64 < ttl <= 128)
    if win:
        return "Windows Server (DC)" if {53, 389} <= ps else "Windows"
    if 9100 in ps:
        return "Drucker"
    if ttl and ttl > 128:
        return "Netzwerkgerät"
    if 445 in ps and (8080 in ps or 21 in ps):
        return "Linux (NAS)"
    if 22 in ps or (ttl and ttl <= 64):
        return "Linux / Unix"
    if nb:
        return "Windows"
    return ""


def scan_cand(ip, f):
    """Einstellungen einer Zeile aus dem Formular."""
    g = f.get("g_" + ip) if f.get("g_" + ip) in GROUPS else "linux"
    prof = f.get("p_" + ip, "")
    if not any(x["id"] == prof and x["type"] == g for x in profiles_data()["profiles"]):
        prof = ""
    user = f.get("u_" + ip, "").strip()
    name = clean(f.get("n_" + ip), 80) or ip
    loc = f.get("l_" + ip) if f.get("l_" + ip) in loc_names() else guess_location({"address": ip, "name": name})
    return {"ip": ip, "name": name, "group": g, "profile": prof, "user": user if USER_RE.match(user or "-") and user else "",
            "location": loc, "port": 5985 if g == "windows" else 22}


def scan_test_job(cands):
    """Echter Ansible-Ping mit genau den gewaehlten Einstellungen - ohne die Maschinen anzulegen."""
    hs = [{"name": "scan-" + c["ip"].replace(".", "-"), "address": c["ip"], "group": c["group"], "profile": c["profile"],
           "user": c["user"], "port": c["port"], "enabled": True} for c in cands]
    inv = write_inventory(hs)
    try:
        for group in GROUPS:
            mem = [h for h in hs if h["group"] == group]
            if not mem:
                continue
            module = "win_ping" if group == "windows" else "ping"
            err, results, r = "", {}, None
            try:
                r = subprocess.run(["ansible", ",".join(h["name"] for h in mem), "-i", inv, "-m", module, "--forks", "20",
                                    "-T", "15"], capture_output=True, text=True, env=env_json(), timeout=300)
                results = json.loads(r.stdout[r.stdout.index("{"):])["plays"][0]["tasks"][0]["hosts"]
            except (ValueError, KeyError, IndexError, OSError, subprocess.TimeoutExpired) as ex:
                err = explain((r.stderr or r.stdout) if r else str(ex))[:300]
            for h in mem:
                res = results.get(h["name"])
                if res is None:
                    t = {"state": "fehler", "msg": err or "keine Antwort von Ansible"}
                elif res.get("unreachable") or res.get("failed"):
                    t = {"state": "fehler", "msg": explain(res.get("msg") or res.get("stderr") or res.get("module_stderr") or "")}
                else:
                    t = {"state": "ok", "msg": "Anmeldung klappt"}
                SCAN["tests"][h["address"]] = {**t, "time": now()[11:16]}
    finally:
        os.unlink(inv)
        for c in cands:  # falls etwas schiefging: nicht ewig "laeuft"
            if SCAN["tests"].get(c["ip"], {}).get("state") == "laeuft":
                SCAN["tests"][c["ip"]] = {"state": "fehler", "msg": "Test abgebrochen", "time": now()[11:16]}
        scan_save()


def after_add_job(rid_facts, rid_upd, names):
    adhoc_job(rid_facts, "facts", names)
    updates_job(rid_upd, names)


@app.route("/scan", methods=["GET", "POST"])
@admin_required
def scan():
    st = scan_state()
    if request.method == "POST":
        f = request.form
        act = f.get("act")
        if act == "scan":
            nets = {n["id"]: n for n in ipplan()["nets"]}
            want = [nets[i] for i in f.getlist("nets") if i in nets]
            big = [n for n in want if ipaddress.ip_network(n["cidr"], strict=False).num_addresses > 4096]
            want = [n for n in want if n not in big]
            with LOCK:
                st["nets_sel"] = [n["id"] for n in want + big]
                busy = NETSCAN.get("running")
                if want and not busy:
                    NETSCAN.update(running=True, net=want[0]["id"], phase="Start", done=0, total=0, multi="")
            scan_save()
            if busy:
                flash("Es läuft schon ein Scan – bitte warten, bis er fertig ist.", "err")
            elif not want:
                if not big:
                    flash("Bitte mindestens ein Netz anhaken.", "err")
            else:
                start(netplan_scan_many, [n["id"] for n in want])
            if big:
                flash("Zu groß für einen Scan (höchstens 4096 Adressen) und daher ausgelassen: "
                      + ", ".join(n.get("name") or n["cidr"] for n in big) + " – im Netzplan in kleinere Netze aufteilen.", "err")
            return redirect(url_for("scan"))
        sel = [ip for ip in f.getlist("sel") if valid_ip(ip)]
        with LOCK:  # Eingaben jeder Zeile merken (Hostname, Gruppe, Profil, Benutzer, Standort) – bei jedem Absenden
            for k in list(f.keys()):
                if k.startswith("g_") and valid_ip(k[2:]):
                    st["choice"][k[2:]] = scan_cand(k[2:], f)
        if act == "keep":  # sofort gespeichert, wenn ein Feld geaendert wird
            scan_save()
            return ("", 204)
        if (act or "").startswith("hide:"):  # Knopf in einer Zeile
            sel, act = [act.split(":", 1)[1]] if valid_ip(act.split(":", 1)[1]) else [], "hide"
        if act == "unhide":  # oben: Ausgewaehlte einblenden
            with LOCK:
                hid = load("scanhide.json", {})
                n = sum(1 for ip in sel if hid.pop(ip, None) is not None)
                save("scanhide.json", hid)
            if n:
                flash(f"{n} Gerät(e) wieder eingeblendet.", "ok")
            else:
                flash("Bitte ausgeblendete Geräte anhaken (dazu „ausgeblendete anzeigen“ einschalten).", "err")
            return redirect(url_for("scan"))
        if act == "hide" or (act or "").startswith("unhide:"):
            with LOCK:
                hid = load("scanhide.json", {})
                if act == "hide":
                    found = {x["ip"]: x for x in plan_devices(ipplan())}
                    for ip in sel:
                        x = found.get(ip, {})
                        hid[ip] = {"time": now(), "sig": scan_sig(x)}
                    st["sel"] = [ip for ip in st.get("sel") or [] if ip not in sel]
                    msg = f"{len(sel)} Gerät(e) ausgeblendet – über „ausgeblendete anzeigen“ jederzeit wieder sichtbar."
                else:
                    hid.pop(act.split(":", 1)[1], None)
                    msg = ""
                save("scanhide.json", hid)
            scan_save()
            if act == "hide" and not sel:
                flash("Bitte mindestens ein Gerät auswählen (Häkchen links).", "err")
            elif msg:
                flash(msg, "ok")
            return redirect(url_for("scan"))
        cands = [scan_cand(ip, f) for ip in sel]
        with LOCK:  # Auswahl merken (bleibt nach dem Neuladen erhalten)
            st["sel"] = sel
        if not cands:
            flash("Bitte mindestens ein Gerät auswählen (Häkchen links).", "err")
            scan_save()
            return redirect(url_for("scan"))
        if act == "test":
            for c in cands:
                st["tests"][c["ip"]] = {"state": "laeuft", "msg": "", "time": now()[11:16]}
            start(scan_test_job, cands)
            scan_save()
            return redirect(url_for("scan"))
        if act == "add":
            added = []
            with LOCK:
                all_h = load("hosts.json", [])
                taken = {x["name"] for x in all_h}
                for c in cands:
                    if any(c["ip"] in addr_list(x) for x in all_h):
                        continue
                    base = slugify(c["name"]) or "host-" + c["ip"].replace(".", "-")
                    tech, i = base, 2
                    while tech in taken:
                        tech, i = f"{base[:58]}-{i}", i + 1
                    all_h.append({"name": tech, "display": c["name"] if c["name"] != tech else "", "address": c["ip"],
                                  "group": c["group"], "user": c["user"], "port": c["port"], "enabled": True, "no_mass": False,
                                  "notes": f"per Netzwerkscan gefunden ({now()[:10]})", "profile": c["profile"],
                                  "location": c["location"]})
                    taken.add(tech)
                    added.append(tech)
                save("hosts.json", all_h)
                st["sel"] = []
            scan_save()
            if not added:
                flash("Nichts hinzugefügt – die ausgewählten Adressen sind schon in der Maschinenliste.", "err")
                return redirect(url_for("scan"))
            msg = f"{len(added)} Maschine(n) hinzugefügt: {', '.join(added)}."
            if f.get("after"):
                r1 = new_run("facts", ",".join(added), "Info Device (neu): " + ", ".join(added), added)
                r2 = new_run("updates", ",".join(added), "Updates prüfen (neu): " + ", ".join(added), added)
                start(after_add_job, r1, r2, added)
                msg += " Info Device und Updates prüfen laufen – danach kannst du hier die Updates starten."
            flash(msg, "ok")
            return redirect("/")
    hmap = {}
    for h in hosts():
        for a in addr_list(h):
            hmap.setdefault(a, {"name": h["name"], "disp": display_name(h)})
    rows, hid, pd = [], load("scanhide.json", {}), ipplan()
    ekind, ename, emac = {}, {}, {}
    for e in pd["entries"]:
        if e.get("kind") not in ("alt", "geplant", "reserviert") and valid_ip(e.get("ip", "")):
            if e.get("kind") != "unklar":
                ekind.setdefault(e["ip"], e["kind"])
            if e.get("name"):
                ename.setdefault(e["ip"], e["name"])
            if e.get("mac") and not e.get("mac_fake"):
                emac.setdefault(e["ip"], e["mac"])
    seen = {v.get("ip"): v.get("name") for v in dhcp_seen().values() if v.get("name") and v.get("ip")}
    smac = {v.get("ip"): k for k, v in dhcp_seen().items() if v.get("ip") and norm_mac(k)}

    def macof(x):
        """MAC und woher sie kommt - der Scan sieht sie nur im eigenen Netz, sonst Netzplan bzw. mitgehoerte DHCP-Anfrage."""
        for v, src in ((x.get("mac"), "beim Scan gesehen (ARP/NetBIOS)"), (emac.get(x["ip"]), "aus dem Netzplan (z. B. DHCP-Leases der Firewall)"),
                       (smac.get(x["ip"]), "aus einer mitgehörten DHCP-Anfrage des Geräts")):
            if v:
                return (norm_mac(v) or v).upper(), src
        return "", ""

    def hostname(x):
        """Namensvorschlag und woher er kommt - zuerst der Name im Netzplan, damit beide Seiten gleich heissen."""
        for v, src in ((ename.get(x["ip"], ""), "dem Netzplan"), ((x.get("dns") or "").split(".")[0], "DNS (Reverse-Lookup)"),
                       (seen.get(x["ip"], ""), "DHCP-Anfrage des Geräts (mitgehört)")):
            if v:
                return v, src
        return "", ""
    def ipart(ip):
        """Statisch/dynamisch: aus dem Netzplan, sonst nach dem DHCP-Pool des Netzes."""
        if ip in ekind:
            return ekind[ip], "laut Netzplan"
        n = net_of(ip, pd["nets"])
        if n and (n.get("dhcp_from") or n.get("dhcp_to") or n.get("pools")):
            return scan_kind(n, ip), "nach dem DHCP-Pool des Netzes " + (n.get("name") or n["cidr"])
        return "fest", "kein DHCP-Pool bekannt (Netz nicht im Netzplan oder ohne Pool) – daher statisch"
    for x in plan_devices(pd):
        h = hid.get(x["ip"])
        new = sorted(set(x.get("ports") or []) - set((h or {}).get("sig") or [])) if h else []
        hn, mc = hostname(x), macof(x)
        rows.append(dict(x, mac=mc[0], mac_src=mc[1], dtype=dev_type(mc[0], x.get("ports"), hn[0]), known=hmap.get(x["ip"]), suggest=hn[0], suggest_src=hn[1],
                         loc=guess_location({"address": x["ip"], "name": x.get("dns", "")}),
                         hidden=bool(h) and not new, hid_new=new, hid_time=(h or {}).get("time", ""), ipk=ipart(x["ip"])))
    scans = pd.get("scans") or {}
    nlist = [{"id": n["id"], "name": n.get("name") or n["cidr"], "cidr": n["cidr"], "loc": n.get("loc") or "",
              "time": (scans.get(n["id"]) or {}).get("time", ""), "on": len((scans.get(n["id"]) or {}).get("ips") or []),
              "big": ipaddress.ip_network(n["cidr"], strict=False).num_addresses > 4096} for n in pd["nets"]]
    nlist.sort(key=lambda n: (n["loc"].lower(), n["name"].lower()))
    return render_template("scan.html", st=st, rows=rows, nlist=nlist, ns=NETSCAN, ports=SCAN_PORTS,
                           profiles=profiles_data(), locs=loc_names(), kshort=IP_KINDS_SHORT, n_hidden=sum(1 for r in rows if r["hidden"] and not r["known"]))


VM_OUI = {"00:0C:29": "VMware-VM", "00:50:56": "VMware-VM", "00:05:69": "VMware-VM", "00:1C:14": "VMware-VM",
          "52:54:00": "KVM/QEMU-VM", "BC:24:11": "Proxmox-VM/LXC", "00:15:5D": "Hyper-V-VM", "08:00:27": "VirtualBox-VM",
          "0A:00:27": "VirtualBox-VM", "00:16:3E": "Xen-VM/LXC", "00:1C:42": "Parallels-VM", "02:42": "Docker-Container"}


def dev_type(mac, ports, name=""):
    """Art des Geraets nur aus dem, was im Netz sichtbar ist: Hersteller-Kennung der MAC, offene Ports, Hostname.
    Gibt (Text, Erklaerung) zurueck oder None."""
    m, ps = (mac or "").upper(), set(ports or [])
    if re.fullmatch(r"[0-9a-f]{12}", name or ""):
        return "Docker-Container", "Hostname ist eine Container-ID (12 Hex-Zeichen) – so benennt Docker seine Container"
    for k, v in VM_OUI.items():
        if m.startswith(k):
            return v, f"MAC beginnt mit {k} – diese Kennung vergibt {v.split('-')[0]} für virtuelle Netzwerkkarten"
    if 902 in ps:
        return "ESXi-Host", "Port 902 (VMware) offen – so meldet sich ein ESXi-Server"
    if 8006 in ps:
        return "Proxmox-Host", "Port 8006 offen – Weboberfläche von Proxmox VE"
    if len(m) >= 2 and m[1] in "26AE":
        return "zufällige MAC", ("selbst vergebene MAC (nicht vom Hersteller) – meist ein Container/eine VM ohne feste Kennung "
                                 "oder ein Handy/Tablet mit „privater WLAN-Adresse“")
    return None


def scan_sig(x):
    """Was beim Ausblenden offen war – kommt spaeter ein neuer Port dazu, erscheint das Geraet wieder."""
    return sorted(x.get("ports") or [])


@app.get("/scan/status")
@admin_required
def scan_status():
    st = scan_state()
    ph = NETSCAN.get("phase", "")
    return {"running": bool(NETSCAN.get("running")), "phase": (NETSCAN.get("multi") + " · " if NETSCAN.get("multi") else "") + ph,
            "done": NETSCAN.get("done", 0), "total": NETSCAN.get("total", 0), "tests": st.get("tests", {})}


def plan_devices(pd):
    """Geraete fuer "Maschinen hinzufuegen": alles, was der Netzplan kennt - online beim letzten Netzplan-Scan
    (mit Diensten) oder als Eintrag (z. B. DHCP-Reservierung der Firewall)."""
    out = {}
    for nid, sc in (pd.get("scans") or {}).items():
        pings = set(sc.get("ping") or [])
        for ip in sc.get("ips") or []:
            ps = [p for p in (sc.get("ports") or {}).get(ip, []) if p in SCAN_PORTS]
            out[ip] = {"ip": ip, "ports": ps, "ping": ip in pings, "os": (sc.get("os") or {}).get(ip, ""), "online": True}
    for e in pd.get("entries") or []:
        if e.get("kind") in ("alt", "geplant", "reserviert") or not valid_ip(e.get("ip", "")):
            continue
        x = out.setdefault(e["ip"], {"ip": e["ip"], "ports": [], "ping": False, "os": "", "online": False})
        x.setdefault("dns", e.get("dns") or "")
    for x in out.values():
        x.setdefault("dns", "")
        ps = set(x["ports"])
        x["guess"] = ("windows" if {5985, 5986} & ps or ({3389, 445} & ps and 22 not in ps) or "Windows" in x["os"]
                      else "linux" if 22 in ps else "")
    return sorted(out.values(), key=lambda x: ip_int(x["ip"]))


def netplan_scan_many(nids):
    """Mehrere Netze des Netzplans nacheinander scannen (Seite "Maschinen hinzufuegen")."""
    try:
        for k, nid in enumerate(nids, 1):
            n = next((x for x in ipplan()["nets"] if x["id"] == nid), None)
            if not n:
                continue
            NETSCAN.update(running=True, net=nid, phase="Start", done=0, total=0,
                           multi=f"Netz {k}/{len(nids)}: {n.get('name') or n['cidr']}" if len(nids) > 1 else (n.get("name") or n["cidr"]))
            netplan_scan_job(nid)
    finally:
        NETSCAN.update(running=False, multi="")


# ---------------------------------------------------------------- IP-Netzplan
# ipplan.json: {"nets": [{"id","name","cidr","domain","gateway","dhcp_from","dhcp_to","vlan","note"}],
#   "entries": [{"id","ip","name","mac","mac_fake","dns","domain","func","kind","new_ip","host","note","changed"}]}
# Maschinen erscheinen automatisch mit ihren Adressen (MAC aus "Info Device"). Bearbeitet man so eine Zeile, entsteht ein
# eigener Eintrag, der mit der Maschine verknuepft bleibt: aendert sich dort die IP, wird die Adresse der Maschine
# nachgezogen - und aendert man die Adresse auf der Maschinenseite, wandert der Eintrag mit.
IP_KINDS = {"fest": "statisch", "dhcp": "DHCP-Reservierung (statisch)", "dynamisch": "DHCP dynamisch", "unklar": "gefunden (statisch/dynamisch?)",
            "virtuell": "virtuelle IP", "reserviert": "Platzhalter", "geplant": "geplante Änderung", "alt": "außer Betrieb"}
NETSCAN = {"running": False}  # Scan eines Netzes aus dem Netzplan
IP_KINDS_SHORT = {"fest": "Statisch", "dhcp": "DHCP-Statisch", "dynamisch": "DHCP-Dynamisch", "unklar": "Statisch/Dynamisch?",
                  "virtuell": "Virtuell", "reserviert": "Platzhalter", "geplant": "Geplant", "alt": "Außer Betrieb"}
SYNC_KINDS = ("fest", "dhcp")  # nur diese Typen stehen auch im Adressfeld der Maschine


def ipplan():
    d = load("ipplan.json", {})
    return {"nets": d.get("nets", []), "entries": d.get("entries", []), "scans": d.get("scans", {}),
            "dhcp_nets": d.get("dhcp_nets", []), "net_order": d.get("net_order", [])}


def valid_ip(a):
    try:
        return ipaddress.ip_address(str(a or "").strip()).version == 4
    except ValueError:
        return False


def ip_int(a):
    try:
        return int(ipaddress.ip_address(a))
    except ValueError:
        return 0


def norm_mac(m):
    h = re.sub(r"[^0-9A-Fa-f]", "", m or "")
    return ":".join(h[i:i + 2] for i in range(0, 12, 2)).upper() if len(h) == 12 else ""


def clean(v, n):
    return re.sub(r"\s+", " ", str(v or "")).strip()[:n]


def net_info(n):
    net = ipaddress.ip_network(n["cidr"], strict=False)
    small = net.prefixlen >= 31
    first = net.network_address + (0 if small else 1)
    last = net.broadcast_address - (0 if small else 1)
    return {"cidr": str(net), "address": str(net.network_address), "mask": str(net.netmask), "prefix": net.prefixlen,
            "wildcard": str(net.hostmask), "broadcast": str(net.broadcast_address), "first": str(first),
            "last": str(last), "count": int(last) - int(first) + 1, "total": net.num_addresses, "obj": net}


def net_missing(n):
    """Angaben, die (noch) niemand automatisch geliefert hat."""
    out = []
    if not n.get("gateway"):
        out.append("Gateway")
    if not n.get("dns"):
        out.append("DNS-Server")
    if not n.get("domain"):
        out.append("Domain")
    if not n.get("dhcp_from") and not n.get("pools"):
        out.append("DHCP-Pool")
    return out


def net_fill(n, src, **vals):
    """Leere bzw. vom selben Lieferanten stammende Netz-Angaben setzen; manuell Eingetragenes bleibt."""
    srcs = n.setdefault("src", {})
    ch = False
    for k, v in vals.items():
        if v and (not n.get(k) or srcs.get(k) not in (None, "manuell") and srcs.get(k) == src):
            if n.get(k) != v:
                n[k], ch = v, True
            srcs[k] = src
    return ch


def dns_order(n):
    """DNS-Quellen eines Netzes nach Vorrang: die gewaehlte Haupt-Quelle, dann Active Directory, dann Firewall/Router."""
    v = n.get("dnsv") or {}
    return sorted(v, key=lambda k: (k != n.get("dns_main"), v[k].get("type") != "ad", v[k].get("name", "").lower()))


def dns_merge(n):
    """DNS-Server und Domain des Netzes aus den Werten der DNS-Quellen: Server der Haupt-Quelle zuerst (die fragt der
    Netzscan zuerst nach Namen), Domain von der Haupt-Quelle. Manuell Eingetragenes bleibt."""
    order, v, srcs = dns_order(n), n.get("dnsv") or {}, n.setdefault("src", {})
    if not order:
        return
    if srcs.get("dns") != "manuell":
        ips = [ip for k in order for ip in re.split(r"[,;\s]+", v[k].get("dns") or "") if valid_ip(ip)]
        if ips:
            n["dns"], srcs["dns"] = ", ".join(dict.fromkeys(ips)), v[order[0]].get("name", "")
    if srcs.get("domain") != "manuell":
        k = next((k for k in order if v[k].get("domain")), None)
        if k:
            n["domain"], srcs["domain"] = v[k]["domain"], v[k].get("name", "")


def dns_lookup_servers(n):
    """DNS-Server fuer die Namen je IP, nach Vorrang: Active Directory = seine DCs; Firewall/Router = die Firewall selbst
    (Gateway des Netzes) und die DNS-Server, die sie verteilt. Dann die uebrigen DNS-Server des Netzes."""
    out, v = [], n.get("dnsv") or {}
    for k in dns_order(n):
        if v[k].get("type") == "fw" and valid_ip(n.get("gateway")):
            out.append(n["gateway"])
        out += [x for x in re.split(r"[,;\s]+", v[k].get("dns") or "") if valid_ip(x)]
    out += [x for x in re.split(r"[,;\s]+", n.get("dns") or "") if valid_ip(x)]
    return list(dict.fromkeys(out))


def dns_put(n, src, dns="", domain=""):
    """Werte einer DNS-Quelle fuer ein Netz merken und neu zusammenfuehren (dns_merge)."""
    n.setdefault("dnsv", {})[src["id"]] = {"name": src["name"], "type": src.get("type", "fw"), "dns": dns, "domain": domain}
    dns_merge(n)


def dns_drop(n, sid):
    if sid in (n.get("dnsv") or {}):
        del n["dnsv"][sid]
        if n.get("dns_main") == sid:
            n["dns_main"] = ""
        dns_merge(n)


def ad_rootdse(ip):
    """Anonym das RootDSE eines Domaenencontrollers lesen -> (Domain, DC-Name)."""
    ldap3 = _ldap()
    srv = ldap3.Server(ip, port=389, get_info=ldap3.DSA, connect_timeout=5)
    c = ldap3.Connection(srv, receive_timeout=8, raise_exceptions=False, authentication=ldap3.ANONYMOUS)
    try:
        c.open()
    except Exception:  # noqa: BLE001
        c.closed = True
    if c.closed:
        raise ValueError(f"{ip} antwortet nicht auf LDAP (Port 389) – ist das ein Domänencontroller und von Ansible-UI erreichbar?")
    c.bind()
    other = (srv.info.other if srv.info else {}) or {}
    dnc = (other.get("defaultNamingContext") or [""])[0]
    host_ = (other.get("dnsHostName") or [""])[0]
    c.unbind()
    dom = ".".join(p.split("=", 1)[1] for p in dnc.split(",") if p.strip().lower().startswith("dc="))
    if not dom:
        raise ValueError(f"{ip}: antwortet auf LDAP, liefert aber keine AD-Domäne.")
    return dom, host_


# ---------------------------------------------------------------- DNS: eigener kleiner Resolver (PTR direkt beim DNS-Server, AXFR)
def _dns_name(m, o):
    out, jump = [], None
    for _ in range(128):
        ln = m[o]
        if ln == 0:
            o += 1
            break
        if ln >= 192:
            if jump is None:
                jump = o + 2
            o = ((ln & 63) << 8) | m[o + 1]
            continue
        out.append(m[o + 1:o + 1 + ln].decode(errors="replace"))
        o += 1 + ln
    return ".".join(out), (jump if jump is not None else o)


def _dns_parse(m):
    qd, an, ns, ar = struct.unpack(">HHHH", m[4:12])
    o, rr = 12, []
    for _ in range(qd):
        o = _dns_name(m, o)[1] + 4
    for _ in range(an):
        nm, o = _dns_name(m, o)
        t, _c, _ttl, ln = struct.unpack(">HHIH", m[o:o + 10])
        o += 10
        v = socket.inet_ntoa(m[o:o + 4]) if t == 1 and ln == 4 else _dns_name(m, o)[0] if t in (5, 12) else ""
        if t == 6:  # SOA -> Seriennummer
            o2 = _dns_name(m, _dns_name(m, o)[1])[1]
            v = str(struct.unpack(">I", m[o2:o2 + 4])[0])
        rr.append((nm.lower(), t, v.lower() if t != 1 else v))
        o += ln
    return m[3] & 15, rr


def dns_query(server, name, qtype, tcp=False, timeout=3):
    """Eine Anfrage an genau diesen DNS-Server -> (rcode, [(name, typ, wert)]); bei AXFR alle Nachrichten."""
    import random  # noqa: PLC0415
    msg = struct.pack(">HHHHHH", random.randint(0, 65535), 0x0100, 1, 0, 0, 0) + \
        b"".join(bytes([len(x)]) + x.encode() for x in name.strip(".").split(".")) + b"\0" + struct.pack(">HH", qtype, 1)
    if not tcp:
        with socket.socket(socket.AF_INET, socket.SOCK_DGRAM) as so:
            so.settimeout(timeout)
            so.sendto(msg, (server, 53))
            return _dns_parse(so.recv(4096))
    rr, soa = [], 0
    with socket.create_connection((server, 53), timeout) as so:
        so.settimeout(15)
        so.sendall(struct.pack(">H", len(msg)) + msg)

        def get(n):
            b = b""
            while len(b) < n:
                c = so.recv(n - len(b))
                if not c:
                    raise OSError("Verbindung beendet")
                b += c
            return b
        while soa < 2 and len(rr) < 200000:
            rc, r = _dns_parse(get(struct.unpack(">H", get(2))[0]))
            if rc or not r:
                return rc or 5, rr
            if qtype != 252:
                return rc, r
            rr += r
            soa += sum(1 for x in r if x[1] == 6)
    return 0, rr


def dns_ptr(ip, servers):
    """Alle PTR-Namen einer IP, direkt bei den angegebenen DNS-Servern (sonst ueber das System)."""
    rev = ".".join(reversed(ip.split("."))) + ".in-addr.arpa"
    asked = False
    for srv in servers or []:  # der Reihe nach (Haupt-DNS zuerst); kennt einer den Namen nicht, fragt der naechste
        try:
            rc, rr = dns_query(srv, rev, 12)
            if rc in (0, 3):
                asked = True
                out = [v.rstrip(".") for _n, t, v in rr if t == 12 and v]
                if out:
                    return out
        except OSError:
            continue
    if asked:
        return []
    try:
        nm, al, _ = socket.gethostbyaddr(ip)
        return [nm] + [a for a in al if a != nm]
    except OSError:
        return []


def dns_names_axfr(servers, zones):
    """Zonenuebertragung (wenn der DNS-Server sie erlaubt) -> {ip: [fqdn, ...]} aus A- und CNAME-Eintraegen."""
    out = {}
    for z in zones:
        for srv in servers:
            try:
                rc, rr = dns_query(srv, z, 252, tcp=True)
            except OSError:
                continue
            if rc:
                continue
            a = {}
            for nm, t, v in rr:
                if t == 1:
                    a.setdefault(nm, set()).add(v)
            for nm, t, v in rr:
                if t == 5:
                    for ip in a.get(v.rstrip("."), ()):
                        out.setdefault(ip, []).append(nm)
            for nm, ips in a.items():
                for ip in ips:
                    out.setdefault(ip, []).append(nm)
            break
    return out


def _ms_dns_name(b):
    """DNS_COUNT_NAME aus einem dnsRecord (AD) -> 'host.zone'"""
    try:
        cnt, o, out = b[1], 2, []
        for _ in range(cnt):
            ln = b[o]
            out.append(b[o + 1:o + 1 + ln].decode(errors="replace"))
            o += 1 + ln
        return ".".join(out).lower()
    except IndexError:
        return ""


def ad_dns_bind(dcs, user, password):
    """Anmeldung am AD fuer die DNS-Zonen -> (conn, fehler). Nur "benutzer" wird zu benutzer@domain."""
    if "@" not in user and "\\" not in user:
        try:
            user = f"{user}@{ad_rootdse(dcs[0])[0].lower()}"
        except Exception:  # noqa: BLE001
            pass
    c, err = None, ""
    for sec in ("starttls", "none"):
        c, err = ad_connection({"servers": ", ".join(dcs), "port": 389, "security": sec, "verify": False}, user, password)
        if c or ("Anmeldung abgelehnt" in err and "strongerAuth" not in err):
            break
    return c, err


def ad_dns_names(dcs, user, password, zones=None, notes=None, hidden_out=None, state=None):
    """DNS-Zonen aus dem AD lesen (A, CNAME, PTR) -> ({ip: [fqdn, ...]}, Fehler). Braucht ein (Lese-)Konto.
    state (dict) bekommt zusaetzlich Zonen-DNs, Knoten mit Roh-Eintraegen, A- und PTR-Zuordnungen (zum Schreiben)."""
    ldap3 = _ldap()
    from ldap3.utils.dn import parse_dn  # noqa: PLC0415
    c, err = ad_dns_bind(dcs, user, password)
    if not c:
        return {}, err
    try:
        info = ldap3.Server(dcs[0], port=389, get_info=ldap3.DSA, connect_timeout=5)
        c2 = ldap3.Connection(info, auto_bind=True, receive_timeout=8)
        dnc = (info.info.other.get("defaultNamingContext") or [""])[0]
        root = (info.info.other.get("rootDomainNamingContext") or [dnc])[0]
        c2.unbind()
    except Exception:  # noqa: BLE001
        dnc = root = ""
    if not dnc:
        return {}, "Domäne nicht ermittelbar (RootDSE)."
    bases = [f"DC=DomainDnsZones,{dnc}", f"DC=ForestDnsZones,{root}", f"CN=MicrosoftDNS,CN=System,{dnc}"]
    a, cname, ptr = {}, [], {}
    zone_dn, readable = {}, set()  # Zone -> DN; Knoten, deren Eintraege lesbar waren
    zdn_all, nodes = {}, {}
    for base in bases:
        try:
            gen = c.extend.standard.paged_search(base, "(objectClass=dnsNode)", attributes=["dnsRecord", "dNSTombstoned"],
                                                 paged_size=500, generator=True)
            for it in gen:
                if it.get("type") != "searchResEntry":
                    continue
                at = it.get("raw_attributes") or {}
                try:
                    parts = [v for k, v, _ in parse_dn(it["dn"])]
                except Exception:  # noqa: BLE001
                    continue
                if len(parts) < 2:
                    continue
                node, zone = parts[0], parts[1].lower()
                if zone.startswith("..") or zone == "rootdnsservers":
                    continue
                tomb = (at.get("dNSTombstoned") or [b""])[0].upper() == b"TRUE"
                zdn_all.setdefault(zone, it["dn"].split(",", 1)[1])
                nodes[zone if node == "@" else f"{node}.{zone}".lower()] = {"dn": it["dn"], "recs": list(at.get("dnsRecord") or []),
                                                                            "tomb": tomb}
                if tomb:
                    continue
                if not zone.endswith(".arpa") and not zone.startswith("_msdcs."):
                    zone_dn.setdefault(zone, it["dn"].split(",", 1)[1])
                    if zones is not None and zone not in zones:
                        zones.append(zone)  # auch Zonen ohne Host-Eintraege
                if node.startswith("_"):
                    continue
                fq = zone if node == "@" else f"{node}.{zone}".lower()
                if at.get("dnsRecord"):
                    readable.add(fq)
                for rec in at.get("dnsRecord") or []:
                    if len(rec) < 24:
                        continue
                    t = struct.unpack("<H", rec[2:4])[0]
                    data = rec[24:]
                    if t == 1 and len(data) >= 4 and not zone.endswith(".arpa"):
                        a.setdefault(fq, set()).add(socket.inet_ntoa(data[:4]))
                    elif t == 5:
                        cname.append((fq, _ms_dns_name(data)))
                    elif t == 12 and zone.endswith("in-addr.arpa"):
                        octs = list(reversed(fq.replace(".in-addr.arpa", "").split(".")))
                        if len(octs) == 4 and valid_ip(".".join(octs)):
                            ptr.setdefault(".".join(octs), []).append(_ms_dns_name(data))
        except Exception as ex:  # noqa: BLE001 - Partition fehlt o. ae.
            if "noSuchObject" not in str(ex):
                err = str(ex)
    # Knoten ohne Leserecht: Namen sind sichtbar, die Eintraege nicht -> melden, damit die Rechte ergaenzt werden
    for zone, zdn in zdn_all.items():
        if zone.startswith("_msdcs."):
            continue
        hidden = []
        try:
            for it in c.extend.standard.paged_search(zdn, "(objectClass=*)", search_scope=ldap3.LEVEL, attributes=ldap3.NO_ATTRIBUTES,
                                                     paged_size=500, generator=True):
                if it.get("type") != "searchResEntry":
                    continue
                node = it["dn"].split(",", 1)[0].split("=", 1)[1].replace("\\,", ",")
                fq = zone if node == "@" else f"{node}.{zone}".lower()
                if node != "@" and not node.startswith("_") and fq not in readable and fq not in nodes:
                    hidden.append(fq)
        except Exception:  # noqa: BLE001
            continue
        if hidden and hidden_out is not None:
            hidden_out[zone] = len(hidden)
        if hidden and notes is not None:
            notes.append(f"Zone {zone}: {len(hidden)} Einträge darf das Konto nicht lesen – dem Konto auf der Zone "
                         "Leserechte geben (für diese Zone und alle untergeordneten Objekte).")
    c.unbind()
    if state is not None:
        state.update(zone_dn=zdn_all, nodes=nodes, a=a, ptr=ptr, dcs=list(dcs))
    out = {}
    for fq, ips in a.items():
        for ip in ips:
            out.setdefault(ip, []).append(fq)
    for fq, tgt in cname:
        for ip in a.get(tgt, ()):
            out.setdefault(ip, []).append(fq)
    for ip, names in ptr.items():
        out.setdefault(ip, []).extend(names)
    return out, ("" if out else err or "keine DNS-Einträge gefunden")


def _sid_str(b):
    cnt = b[1]
    return f"S-{b[0]}-{int.from_bytes(b[2:8], 'big')}" + "".join(f"-{x}" for x in struct.unpack("<" + "I" * cnt, b[8:8 + 4 * cnt]))


def _dacl_aces(sd):
    """(typ, flags, maske, sid) aus einem selbstbezogenen Security Descriptor."""
    out = []
    try:
        off = struct.unpack("<I", sd[16:20])[0]
        if not off:
            return out
        o = off + 8
        for _ in range(struct.unpack("<H", sd[off + 4:off + 6])[0]):
            t, fl, size = sd[o], sd[o + 1], struct.unpack("<H", sd[o + 2:o + 4])[0]
            mask, q = struct.unpack("<I", sd[o + 4:o + 8])[0], o + 8
            if t in (5, 6):
                of = struct.unpack("<I", sd[q:q + 4])[0]
                q += 4 + (16 if of & 1 else 0) + (16 if of & 2 else 0)
            out.append((t, fl, mask, _sid_str(sd[q:])))
            o += size
    except (IndexError, struct.error):
        pass
    return out


def ad_dns_rights(dcs, user, password, st):
    """Was das Konto je Zone darf (ohne etwas zu schreiben): lesen, anlegen, aendern, loeschen."""
    ldap3 = _ldap()
    from ldap3.protocol.microsoft import security_descriptor_control  # noqa: PLC0415
    c, err = ad_dns_bind(dcs, user, password)
    if not c:
        return {}
    sids = {"S-1-1-0", "S-1-5-11"}
    try:
        who = (c.extend.standard.who_am_i() or "").split("\\")[-1].split(":")[-1]
        base = ",".join(f"DC={x}" for x in ad_rootdse(dcs[0])[0].split("."))
        c.search(base, f"(sAMAccountName={who})", attributes=["distinguishedName"])
        udn = c.entries[0].entry_dn if c.entries else ""
        if udn:
            c.search(udn, "(objectClass=*)", search_scope=ldap3.BASE, attributes=["tokenGroups", "objectSid"])
            r = c.response[0]["raw_attributes"] if c.response else {}
            sids |= {_sid_str(x) for x in (r.get("tokenGroups") or []) + (r.get("objectSid") or [])}
    except Exception:  # noqa: BLE001
        pass
    out = {}
    for zone, zdn in st["zone_dn"].items():
        if zone.startswith("_msdcs."):
            continue
        rt = {"read": False, "create": False, "write": False, "delete": False}
        try:
            c.search(zdn, "(objectClass=*)", search_scope=ldap3.BASE, attributes=["allowedChildClassesEffective", "nTSecurityDescriptor"],
                     controls=security_descriptor_control(sdflags=0x04))
            r = c.response[0]["raw_attributes"] if c.response else {}
            rt["create"] = any(x.decode().lower() == "dnsnode" for x in r.get("allowedChildClassesEffective") or [])
            allow = deny = 0
            for t, fl, mask, sid in _dacl_aces((r.get("nTSecurityDescriptor") or [b""])[0]):
                if sid in sids and not fl & 0x08:  # nur fuer die Zone selbst geltende Eintraege
                    if t in (0, 5):
                        allow |= mask
                    elif t in (1, 6):
                        deny |= mask
            rt["delete"] = bool((allow & ~deny) & 0x02 or (allow & 0x10000000))
            probe = next((v["dn"] for k, v in st["nodes"].items() if (k == zone or k.endswith("." + zone)) and v["recs"]), "")
            if probe:
                c.search(probe, "(objectClass=*)", search_scope=ldap3.BASE, attributes=["allowedAttributesEffective"])
                r = c.response[0]["raw_attributes"] if c.response else {}
                rt["write"] = any(x.decode().lower() == "dnsrecord" for x in r.get("allowedAttributesEffective") or [])
        except Exception:  # noqa: BLE001
            pass
        out[zone] = rt
    c.unbind()
    return out


def ms_dns_record(rtype, data, serial, ttl=3600):
    """dnsRecord-Wert (MS-DNSP DNS_RPC_RECORD), statisch (Zeitstempel 0)."""
    return struct.pack("<HHBBHI", len(data), rtype, 5, 240, 0, serial) + struct.pack(">I", ttl) + struct.pack("<II", 0, 0) + data


def ms_count_name(fq):
    labels = [x for x in fq.strip(".").split(".") if x]
    raw = b"".join(bytes([len(x)]) + x.encode() for x in labels) + b"\0"
    return bytes([len(raw), len(labels)]) + raw


def rev_name(ip):
    return ".".join(reversed(ip.split("."))) + ".in-addr.arpa"


def dns_zone_of(fq, st, reverse=False):
    """Laengste passende AD-Zone eines Namens (oder "")."""
    best = ""
    for z in (st or {}).get("zone_dn", {}):
        if z.endswith(".arpa") != reverse:
            continue
        if (fq == z or fq.endswith("." + z)) and len(z) > len(best):
            best = z
    return best


def dns_names_of(e):
    return [x.lower() for x in [(e or {}).get("dns")] + list((e or {}).get("fqdns") or []) if x]


def dns_changes(old, new, st):
    """Was im DNS (AD) zu aendern waere, damit es zu einer Aenderung im Netzplan passt. Nur was die Aenderung betrifft."""
    if not st:
        return []
    ops, seen = [], set()

    def add(op, fq, ip, **kw):
        k = (op, fq, ip)
        if k not in seen:
            seen.add(k)
            ops.append({"op": op, "fq": fq, "ip": ip, **kw})
    oldn, newn = dns_names_of(old), dns_names_of(new)
    oip, nip = (old or {}).get("ip") or "", (new or {}).get("ip") or ""
    moved = bool(old and new and oip != nip)
    for fq in newn:
        if not dns_zone_of(fq, st):
            continue
        cur = st["a"].get(fq, set())
        if nip and nip not in cur and (fq not in oldn or moved):
            add("add_a", fq, nip)
        if moved and oip in cur:
            add("del_a", fq, oip)
    for fq in oldn:
        if fq not in newn and oip in st["a"].get(fq, set()):
            add("del_a", fq, oip)
    prim, oprim = (newn[0] if newn else ""), (oldn[0] if oldn else "")
    if nip and prim and dns_zone_of(prim, st) and dns_zone_of(rev_name(nip), st, True) and (prim != oprim or moved):
        cur = st["ptr"].get(nip, [])
        if prim not in cur:
            add("set_ptr", prim, nip, old=cur)
    if oip and (moved or not new):
        for x in st["ptr"].get(oip, []):
            if x in oldn:
                add("del_ptr", x, oip)
    return ops


DNS_OP_TEXT = {"add_a": ("neu", "Host (A)"), "del_a": ("löschen", "Host (A)"), "set_ptr": ("setzen", "Zeiger (PTR)"),
               "del_ptr": ("löschen", "Zeiger (PTR)")}


def ad_dns_apply(dcs, user, password, ops):
    """Aenderungen per LDAP in die DNS-Zonen schreiben -> [(ok, text)]. Liest vorher den aktuellen Stand neu."""
    ldap3 = _ldap()
    from ldap3.utils.dn import escape_rdn  # noqa: PLC0415
    st = {}
    _names, err = ad_dns_names(dcs, user, password, state=st)
    if not st:
        return [(False, f"DNS-Zonen nicht lesbar: {err}")]
    c, err = ad_dns_bind(dcs, user, password)
    if not c:
        return [(False, f"Anmeldung: {err}")]
    serials = {}

    def serial(zone):
        if zone not in serials:
            serials[zone] = 1
            for dc in dcs:
                try:
                    rc, rr = dns_query(dc, zone, 6)
                    v = next((int(v) for _n, t, v in rr if t == 6 and v.isdigit()), 0)
                    if v:
                        serials[zone] = v + 1
                        break
                except OSError:
                    continue
        return serials[zone]

    def why():
        r = c.result or {}
        d = r.get("description", "")
        if d == "insufficientAccessRights":
            return "keine Schreibrechte – dem Konto auf der Zone Schreibrechte geben"
        return f"{d} {r.get('message', '')}".strip()

    def rtype(rec):
        return struct.unpack("<H", rec[2:4])[0] if len(rec) >= 4 else -1

    def put(fq, zone, rec, replace=()):
        nd = st["nodes"].get(fq)
        label = "@" if fq == zone else fq[:-(len(zone) + 1)]
        dn = nd["dn"] if nd else f"DC={escape_rdn(label)},{st['zone_dn'][zone]}"
        if nd and not nd["tomb"]:
            keep = [r for r in nd["recs"] if rtype(r) not in replace]
            ok = c.modify(dn, {"dnsRecord": [(ldap3.MODIFY_REPLACE, keep + [rec])]})
        elif nd:
            ok = c.modify(dn, {"dnsRecord": [(ldap3.MODIFY_REPLACE, [rec])], "dNSTombstoned": [(ldap3.MODIFY_REPLACE, ["FALSE"])]})
        else:
            ok = c.add(dn, ["top", "dnsNode"], {"dnsRecord": [rec]})
            if not ok and (c.result or {}).get("description") == "entryAlreadyExists":
                ok = c.modify(dn, {"dnsRecord": [(ldap3.MODIFY_ADD, [rec])]})
        if ok:
            recs = (nd or {}).get("recs", []) if nd and not nd["tomb"] else []
            st["nodes"][fq] = {"dn": dn, "recs": [r for r in recs if rtype(r) not in replace] + [rec], "tomb": False}
        return ok

    def drop(fq, match):
        nd = st["nodes"].get(fq)
        if not nd or nd["tomb"]:
            return None
        rm = [r for r in nd["recs"] if match(r)]
        if not rm:
            return None
        if len(rm) == len(nd["recs"]):
            ok = c.delete(nd["dn"])
        else:
            ok = c.modify(nd["dn"], {"dnsRecord": [(ldap3.MODIFY_DELETE, rm)]})
        if ok:
            nd["recs"] = [r for r in nd["recs"] if r not in rm]
        return ok
    out = []
    for o in ops:
        fq, ip = o["fq"], o["ip"]
        if o["op"] in ("add_a", "del_a"):
            zone, label = dns_zone_of(fq, st), f"A {fq} → {ip}"
        else:
            zone, label = dns_zone_of(rev_name(ip), st, True), f"PTR {ip} → {fq}"
        if not zone:
            out.append((False, f"{label}: keine passende Zone im AD"))
            continue
        try:
            if o["op"] == "add_a":
                ok = put(fq, zone, ms_dns_record(1, socket.inet_aton(ip), serial(zone)))
            elif o["op"] == "set_ptr":
                ok = put(rev_name(ip), zone, ms_dns_record(12, ms_count_name(fq), serial(zone)), replace=(12,))
            elif o["op"] == "del_a":
                ok = drop(fq, lambda r: rtype(r) == 1 and r[24:28] == socket.inet_aton(ip))
            else:
                ok = drop(rev_name(ip), lambda r: rtype(r) == 12 and _ms_dns_name(r[24:]) == fq)
        except Exception as ex:  # noqa: BLE001
            out.append((False, f"{label}: {ex}"))
            continue
        if ok is None:
            out.append((True, f"{label}: war schon nicht mehr vorhanden"))
        else:
            out.append((bool(ok), f"{label}: " + ({"add_a": "angelegt", "set_ptr": "gesetzt"}.get(o["op"], "gelöscht") if ok else why())))
    c.unbind()
    return out


def net_dcs(ip=None):
    """Domaenencontroller fuer eine Adresse: aus dem Netz (ad_dc), sonst aus irgendeinem Netz bzw. den AD-Einstellungen."""
    nets = ipplan()["nets"]
    n = net_of(ip, nets) if ip and valid_ip(ip) else None
    for x in ([n] if n else []) + nets:
        dcs = [y for y in re.split(r"[,;\s]+", (x or {}).get("ad_dc") or "") if valid_ip(y)]
        if dcs:
            return dcs
    return [y for y in re.split(r"[,;\s]+", dir_conf()["ad"].get("servers") or "") if y]


def dns_preview(old, new, back):
    """Nach einer Aenderung im Netzplan: passende DNS-Aenderungen ermitteln; gibt es welche -> Vorschau-Seite."""
    user, pw = ad_dns_account()
    ip = (new or old or {}).get("ip")
    dcs = net_dcs(ip)
    if not (user and pw and dcs):
        return None
    st = {}
    try:
        ad_dns_names(dcs, user, pw, state=st)
    except Exception:  # noqa: BLE001
        return None
    ops = dns_changes(old, new, st)
    if not ops:
        return None
    tok = pending_put({"kind": "dns", "ops": ops, "dcs": dcs, "back": back,
                       "title": f"{(new or old).get('name') or ''} {(new or old).get('ip')}".strip()})
    return redirect(url_for("dns_write", t=tok))


@app.route("/netzplan/dns", methods=["GET", "POST"])
@admin_required
def dns_write():
    tok = request.values.get("t", "")
    pend = pending_get(tok)
    if not pend or pend.get("kind") != "dns":
        flash("Die DNS-Vorschau ist abgelaufen – bitte den Eintrag erneut speichern.", "err")
        return redirect(url_for("netplan"))
    if request.method == "POST":
        pick = {int(x) for x in request.form.getlist("op") if x.isdigit()}
        ops = [o for i, o in enumerate(pend["ops"]) if i in pick]
        _PENDING.pop(tok, None)
        if not ops:
            flash("Nichts ins DNS geschrieben.", "ok")
            return redirect(pend["back"])
        user, pw = ad_dns_account()
        res = ad_dns_apply(pend["dcs"], user, pw, ops)
        good = sum(1 for ok, _ in res if ok)
        flash(f"DNS: {good} von {len(res)} Änderungen geschrieben – die DNS-Server übernehmen sie in der Regel innerhalb "
              "von 3 Minuten.", "ok" if good == len(res) else "err")
        for ok, txt in res:
            if not ok:
                flash(txt, "err")
        return redirect(pend["back"])
    rows = [dict(o, act=DNS_OP_TEXT[o["op"]][0], typ=DNS_OP_TEXT[o["op"]][1], i=i) for i, o in enumerate(pend["ops"])]
    return render_template("dnswrite.html", rows=rows, tok=tok, back=pend["back"], title=pend.get("title", ""))


def ad_dns_account():
    for x in dns_data()["sources"]:
        if x.get("type") == "ad" and x.get("enabled", True) and x.get("user") and x.get("password"):
            return x["user"], x["password"]
    a = dir_conf()["ad"]
    return a.get("bind_user") or "", a.get("bind_password") or ""


def apply_dns_names(d, names, net=None, src=None, nids=None):
    """{ip: [fqdn]} in die Eintraege uebernehmen (DNS-Name, weitere Namen). Rueckgabe: Anzahl geaenderter Eintraege.
    src = ID der DNS-Quelle: hat sie fuer das Netz Vorrang vor der Quelle des bisherigen Namens, wird ihr Name zum
    DNS-Namen (der bisherige rueckt zu den weiteren Namen). Ohne src (Netzscan) wird nur Fehlendes ergaenzt."""
    ch, nets = 0, d.get("nets", [])
    for e in d.get("entries", []):
        if e.get("kind") == "alt" or e["ip"] not in names:
            continue
        if net is not None and ipaddress.ip_address(e["ip"]) not in net:
            continue
        if nids is not None and (entry_net(e, nets) or {}).get("id") not in nids:
            continue
        new = [x.strip().rstrip(".").lower() for x in names[e["ip"]] if x and "." in x]
        if src and new and e.get("dns") and new[0] != e["dns"].lower() and e.get("dns_src") != "manuell":
            order = dns_order(entry_net(e, nets) or {})
            rank = lambda k: order.index(k) if k in order else len(order)  # noqa: E731
            if rank(src) < rank(e.get("dns_src")) or e.get("dns_src") is None and src in order[:1]:
                old = e["dns"]
                e["dns"] = new[0]
                e["fqdns"] = [old] + [x for x in e.get("fqdns") or [] if x.lower() != new[0]]
                ch += 1
        if src and new and (not e.get("dns") or e["dns"].lower() == new[0]):
            e["dns_src"] = src
        ch += add_names(e, *names[e["ip"]])
    return ch


def netplan_dns_names(n):
    """Alle bekannten DNS-Namen der Adressen eines Netzes: AD (mit Konto) oder Zonenuebertragung. -> ({ip: [fqdn]}, Hinweis)"""
    servers = [x for x in re.split(r"[,;\s]+", n.get("dns") or "") if valid_ip(x)]
    dcs = [x for x in re.split(r"[,;\s]+", n.get("ad_dc") or "") if valid_ip(x)]
    user, pw = ad_dns_account()
    if dcs and user and pw:
        zs, notes, hid = [], [], {}
        r, err = ad_dns_names(dcs, user, pw, zs, notes, hid)
        return (r, " ".join(notes), sorted(zs), hid) if r else ({}, f"AD-DNS: {err}", sorted(zs), hid)
    zones = [z for z in {(n.get("domain") or "").lower()} if z]
    r = dns_names_axfr(servers, zones) if servers and zones else {}
    return r, ("" if r else ("Für alle DNS-Namen je IP: unter DNS-Quellen › Active Directory ein Konto zum Lesen angeben." if dcs else "")), [], None


def entry_net(e, nets):
    """Netz eines Eintrags. Gleiche Netze gibt es an mehreren Standorten (je Firewall): dann entscheidet das beim
    Eintrag vermerkte Netz ("nid") bzw. die DHCP-Quelle ("dsrc"), sonst das kleinste passende Netz."""
    ip = e.get("ip")
    if not valid_ip(ip):
        return None
    a = ipaddress.ip_address(ip)

    def has(n):
        try:
            return a in ipaddress.ip_network(n["cidr"], strict=False)
        except ValueError:
            return False
    if e.get("nid"):
        n = next((x for x in nets if x["id"] == e["nid"] and has(x)), None)
        if n:
            return n
    if e.get("dsrc"):
        c = [x for x in nets if x.get("dsid") == e["dsrc"] and has(x)]
        if c:
            return net_of(ip, c)
    return net_of(ip, nets)


def host_nets(hl, nets, cur=None):
    """Maschinen fuer die Auswahl im Netzplan: mit IP und Netz, sortiert nach Netz (das gerade offene zuerst)."""
    out = []
    for h in hl:
        addrs = [a for a in addr_list(h) if valid_ip(a)]
        hit = next(((a, net_of(a, nets)) for a in addrs if net_of(a, nets)), None) or ((addrs[0] if addrs else ""), None)
        nn = hit[1]
        out.append({"name": h["name"], "disp": display_name(h), "ip": hit[0],
                    "net": (nn.get("name") or nn["cidr"]) if nn else "ohne Netz im Netzplan",
                    "k": (0 if cur and nn and nn["id"] == cur["id"] else 1 if nn else 2, (nn.get("name") or nn["cidr"]).lower() if nn else "",
                          display_name(h).lower())})
    return sorted(out, key=lambda x: x["k"])


def net_of(ip, nets):
    """Kleinstes Netz, das die IP enthaelt."""
    best, plen = None, -1
    for n in nets:
        try:
            net = ipaddress.ip_network(n["cidr"], strict=False)
            if ipaddress.ip_address(ip) in net and net.prefixlen > plen:
                best, plen = n, net.prefixlen
        except ValueError:
            continue
    return best


def host_macs(name):
    """{IP: MAC} aus den Fakten einer Maschine (Linux: ansible_<iface>, Windows: ansible_interfaces)."""
    f, out = facts_of(name), {}
    for i in f.get("ansible_interfaces") or []:
        if isinstance(i, dict):  # Windows
            ip4 = i.get("ipv4") or {}
            addrs = [ip4.get("address")] if isinstance(ip4, dict) else []
            mac = i.get("macaddress")
        else:
            d = f.get("ansible_" + str(i).replace("-", "_").replace(".", "_")) or {}
            addrs = [(d.get("ipv4") or {}).get("address")] + [x.get("address") for x in d.get("ipv4_secondaries") or []]
            mac = d.get("macaddress")
        for a in addrs:
            if a and mac and a not in out:
                out[a] = norm_mac(mac) or mac
    return out


def retired(ents, nets, ip, nid, mac):
    """True, wenn das Geraet auf dieser IP als "Außer Betrieb" markiert ist (gleiche MAC oder MAC unbekannt):
    dann legen Abgleich, Scan und DHCP-Mithoeren dafuer keinen neuen Eintrag an."""
    mac = norm_mac(mac or "")
    return any(e["ip"] == ip and e.get("kind") == "alt" and (nid is None or (entry_net(e, nets) or {}).get("id") == nid)
               and (not mac or not norm_mac(e.get("mac") or "") or norm_mac(e["mac"]) == mac) for e in ents)


def add_alias(e, *names):
    """Weitere Namen einer IP merken (Kurzform, ohne Dubletten und ohne den Hauptnamen). True bei Aenderung."""
    al = list(e.get("aliases") or [])
    have = {(e.get("name") or "").lower(), (e.get("dns") or "").split(".")[0].lower()} | {a.lower() for a in al}
    for nm in names:
        nm = clean((nm or "").strip().rstrip("."), 80)
        short = nm.split(".")[0] if nm and not valid_ip(nm) else ""
        if short and short.lower() not in have:
            al.append(short)
            have.add(short.lower())
    if al != list(e.get("aliases") or []):
        e["aliases"] = al[:20]
        return True
    return False


def add_names(e, *fqdns):
    """Volle DNS-Namen zu einem Eintrag: der erste wird DNS-Name, weitere kommen nach "fqdns"; Kurzformen nach "aliases"."""
    ch = False
    fq = list(e.get("fqdns") or [])
    have = {x.lower() for x in fq} | {(e.get("dns") or "").lower()}
    for f in fqdns:
        f = (f or "").strip().rstrip(".").lower()
        if not f or "." not in f or valid_ip(f) or f in have or f.endswith(".arpa"):
            continue
        have.add(f)
        ch = True
        if not e.get("dns"):
            e["dns"] = f
        else:
            fq.append(f)
    if fq:
        e["fqdns"] = fq[:30]
    return add_alias(e, *fqdns) or ch


@app.template_filter("net_label")
def net_label(nid):
    n = next((x for x in ipplan()["nets"] if x["id"] == nid), None)
    return (n["name"] or n["cidr"]) if n else "?"


@app.template_filter("domain_of")
def domain_of(fq):
    fq = (fq or "").lower()
    return fq.split(".", 1)[1] if fq.count(".") >= 2 else ""


# ---- DHCP mithoeren: Geraete senden bei der Adress-Anfrage ihren Namen (Option 12) als Rundruf ins Netz.
# Ansible-UI hoert nur zu (sendet nichts) und merkt sich MAC -> Name / Hersteller-Kennung (Option 60).
DHCP_SNIFF = {"state": "aus", "error": "", "since": "", "count": 0, "last": ""}
DHCP_SEEN = None
DHCP_SEEN_LOCK = threading.Lock()


def dhcp_seen():
    global DHCP_SEEN
    with DHCP_SEEN_LOCK:
        if DHCP_SEEN is None:
            DHCP_SEEN = load("dhcpseen.json", {})
        return DHCP_SEEN


def dhcp_parse(pkt):
    """BOOTP/DHCP-Anfrage eines Geraets zerlegen: {mac, name, vendor, ip} oder None."""
    if len(pkt) < 240 or pkt[0] != 1 or pkt[2] != 6 or pkt[236:240] != b"\x63\x82\x53\x63":
        return None
    opts, i = {}, 240
    while i < len(pkt):
        o = pkt[i]
        if o == 255:
            break
        if o == 0:
            i += 1
            continue
        if i + 1 >= len(pkt):
            break
        ln = pkt[i + 1]
        opts.setdefault(o, pkt[i + 2:i + 2 + ln])
        i += 2 + ln

    def txt(b):
        return re.sub(r"[^\w .\-+()]", "", b.decode("utf-8", "replace")).strip()[:63]
    name = txt(opts.get(12, b""))
    fq = opts.get(81, b"")
    if not name and len(fq) > 3:  # Client-FQDN: ASCII oder (Flag E) DNS-Labels
        raw, labels, j = fq[3:], [], 0
        if fq[0] & 4:
            while j < len(raw) and raw[j]:
                labels.append(raw[j + 1:j + 1 + raw[j]].decode("utf-8", "replace"))
                j += 1 + raw[j]
            raw = ".".join(labels).encode()
        name = txt(raw).split(".")[0]
    ip = opts.get(50, b"")
    ip = socket.inet_ntoa(ip) if len(ip) == 4 else (socket.inet_ntoa(pkt[12:16]) if pkt[12:16] != b"\0\0\0\0" else "")
    mt = opts.get(53, b"\0")
    return {"mac": ":".join("%02X" % b for b in pkt[28:34]), "name": name, "vendor": txt(opts.get(60, b"")), "ip": ip,
            "type": mt[0] if mt else 0}


def dhcp_vendor_os(v):
    """Hersteller-Kennung (DHCP-Option 60) -> Betriebssystem, soweit eindeutig."""
    v = (v or "").lower()
    m = re.match(r"android-dhcp-(\d+)", v)
    if m:
        return "Android " + m.group(1)
    if v.startswith("android"):
        return "Android"
    if v.startswith("msft"):
        return "Windows"
    if v.startswith("dhcpcd") or v.startswith("udhcp"):
        return "Linux"
    return ""


DHCP_AUTO_LAST = {}


def dhcp_auto_add(mac, ip, name):
    """Neu gehoertes Geraet: in den Netzplan eintragen (wie beim Scan) und seine Ports pruefen - hoechstens alle 6 h je Geraet."""
    if time.time() - DHCP_AUTO_LAST.get(mac, 0) < 6 * 3600:
        return
    DHCP_AUTO_LAST[mac] = time.time()
    time.sleep(6)  # Geraet braucht einen Moment, bis die Adresse aktiv ist
    if subprocess.run(["ping", "-c", "2", "-W", "1", ip], capture_output=True).returncode != 0 and \
            not any(tcp_ok(ip, pt, 1.0) for pt in (80, 443, 22, 445, 62078, 8080)):
        return  # nicht erreichbar (Adresse abgelehnt oder anderes Netz)
    with LOCK:
        d = load("ipplan.json", {})
        n = net_of(ip, d.get("nets", []))
        if not n:
            return  # Netz nicht im Netzplan
        ents = d.setdefault("entries", [])
        here = [e for e in ents if (entry_net(e, d["nets"]) or {}).get("id") == n["id"] and e.get("kind") != "alt"]
        ch = False
        for e in list(here):  # Geraet hat jetzt eine andere dynamische Adresse -> alten Auto-Eintrag entfernen
            if e["ip"] != ip and e.get("auto") in (True, "scan") and e.get("kind") == "dynamisch" and (e.get("mac") or "").upper() == mac:
                ents.remove(e)
                ch = True
        ex = [e for e in here if e["ip"] == ip and e in ents]
        for e in ex:
            if e.get("auto") in (True, "scan") and e.get("kind") == "dynamisch" and (e.get("mac") or "").upper() not in ("", mac):
                e.update(mac=mac, name=name, dns="", changed=now())  # Adresse jetzt bei einem anderen Geraet
                ch = True
            elif not e.get("mac") or (not e.get("name") and name):
                e["mac"] = e.get("mac") or mac
                e["name"] = e.get("name") or name
                ch = True
        if not ex and not retired(ents, d["nets"], ip, n["id"], mac):
            ents.append({"id": uuid.uuid4().hex[:10], "ip": ip, "name": name, "mac": mac, "mac_fake": False, "dns": "", "domain": "",
                         "func": "", "kind": scan_kind(n, ip), "new_ip": "", "host": "", "note": "", "changed": now(),
                         "auto": "scan", "nid": n["id"]})
            ch = True
        if ch:
            save("ipplan.json", d)
        if NETSCAN.get("running"):
            return  # der laufende Scan erfasst das Geraet
        NETSCAN.update(running=True, net=n["id"], phase=f"Ports von {ip} (neu verbunden)", done=0, total=1, active=[], stamp=None)
    device_scan_job(n["id"], ip)


def dhcp_sniff_loop():
    try:
        sk = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
        sk.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)
        if hasattr(socket, "SO_REUSEPORT"):
            sk.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEPORT, 1)
        sk.setsockopt(socket.SOL_SOCKET, socket.SO_BROADCAST, 1)
        sk.bind(("0.0.0.0", 67))
        sk.settimeout(60)
    except OSError as e:
        DHCP_SNIFF.update(state="fehler", error=f"Port 67 (DHCP) nicht nutzbar: {e}")
        return
    DHCP_SNIFF.update(state="an", since=now())
    seen, last_save, dirty = dhcp_seen(), time.time(), False
    while True:
        try:
            pkt = sk.recvfrom(4096)[0]
        except socket.timeout:
            pkt = None
        except OSError:
            time.sleep(5)
            continue
        x = dhcp_parse(pkt) if pkt else None
        if x and (x["name"] or x["vendor"]):
            with DHCP_SEEN_LOCK:
                old = seen.get(x["mac"], {})
                new = {"name": x["name"] or old.get("name", ""), "vendor": x["vendor"] or old.get("vendor", ""),
                       "ip": x["ip"] or old.get("ip", ""), "seen": now()}
                changed = any(new[k] != old.get(k) for k in ("name", "vendor", "ip"))
                seen[x["mac"]] = new
            DHCP_SNIFF["count"] += 1
            if x["type"] == 3 and valid_ip(x["ip"]):  # DHCPREQUEST: Geraet verbindet sich -> eintragen und scannen
                threading.Thread(target=dhcp_auto_add, args=(x["mac"], x["ip"], new["name"]), daemon=True).start()
            DHCP_SNIFF["last"] = f"{new['name'] or x['mac']} ({new['seen'][11:16]})"
            dirty = True
            if changed:
                last_save = 0
        if dirty and time.time() - last_save > 600:
            with DHCP_SEEN_LOCK:
                snap = dict(seen)
            save("dhcpseen.json", snap)
            last_save, dirty = time.time(), False


def plan_rows():
    """Alle Eintraege: eigene + automatisch aus den Maschinen, dazu Zielzeilen geplanter Aenderungen und Warnungen."""
    d = ipplan()
    hs = {h["name"]: h for h in hosts()}
    rows = []
    for e in d["entries"]:
        r = dict(e, src="plan")
        h = hs.get(e.get("host") or "")
        r["host"], r["hdisp"] = (h["name"], display_name(h)) if h else ("", "")
        r["vh"] = [{"name": x, "disp": display_name(hs[x])} for x in e.get("vhosts") or [] if x in hs]
        rows.append(r)
    linked = {(r["host"], r["ip"]) for r in rows if r["host"]}
    for h in hs.values():
        ips = [a for a in addr_list(h) if valid_ip(a)]
        if not ips:
            continue
        macs = host_macs(h["name"])
        for r in rows:
            if r["host"] == h["name"] and not r.get("mac") and macs.get(r["ip"]):
                r["mac"], r["mac_auto"] = macs[r["ip"]], True
        for a in ips:
            if (h["name"], a) not in linked:
                rows.append({"id": "", "ip": a, "name": display_name(h), "mac": macs.get(a, ""), "mac_auto": bool(macs.get(a)),
                             "kind": "fest", "host": h["name"], "hdisp": display_name(h), "src": "maschine"})
    seen = dhcp_seen()
    for r in rows:  # vom Geraet bei der DHCP-Anfrage gesendet (mitgehoert)
        x = seen.get((r.get("mac") or "").upper())
        if x and r.get("kind") != "alt":
            if not r.get("name") and x.get("name"):
                r["name"], r["name_dhcp"] = x["name"], x["seen"]
            r["dhcp_os"] = dhcp_vendor_os(x.get("vendor"))
    for r in list(rows):
        if r.get("kind") == "geplant" and valid_ip(r.get("new_ip")):
            rows.append(dict(r, ip=r["new_ip"], src="ziel", from_ip=r["ip"]))
    ipc, macc = {}, {}
    for r in rows:
        x = entry_net(r, d["nets"])
        r["net"] = x["id"] if x else ""
    for r in rows:
        if r.get("kind") not in ("alt", "virtuell"):
            ipc[(r["net"], r["ip"])] = ipc.get((r["net"], r["ip"]), 0) + 1
        if r.get("mac") and r.get("kind") != "alt" and r["src"] != "ziel":
            k = (r["net"], r["mac"].upper())  # gleiche MAC nur im selben Netz ein Fehler (z. B. USB-LAN an mehreren Standorten)
            macc[k] = macc.get(k, 0) + 1
    nets = d.get("nets", [])
    for r in rows:
        r["conflict"] = ipc.get((r["net"], r["ip"]), 0) > 1 and r.get("kind") not in ("alt", "virtuell")
        r["macdup"] = bool(r.get("mac")) and r.get("kind") != "alt" and r["src"] != "ziel" and macc.get((r["net"], r["mac"].upper()), 0) > 1
        if r["macdup"]:  # wo die MAC sonst noch steht (IP, Name, Netz)
            r["macdup"] = []
            for o in rows:
                if o is not r and o["net"] == r["net"] and (o.get("mac") or "").upper() == r["mac"].upper() and o.get("kind") != "alt" and o["src"] != "ziel":
                    on = entry_net(o, nets)
                    r["macdup"].append({"ip": o["ip"], "name": o.get("name") or "", "net": (on["name"] or on["cidr"]) if on else "ohne Netz"})
    rows.sort(key=lambda r: (ip_int(r["ip"]), r.get("kind") == "alt", r["src"] == "ziel", (r.get("name") or "").lower()))
    return d, rows


def net_table(n, rows):
    """Zeilen eines Netzes: jede Adresse (bis 4096) mit ihren Eintraegen, sonst nur die belegten."""
    info = net_info(n)
    by_ip = {}
    for r in rows:
        if r.get("net") == n["id"]:
            by_ip.setdefault(r["ip"], []).append(r)
    lo, hi = ip_int(n.get("dhcp_from")), ip_int(n.get("dhcp_to"))
    base = int(info["obj"].network_address)
    if info["obj"].num_addresses <= 4096:
        addrs = [str(ipaddress.ip_address(i)) for i in range(base, int(info["obj"].broadcast_address) + 1)]
    else:
        addrs = sorted(by_ip, key=ip_int)
    out = []
    for a in addrs:
        cls, lab = "", ""
        if a == info["address"] and info["obj"].prefixlen < 31:
            cls, lab = "net", "Netzadresse"
        elif a == info["broadcast"] and info["obj"].prefixlen < 31:
            cls, lab = "bc", "Broadcast"
        elif a == n.get("gateway"):
            cls, lab = "gw", "Gateway"
        elif (lo and lo <= ip_int(a) <= (hi or lo)) or any(ip_int(x) <= ip_int(a) <= ip_int(y) for x, y in n.get("pools") or []):
            cls, lab = "dhcp", "DHCP-Pool"
        out.append({"ip": a, "n": ip_int(a) - base, "cls": cls, "label": lab, "entries": by_ip.get(a, [])})
    used = len([a for a, es in by_ip.items() if any(e.get("kind") != "alt" for e in es)])
    return info, out, used


def sync_host_ip(name, old_ip, new_ip, kind):
    """IP eines verknuepften Eintrags ins Adressfeld der Maschine uebernehmen. Rueckgabe: Hinweistext oder ''."""
    if not name or kind not in SYNC_KINDS or not valid_ip(new_ip):
        return ""
    with LOCK:
        all_h = load("hosts.json", [])
        h = next((x for x in all_h if x["name"] == name), None)
        if not h:
            return ""
        addrs = addr_list(h)
        if old_ip and old_ip != new_ip and old_ip in addrs:
            addrs[addrs.index(old_ip)] = new_ip
        elif new_ip not in addrs and len(addrs) < 5:
            addrs.append(new_ip)
        else:
            return ""
        h["address"] = ", ".join(dict.fromkeys(addrs))
        save("hosts.json", all_h)
    return f" Adresse von {display_name(h)} ist jetzt {h['address']}."


def plan_host_changed(old_name, new_name, old_addrs, new_addrs):
    """Maschine umbenannt/Adresse geaendert (new_name) oder geloescht (new_name=None): Netzplan-Eintraege nachziehen."""
    with LOCK:
        d = load("ipplan.json", None)
        if not d:
            return
        ch = False
        for e in d.get("entries", []):
            if old_name in (e.get("vhosts") or []):
                ch = True
                e["vhosts"] = [new_name if x == old_name else x for x in e["vhosts"] if new_name or x != old_name]
            if e.get("host") != old_name:
                continue
            ch = True
            if not new_name:
                e["host"] = ""
                continue
            e["host"] = new_name
            if e["ip"] in old_addrs and e["ip"] not in new_addrs and e.get("kind") in SYNC_KINDS:
                i = old_addrs.index(e["ip"])  # gleiche Position im Adressfeld = dieselbe Schnittstelle
                if i < len(new_addrs) and new_addrs[i] not in old_addrs and valid_ip(new_addrs[i]):
                    e["ip"], e["changed"] = new_addrs[i], now()
        if ch:
            save("ipplan.json", d)


def net_sorted(d):
    """Netze in der Reihenfolge, die der Benutzer per Ziehen festgelegt hat; neue Netze danach, nach Adresse."""
    order = {i: k for k, i in enumerate(d.get("net_order") or [])}
    return sorted(d["nets"], key=lambda x: (order.get(x["id"], 10 ** 6), ip_int(x["cidr"].split("/")[0])))


@app.post("/netzplan/reihenfolge")
@admin_required
def netplan_order():
    """Neue Reihenfolge der Netz-Reiter (Drag & Drop) sofort speichern. Ist ein Standort gewaehlt, kommen nur dessen
    Netze - sie tauschen dann nur untereinander die Plaetze, die anderen bleiben, wo sie sind."""
    want = [i for i in request.form.getlist("id") if i]
    with LOCK:
        d = load("ipplan.json", {})
        full = [x["id"] for x in net_sorted(d)]
        given = [i for i in dict.fromkeys(want) if i in full]
        pos = [k for k, i in enumerate(full) if i in given]
        for k, i in zip(pos, given):
            full[k] = i
        d["net_order"] = full
        save("ipplan.json", d)
    return ("", 204)


@app.route("/netzplan")
@admin_required
def netplan():
    loc_nets_migrate()
    d, rows = plan_rows()
    nets = net_sorted(d)
    want = request.args.get("netz", "")
    if request.args.get("ip") and not want:
        x = net_of(request.args["ip"], nets) if valid_ip(request.args["ip"]) else None
        want = x["id"] if x else "-"
    for x in nets:
        x["loc"] = net_location(x)
    lnames = loc_names()
    nlocs = list(lnames) + (["-"] if any(not x["loc"] for x in nets) else [])
    if "standort" in request.args:  # gewaehlter Standort bleibt fuer die Sitzung
        session["np_loc"] = request.args["standort"]
    loc = session.get("np_loc", "")
    if loc and loc not in nlocs:
        loc = ""
    picked = next((x for x in nets if x["id"] == want), None)
    if picked and loc and (picked["loc"] or "-") != loc:  # direkt aufgerufenes Netz: Standort mitwechseln
        loc = session["np_loc"] = picked["loc"] or "-"
    shown = [x for x in nets if not loc or (x["loc"] or "-") == loc]
    n = picked or (shown[0] if shown and want != "-" else None)
    orphans = [r for r in rows if not r["net"]]
    stats = {x["id"]: net_table(x, rows)[2] for x in nets}
    info, table = (None, [])
    empty_loc = bool(loc) and not shown and want != "-"  # Standort ohne Netze
    if n:
        info, table, _ = net_table(n, rows)
    elif not empty_loc:
        table = [{"ip": r["ip"], "n": "", "cls": "", "label": "", "entries": [r]} for r in orphans]
    hl = sorted(hosts(), key=lambda h: display_name(h).lower())
    sc = (d.get("scans") or {}).get(n["id"]) if n else None
    online = set((sc or {}).get("ips", []))
    for t in table:
        t["online"] = (t["ip"] in online) if sc else None
    subnets = 1
    if n:
        me = ipaddress.ip_network(n["cidr"], strict=False)
        subnets = max(1, sum(1 for x in nets if x["id"] != n["id"] and ipaddress.ip_network(x["cidr"], strict=False).subnet_of(me)
                             and ipaddress.ip_network(x["cidr"], strict=False) != me))
    adc = dir_conf()["ad"]
    ad_hint = next((x["ad_dc"] for x in nets if x.get("ad_dc")), "") or \
        (", ".join(x for x in re.split(r"[,;\s]+", adc.get("servers") or "") if valid_ip(x)) if adc.get("enabled", True) else "")
    return render_template("netplan.html", nets=shown, allnets=nets, empty_loc=empty_loc, nlocs=nlocs if nets else [], loc=loc,
                           loc_counts={l: sum(1 for x in nets if (x["loc"] or "-") == l) for l in nlocs}, lnames=lnames, n=n, dorder=dns_order(n) if n else [], info=info, table=table, stats=stats, orphans=orphans, sc=sc,
                           missing=net_missing(n) if n else [], subnets=subnets, ad_hint=ad_hint, newnets=dhcp_new_nets(d),
                           fw_srcs=[x["name"] for x in dhcp_data()["sources"] if x.get("enabled", True)],
                           dns_cov=[x["name"] for x in dns_data()["sources"] if n and x.get("enabled", True) and
                                    (n["id"] in (x.get("nets") or []) or x.get("type") == "fw" and not x.get("nets"))],
                           ad_user=ad_dns_account()[0], ad_haspw=bool(ad_dns_account()[1]),
                           scanning=NETSCAN.get("running") and n and NETSCAN.get("net") == n["id"],
                           kinds=IP_KINDS, kshort=IP_KINDS_SHORT, ports=SCAN_PORTS,
                           hostos={h["name"]: summary(facts_of(h["name"])).get("os", "") for h in hl}, hostlist=host_nets(hl, nets, n), scanhid=load("scanhide.json", {}),
                           sel_ip=request.args.get("ip", ""))


@app.post("/netzplan/eintrag")
@admin_required
def netplan_entry():
    f = request.form
    eid = f.get("id", "")
    kind = f.get("kind") if f.get("kind") in IP_KINDS else "fest"
    e = {"id": eid or uuid.uuid4().hex[:10], "ip": f.get("ip", "").strip(), "name": clean(f.get("name"), 80),
         "mac": f.get("mac", "").strip(), "mac_fake": bool(f.get("mac_fake")), "dns": clean(f.get("dns"), 120),
         "domain": clean(f.get("domain"), 120), "func": clean(f.get("func"), 160), "kind": kind,
         "new_ip": f.get("new_ip", "").strip() if kind == "geplant" else "",
         "host": f.get("host", "") if kind != "virtuell" and any(h["name"] == f.get("host") for h in hosts()) else "",
         "note": clean(f.get("note"), 300), "changed": now()}
    if kind == "virtuell":  # virtuelle IP: mehrere Maschinen teilen sie sich (keine Adress-Uebernahme)
        hn = {h["name"] for h in hosts()}
        vh = [x for x in dict.fromkeys(f.getlist("vhosts")) if x in hn]
        if vh:
            e["vhosts"] = vh
    e["dns"] = e["dns"].lower().rstrip(".")
    fq = [x.lower().rstrip(".") for x in re.split(r"[,;\s]+", f.get("fqdns", "")) if x]
    fq = [x for x in dict.fromkeys(fq) if re.match(r"^[a-z0-9_]([a-z0-9_-]*\.)+[a-z0-9-]+$", x) and x != e["dns"]]
    if fq:
        e["fqdns"] = fq[:30]
    add_alias(e, *re.split(r"[,;\s]+", f.get("aliases", "")))
    back = url_for("netplan", ip=e["ip"] if valid_ip(e["ip"]) else f.get("orig_ip", ""))
    with LOCK:
        d = load("ipplan.json", {})
        ents = d.setdefault("entries", [])
        old = next((x for x in ents if x["id"] == eid), None) if eid else None
        for k in ("nid", "dsrc"):  # Netz bzw. DHCP-Quelle behalten (gleiche Netze an mehreren Standorten)
            if (old or {}).get(k):
                e[k] = old[k]
        if not e.get("nid") and any(x["id"] == f.get("nid") for x in d.get("nets", [])):
            e["nid"] = f.get("nid")
        en = entry_net(e, d.get("nets", []))
        if en:
            e["nid"] = en["id"]
            back = url_for("netplan", ip=e["ip"], netz=en["id"])
        if e["dns"]:  # selbst geaenderter DNS-Name wird von keiner Quelle mehr ueberschrieben
            e["dns_src"] = (old or {}).get("dns_src") if old and (old.get("dns") or "").lower() == e["dns"] else "manuell"
        if f.get("delete"):
            if old:
                ents.remove(old)
                save("ipplan.json", d)
                flash(f"Eintrag {old['ip']} {old.get('name', '')} gelöscht.", "ok")
        if f.get("delete"):
            return (dns_preview(old, None, back) if old else None) or redirect(back)
        err = None
        if not valid_ip(e["ip"]):
            err = "IP-Adresse ungültig (IPv4, z. B. 192.168.0.15)."
        elif e["mac"] and not norm_mac(e["mac"]):
            err = "MAC-Adresse ungültig (12 Hex-Zeichen, z. B. 02:11:22:33:44:55)."
        elif e["new_ip"] and not valid_ip(e["new_ip"]):
            err = "Neue IP ungültig."
        if err:
            flash(err, "err")
            return redirect(back)
        e["mac"] = norm_mac(e["mac"])
        if old:
            ents[ents.index(old)] = e
        else:
            ents.append(e)
        save("ipplan.json", d)
    msg = sync_host_ip(e["host"], (old or {}).get("ip") or f.get("orig_ip", ""), e["ip"], kind)
    flash(f"{e['ip']} {e['name']} gespeichert.{msg}", "ok")
    return dns_preview(old, e, back) or redirect(back)


@app.post("/netzplan/uebernehmen")
@admin_required
def netplan_apply():
    with LOCK:
        d = load("ipplan.json", {})
        e = next((x for x in d.get("entries", []) if x["id"] == request.form.get("id")), None)
        if not e or e.get("kind") != "geplant" or not valid_ip(e.get("new_ip")):
            abort(400)
        old_ip = e["ip"]
        before = dict(e)
        e["ip"], e["new_ip"], e["kind"], e["changed"] = e["new_ip"], "", "fest", now()
        save("ipplan.json", d)
    msg = sync_host_ip(e.get("host"), old_ip, e["ip"], "fest")
    flash(f"Geplante Änderung übernommen: {e.get('name', '')} {old_ip} → {e['ip']}.{msg}", "ok")
    return dns_preview(before, e, url_for("netplan", ip=e["ip"])) or redirect(url_for("netplan", ip=e["ip"]))


@app.post("/netzplan/netz")
@admin_required
def netplan_net():
    f = request.form
    with LOCK:
        d = load("ipplan.json", {})
        nets = d.setdefault("nets", [])
        old = next((x for x in nets if x["id"] == f.get("id")), None)
        if f.get("delete"):
            if old:
                nets.remove(old)
                save("ipplan.json", d)
                flash(f"Netz {old['name'] or old['cidr']} gelöscht (die Einträge bleiben unter „Ohne Netz“).", "ok")
            return redirect(url_for("netplan"))
        try:
            net = ipaddress.ip_network(f.get("cidr", "").strip(), strict=False)
            if net.version != 4 or net.prefixlen < 16:
                raise ValueError
        except ValueError:
            flash("Netz ungültig – z. B. 192.168.0.0/24 (IPv4, höchstens /16).", "err")
            return redirect(url_for("netplan", netz=(old or {}).get("id", "")))
        n = {"id": (old or {}).get("id") or uuid.uuid4().hex[:8], "name": clean(f.get("name"), 60), "cidr": str(net),
             "pools": (old or {}).get("pools", []) if old and old["cidr"] == str(net) else [],
             "domain": clean(f.get("domain"), 120), "vlan": clean(f.get("vlan"), 20), "note": clean(f.get("note"), 300),
             "location": f.get("location") if f.get("location") in loc_names() else ""}
        if f.get("location") == "__neu":  # neuen Standort gleich hier anlegen
            nl = f.get("location_new", "").strip()
            if not LOCNAME_RE.match(nl):
                flash("Neuer Standort: bitte einen Namen angeben (höchstens 40 Zeichen, ohne < > \" ' & / \\).", "err")
                return redirect(url_for("netplan", netz=(old or {}).get("id", "")))
            with LOCK:
                locs = locations()
                hit = next((x["name"] for x in locs if x["name"].lower() == nl.lower()), None)
                if not hit:
                    locs.append({"name": nl, "nets": []})
                    save("locations.json", locs)
                    flash(f"Standort „{nl}“ angelegt.", "ok")
            n["location"] = hit or nl
        if old and old.get("location") and f.get("location") is None:
            n["location"] = old["location"]
        dns = [x for x in re.split(r"[,;\s]+", f.get("dns", "")) if x]
        if not all(valid_ip(x) for x in dns):
            flash("DNS-Server: IP-Adressen, mehrere mit Komma.", "err")
            return redirect(url_for("netplan", netz=n["id"] if old else ""))
        n["dns"] = ", ".join(dns)
        for k in ("gateway", "dhcp_from", "dhcp_to"):
            v = f.get(k, "").strip()
            if v and not (valid_ip(v) and ipaddress.ip_address(v) in net):
                flash(f"{ {'gateway': 'Gateway', 'dhcp_from': 'DHCP von', 'dhcp_to': 'DHCP bis'}[k] } liegt nicht im Netz {net}.", "err")
                return redirect(url_for("netplan", netz=n["id"] if old else ""))
            n[k] = v
        n["src"] = dict((old or {}).get("src") or {})
        n["ad_dc"] = (old or {}).get("ad_dc", "")
        n["dnsv"] = dict((old or {}).get("dnsv") or {})
        n["dns_main"] = f.get("dns_main") if f.get("dns_main") in n["dnsv"] else ""
        for k in ("gateway", "dns", "domain", "dhcp_from"):
            if n.get(k) != (old or {}).get(k):
                if n.get(k):
                    n["src"][k] = "manuell"
                else:
                    n["src"].pop(k, None)
        if n["dns_main"] != (old or {}).get("dns_main", ""):
            dns_merge(n)
        if old:
            nets[nets.index(old)] = n
        else:
            nets.append(n)
        reclassify(d, n)
        save("ipplan.json", d)
    msg = f"Netz {n['name'] or n['cidr']} gespeichert."
    if f.get("scan"):
        err = start_netplan_scan(n)
        msg += f" Scan nicht gestartet: {err}" if err else " Scan läuft – Namen, MAC und dynamisch/statisch werden eingetragen."
    flash(msg, "ok")
    return redirect(url_for("netplan", netz=n["id"]))


def net_location(n, extra=""):
    """Standort eines Netzes: selbst gesetzt, sonst ueber die Standort-Netze (Praefix), sonst Standortname im Netz-
    oder Quellennamen (z. B. DHCP-Quelle "Sophos - Garten-FW" -> Standort "Garten"); sonst leer."""
    locs = locations()
    if "location" in n:  # festgelegt (leer = kein Standort)
        return n["location"] if n["location"] in [x["name"] for x in locs] else ""
    addr = (n.get("cidr") or "").split("/")[0]
    best, site = "", ""
    for x in locs:
        for pre in x.get("nets", []):
            if pre and addr.startswith(pre) and len(pre) > len(best):
                best, site = pre, x["name"]
    if site:
        return site
    text = " ".join([n.get("name") or "", extra] + [str(v) for v in (n.get("src") or {}).values()]).lower()
    hit = [x["name"] for x in locs if x["name"].lower() in text]
    return max(hit, key=len) if hit else ""


def prefix_covered(pre, nets):
    """Frueherer Standort-Praefix (z. B. "192.168.203.") liegt in einem Netz des Netzplans bzw. ein Netz beginnt damit."""
    parts = [p for p in pre.split(".") if p]
    probe = ".".join(parts + ["1"] * (4 - len(parts))) if 1 <= len(parts) <= 4 else ""
    for n in nets:
        if n["cidr"].startswith(pre):
            return True
        try:
            if valid_ip(probe) and ipaddress.ip_address(probe) in ipaddress.ip_network(n["cidr"], strict=False):
                return True
        except ValueError:
            continue
    return False


def loc_nets_migrate():
    """Einmalig je Netz: Standort aus den frueheren Standort-Praefixen bzw. Namen festlegen. Praefixe, die ein Netz im
    Netzplan abdeckt, entfallen dann in den Standorten (die Netze kommen von da an aus dem Netzplan)."""
    with LOCK:
        d = load("ipplan.json", {})
        todo = [n for n in d.get("nets", []) if "location" not in n]
        if not todo:
            return
        for n in todo:
            n["location"] = net_location(n)
        save("ipplan.json", d)
        locs = locations()
        for x in locs:
            x["nets"] = [pre for pre in x.get("nets", []) if not prefix_covered(pre, d.get("nets", []))]
        save("locations.json", locs)


def nets_with_sources(d=None):
    """Netze des Netzplans (nach IP sortiert), je mit 'srcs' = Namen der DHCP-Quellen, von denen das Netz stammt:
    die gespeicherte Quelle, sonst alle Quellen, die dieses Netz beim letzten Abgleich gemeldet haben."""
    d = d or ipplan()
    names = {x["id"]: x["name"] for x in dhcp_data()["sources"]}
    seen = {}
    for x in d.get("dhcp_nets") or []:
        nm = names.get(x.get("sid")) or x.get("src")
        if nm and nm not in seen.setdefault(x["cidr"], []):
            seen[x["cidr"]].append(nm)
    out = []
    for n in d.get("nets", []):
        one = n.get("dsrc_name") or names.get(n.get("dsid"))
        out.append(dict(n, srcs=[one] if one else seen.get(n["cidr"], [])))
    return sorted(out, key=lambda x: ip_int(x["cidr"].split("/")[0]))


def dhcp_new_nets(d):
    """Von DHCP-Quellen gemeldete Netze, die im Netzplan noch fehlen (und sich mit keinem ueberschneiden)."""
    have = [(ipaddress.ip_network(x["cidr"], strict=False), x.get("dsid")) for x in d.get("nets", [])]
    out = []
    for x in d.get("dhcp_nets") or []:
        net = ipaddress.ip_network(x["cidr"], strict=False)
        if any(h == net and ds in (None, "", x.get("sid")) for h, ds in have):
            continue  # schon im Netzplan (von dieser Firewall bzw. ohne Quelle)
        if any(net.overlaps(h) and h != net for h, _ in have):
            continue  # ueberschneidet sich mit einem anderen Netz
        out.append(x)
    return sorted(out, key=lambda x: ip_int(x["cidr"].split("/")[0]))


@app.route("/netzplan/standorte", methods=["GET", "POST"])
@admin_required
def netplan_locations():
    """Standorte anlegen und ihnen per Haken Netze aus dem Netzplan zuordnen (jedes Netz hoechstens einem Standort).
    Dieselben Daten wie unter Einstellungen › Standorte."""
    loc_nets_migrate()
    f = request.form
    if request.method == "POST":
        if f.get("act") == "assign":
            names = loc_names()
            with LOCK:
                d = load("ipplan.json", {})
                pick = {}
                for v in f.getlist("a"):  # "<Standort-Nr>|<Netz-ID>"; das erste gewinnt
                    i, _, nid = v.partition("|")
                    if i.isdigit() and int(i) < len(names):
                        pick.setdefault(nid, names[int(i)])
                for n in d.get("nets", []):
                    n["location"] = pick.get(n["id"], "")
                added = take_new_nets(d, pick)  # angehakte Netze aus den DHCP-Quellen gleich uebernehmen
                save("ipplan.json", d)
                loc_prefix_cleanup(d)
            flash(f"Standorte gespeichert: {len(pick)} Netz(e) zugeordnet"
                  + (f", davon {len(added)} neu in den Netzplan übernommen: " + ", ".join(n["name"] or n["cidr"] for n in added) if added else "")
                  + ".", "ok")
        else:
            location_action(f)
        return redirect(url_for("netplan_locations"))
    return render_template("netloc.html", locs=locations(), nets=loc_net_choices())


def loc_device_count():
    """Belegte Adressen (Eintraege ausser "ausser Betrieb") je Standort, ueber das Netz des Eintrags."""
    _, rows = plan_rows()
    nets = {n["id"]: n for n in ipplan()["nets"]}
    seen, out = set(), {}
    for r in rows:
        n = nets.get(r.get("net"))
        if n and n.get("location") and r.get("kind") != "alt" and r.get("src") != "ziel" and (n["id"], r["ip"]) not in seen:
            seen.add((n["id"], r["ip"]))
            out[n["location"]] = out.get(n["location"], 0) + 1
    return out


def loc_net_choices(suggest=True):
    """Netze fuer die Standort-Zuordnung: die im Netzplan und die noch nicht uebernommenen der DHCP-Quellen ("neu",
    je Firewall; mit Vorschlag ueber fruehere IP-Anfaenge bzw. den Namen der Firewall)."""
    nets = [dict(x) for x in ipplan()["nets"]]
    for x in dhcp_new_nets(load("ipplan.json", {})):
        nets.append({"id": f'new:{x.get("sid", "")}:{x["cidr"]}', "name": x["name"], "cidr": x["cidr"], "vlan": x["vlan"], "new": x["src"],
                     "location": net_location({"cidr": x["cidr"], "name": x["name"]}, x.get("src") or "") if suggest else ""})
    nets.sort(key=lambda x: ip_int(x["cidr"].split("/")[0]))
    return nets


def take_new_nets(d, pick):
    """Angehakte "neu"-Netze ({"new:<Quelle>:<CIDR>": Standort}) in den Netzplan uebernehmen. Rueckgabe: neue Netze."""
    added = []
    for x in dhcp_new_nets(d):
        key = f'new:{x.get("sid", "")}:{x["cidr"]}'
        if key in pick and x in dhcp_new_nets(d):
            added.append(take_dhcp_net(d, x, pick[key]))
    if added and not DHCP_STATE.get("running"):  # Reservierungen der neuen Netze eintragen
        DHCP_STATE["running"] = True
        start(dhcp_sync_job)
    return added


def take_dhcp_net(d, x, location=None):
    """Ein von einer DHCP-Quelle gemeldetes Netz in den Netzplan uebernehmen (d wird geaendert, nicht gespeichert)."""
    n = {"id": uuid.uuid4().hex[:8], "name": x["name"], "cidr": x["cidr"], "pools": x["pools"], "domain": x["domain"],
         "vlan": x["vlan"], "note": "", "dns": x["dns"], "gateway": x["gateway"], "dhcp_from": "", "dhcp_to": "",
         "src": {k: x["src"] for k in ("gateway", "dns", "domain") if x[k]}, "ad_dc": "", "dsid": x.get("sid") or "",
         "dsrc_name": x.get("src") or ""}
    n["location"] = net_location(n, x.get("src") or "") if location is None else location
    d.setdefault("nets", []).append(n)
    reclassify(d, n)
    return n


def loc_prefix_cleanup(d):
    """Fruehere Standort-Praefixe entfernen, sobald ein Netz im Netzplan sie abdeckt."""
    locs = locations()
    for x in locs:
        x["nets"] = [pre for pre in x.get("nets", []) if not prefix_covered(pre, d.get("nets", []))]
    save("locations.json", locs)


@app.post("/netzplan/netze-uebernehmen")
@admin_required
def netplan_take_nets():
    want = set(request.form.getlist("cidr"))
    with LOCK:
        d = load("ipplan.json", {})
        nets, added = d.setdefault("nets", []), []
        for x in dhcp_new_nets(d):
            if f'{x.get("sid", "")}:{x["cidr"]}' not in want:
                continue
            added.append(take_dhcp_net(d, x))
        save("ipplan.json", d)
    if not added:
        flash("Kein Netz übernommen.", "err")
        return redirect(url_for("netplan"))
    if not DHCP_STATE.get("running"):  # Reservierungen der neuen Netze eintragen
        DHCP_STATE["running"] = True
        start(dhcp_sync_job)
    flash(f"{len(added)} Netz(e) übernommen: " + ", ".join(n["name"] or n["cidr"] for n in added)
          + ". Reservierungen werden gerade eingetragen; „Netz scannen“ ergänzt die übrigen Geräte.", "ok")
    return redirect(url_for("netplan", netz=added[0]["id"]))


def scan_kind(n, ip):
    """Im DHCP-Pool = dynamisch, sonst statisch (fest am Geraet eingetragen; ohne bekannten Pool ebenfalls statisch)."""
    return "dynamisch" if in_pool(n, ip) else "fest"


def reclassify(d, n):
    """Automatisch angelegte (noch nicht bearbeitete) Eintraege eines Netzes neu einstufen, z. B. nach Aenderung des Pools."""
    nets = d.get("nets", [])
    for e in d.get("entries", []):
        if e.get("auto") in (True, "scan") and e.get("kind") in ("fest", "dynamisch", "unklar") and (entry_net(e, nets) or {}).get("id") == n["id"]:
            e["kind"] = scan_kind(n, e["ip"])


def netplan_scan_job(nid):
    """Netz aus dem Netzplan scannen und Gefundenes eintragen: Namen (DNS/NetBIOS), MAC, offene Dienste;
    dynamisch/statisch nach dem DHCP-Pool. Dynamische Eintraege, die nicht mehr antworten, werden wieder entfernt."""
    try:
        if any(x.get("enabled", True) for x in dhcp_data()["sources"]):
            NETSCAN.update(phase="DHCP abgleichen", done=0, total=0)
            dhcp_sync()
        n = next(x for x in ipplan()["nets"] if x["id"] == nid)
        net = ipaddress.ip_network(n["cidr"], strict=False)
        ips = [str(x) for x in (net.hosts() if net.prefixlen < 31 else net)]
        found = discover(ips, NETSCAN, dns_lookup_servers(n))
        hostips = {a for h in hosts() for a in addr_list(h)}
        NETSCAN.update(phase="DNS-Namen lesen", done=0, total=0)
        try:
            dnsn, dnsh, dnsz, dnshid = netplan_dns_names(n)
        except Exception as ex:  # noqa: BLE001
            dnsn, dnsh, dnsz, dnshid = {}, f"DNS-Namen: {ex}", [], None
        stamp = now()
        added = updated = removed = 0
        with LOCK:
            d = load("ipplan.json", {})
            ents = d.setdefault("entries", [])
            n = next(x for x in d.get("nets", []) if x["id"] == nid)
            if dnsz:
                n["zones"] = dnsz
            if dnshid is not None:
                n["zones_hidden"] = dnshid
            seen = {x["ip"] for x in found}
            snap_keys = (("name", "Hostname"), ("mac", "MAC"), ("dns", "DNS-Name"), ("fqdns", "weitere Namen"), ("aliases", "Kurznamen"))
            snap = {id(e): {k: json.dumps(e.get(k) or "") for k, _ in snap_keys} for e in ents
                    if (entry_net(e, d["nets"]) or {}).get("id") == nid}
            new_list, gone_list = [], []
            for x in found:
                name = (x["dns"].split(".")[0] if x["dns"] else "") or x["nb"]
                mac = norm_mac(x["mac"])
                ex = [e for e in ents if e["ip"] == x["ip"] and e.get("kind") != "alt" and (entry_net(e, d["nets"]) or {}).get("id") == nid]
                for e in ex:  # vorhandene Eintraege nur ergaenzen, nie ueberschreiben
                    ch = False
                    for k, v in (("name", name), ("mac", mac), ("dns", x["dns"])):
                        if v and not e.get(k):
                            e[k], ch = v, True
                    ch = add_names(e, x["dns"], *x.get("aliases", [])) or ch
                    ch = add_alias(e, x["nb"]) or ch
                    if (e.get("note") or "").startswith("Scan: "):
                        e["note"] = ""
                    updated += ch
                if ex or x["ip"] in hostips or retired(ents, d["nets"], x["ip"], nid, mac):
                    continue
                ne = {"id": uuid.uuid4().hex[:10], "ip": x["ip"], "name": name, "mac": mac, "mac_fake": False,
                      "dns": x["dns"], "domain": "", "func": "", "kind": scan_kind(n, x["ip"]), "new_ip": "", "host": "",
                      "note": "", "changed": stamp, "auto": "scan", "nid": nid}
                add_names(ne, *x.get("aliases", []))
                add_alias(ne, x["nb"])
                ents.append(ne)
                new_list.append({"ip": ne["ip"], "name": ne["name"], "mac": ne["mac"], "dns": ne["dns"], "kind": ne["kind"]})
                added += 1
            for e in list(ents):
                if e.get("auto") in (True, "scan") and e.get("kind") == "dynamisch" and e["ip"] not in seen \
                        and (entry_net(e, d["nets"]) or {}).get("id") == nid:
                    ents.remove(e)  # DHCP-Adresse ist wieder frei
                    gone_list.append({"ip": e["ip"], "name": e.get("name") or ""})
                    removed += 1
            if dnsn:
                apply_dns_names(d, dnsn, net, nids={nid})
            upd_list = []  # was sich je Eintrag geaendert hat (vorher -> nachher)
            for e in ents:
                old = snap.get(id(e))
                if old is None:
                    continue
                ch = [{"f": lbl, "a": json.loads(old[k]), "b": e.get(k) or ""} for k, lbl in snap_keys if json.dumps(e.get(k) or "") != old[k]]
                if ch:
                    upd_list.append({"ip": e["ip"], "name": e.get("name") or "", "ch": ch})
            upd_list.sort(key=lambda x: ip_int(x["ip"]))
            updated = len(upd_list)
            sfx = {}
            for x in found:  # haeufigste DNS-Endung = Domain des Netzes
                if x["dns"].count(".") >= 2:
                    dom = x["dns"].split(".", 1)[1].lower()
                    sfx[dom] = sfx.get(dom, 0) + 1
            if sfx:
                net_fill(n, "DNS (Scan)", domain=max(sfx, key=sfx.get))
            d.setdefault("scans", {})[nid] = {"time": stamp, "ips": sorted(seen, key=ip_int), "added": added,
                                               "ports": {x["ip"]: x["ports"] for x in found if x["ports"]},
                                               "ping": [x["ip"] for x in found if x.get("ping")],
                                               "os": {x["ip"]: x["os"] for x in found if x.get("os")},
                                               "updated": updated, "removed": removed, "hint": dnsh, "full": [],
                                               "added_list": new_list, "upd_list": upd_list, "gone_list": gone_list,
                                               "svc": {}}
            save("ipplan.json", d)
        # Danach je Geraet die 1000 haeufigsten Ports; jedes fertige Geraet wird sofort eingetragen (die Seite holt es sich laufend)
        byip = {x["ip"]: x for x in found}
        NETSCAN.update(phase="1000 häufigste Ports je Gerät", done=0, total=len(found), stamp=stamp)

        def full(ip):
            device_ports(nid, stamp, ip, byip[ip]["ports"], byip[ip].get("nb"), byip[ip].get("ttl"))
        NETSCAN["active"] = []
        with ThreadPoolExecutor(max_workers=6) as ex:
            list(ex.map(full, sorted(byip, key=ip_int)))
    except Exception as ex:  # noqa: BLE001
        with LOCK:
            d = load("ipplan.json", {})
            d.setdefault("scans", {})[nid] = {"time": now(), "ips": [], "error": str(ex)}
            save("ipplan.json", d)
    finally:
        NETSCAN["running"] = False


def device_ports(nid, stamp, ip, known=(), nb=None, ttl=None):
    """Ports eines Geraets pruefen (1000 haeufigste + eigene Liste) und sofort in den Scan des Netzes eintragen."""
    NETSCAN.setdefault("active", []).append(ip)
    try:
        try:
            ps, names = full_ports(ip)
        except Exception:  # noqa: BLE001 - dann bleiben die bekannten Ports
            ps, names = [], {}
        ps = sorted(set(ps) | set(known))
        det = os_detail(ip, ps) if ps else ""
        with LOCK:
            d = load("ipplan.json", {})
            sc = (d.get("scans") or {}).get(nid)
            if sc is None or sc.get("time") != stamp:
                return
            if ps:
                sc.setdefault("ports", {})[ip] = ps
            else:
                sc.setdefault("ports", {}).pop(ip, None)
            sc.setdefault("svc", {})[ip] = {str(k): v for k, v in names.items() if k not in SCAN_PORTS}
            og = os_guess(ps, nb, ttl)
            if det:
                og = f"{og} ({det})" if og == "Proxmox VE" and not det.startswith("Proxmox") else det
            if og:
                sc.setdefault("os", {})[ip] = og
            sc.setdefault("full", []).append(ip)
            save("ipplan.json", d)
    finally:
        if ip in NETSCAN.get("active", []):
            NETSCAN["active"].remove(ip)
        NETSCAN["done"] = NETSCAN.get("done", 0) + 1


def device_scan_job(nid, ip):
    """Ports scannen fuer ein einzelnes Geraet (Knopf in der Zeile)."""
    try:
        with LOCK:
            d = load("ipplan.json", {})
            sc = d.setdefault("scans", {}).get(nid)
            if not sc:
                sc = d["scans"][nid] = {"time": now(), "ips": [], "added": 0, "updated": 0, "removed": 0, "ports": {},
                                        "ping": [], "os": {}, "full": [], "svc": {}}
                save("ipplan.json", d)
            stamp = sc["time"]
        NETSCAN.update(stamp=stamp, phase=f"Ports von {ip}")
        found = set()

        def probe(p):
            if tcp_ok(ip, p, 1.5):
                found.add(p)
        with ThreadPoolExecutor(max_workers=12) as ex:
            list(ex.map(probe, SCAN_PORTS))
        device_ports(nid, stamp, ip, found)
    finally:
        NETSCAN["running"] = False


def start_netplan_scan(n):
    if NETSCAN.get("running"):
        return "Es läuft schon ein Scan."
    if ipaddress.ip_network(n["cidr"], strict=False).num_addresses > 4096:
        return "Das Netz ist zu groß für einen Scan (höchstens 4096 Adressen)."
    NETSCAN.update(running=True, net=n["id"], phase="Start", done=0, total=0)
    start(netplan_scan_job, n["id"])
    return ""


@app.get("/netzplan/rechner")
@admin_required
def netplan_calc():
    try:
        net = ipaddress.ip_network(request.args.get("cidr", "").strip(), strict=False)
        if net.version != 4:
            raise ValueError
    except ValueError:
        return {"ok": False}
    i = net_info({"cidr": str(net)})
    return {"ok": True, "cidr": i["cidr"], "total": i["total"], "count": i["count"], "mask": f"{i['mask']} /{i['prefix']}",
            "wildcard": i["wildcard"], "range": f"{i['first']} – {i['last']}", "broadcast": i["broadcast"],
            "big": i["total"] > 4096 or net.prefixlen < 16}


@app.post("/netzplan/ad/test")
@admin_required
def netplan_ad_test():
    """Domaenencontroller und Konto pruefen, ohne etwas zu speichern -> JSON mit Zeilen (ok, text)."""
    f = request.form
    ips = [x for x in dict.fromkeys(re.split(r"[,;\s]+", f.get("ip", ""))) if x][:10]
    user = f.get("ad_user", "").strip()
    old = next((x for x in dns_data()["sources"] if x["id"] == f.get("id")), None)
    pw = f.get("ad_password") or ((old or {}).get("password") if old and old.get("user") == user else "") or \
        (ad_dns_account()[1] if user and user == ad_dns_account()[0] else "")
    lines, good = [], []
    if not ips:
        return {"lines": [[False, "Keine Domänencontroller angegeben."]]}
    for ip in ips:
        if not valid_ip(ip):
            lines.append([False, f"{ip}: keine gültige IP-Adresse"])
            continue
        try:
            dom, dc = ad_rootdse(ip)
            lines.append([True, f"{ip}: erreichbar – {dc or 'Domänencontroller'}, Domain {dom.lower()}"])
            good.append(ip)
        except Exception as ex:  # noqa: BLE001
            lines.append([False, str(ex)])
    if not user:
        lines.append([None, "Kein Konto angegeben – Domain und DNS-Server gehen auch ohne, für alle DNS-Namen je IP wird ein Konto gebraucht."])
    elif not pw:
        lines.append([False, "Passwort fehlt."])
    elif good:
        zs, hid, st = [], {}, {}
        names, err = ad_dns_names(good, user, pw, zs, None, hid, st)
        if names:
            lines.append([True, f"Konto {user}: Anmeldung ok"])
            rights = ad_dns_rights(good, user, pw, st) if st else {}
            for z in sorted(rights or zs, key=lambda x: (x.endswith(".arpa"), x)):
                rt = rights.get(z, {})
                rt["read"] = not hid.get(z)
                txt = " · ".join(("✔ " if rt.get(k) else "✘ ") + lbl for k, lbl in
                                 (("read", "lesen"), ("create", "anlegen"), ("write", "ändern"), ("delete", "löschen")))
                kind = "Reverse-Zone" if z.endswith(".arpa") else "Zone"
                extra = f" – {hid[z]} Einträge nicht lesbar" if hid.get(z) else ""
                lines.append([True if all(rt.get(k) for k in ("read", "create", "write", "delete")) else
                              (None if rt["read"] else False), f"{kind} {z}: {txt}{extra}"])
            lines.append([True, f"DNS-Einträge lesbar: {sum(len(v) for v in names.values())} Namen für {len(names)} Adressen"])
        elif "Anmeldung abgelehnt" in err or "invalidCredentials" in err:
            lines.append([False, f"Konto {user}: Anmeldung abgelehnt – Benutzername (z. B. benutzer@firma.local) oder Passwort falsch."])
        elif "strongerAuth" in err or "confidentiality" in err.lower():
            lines.append([False, f"Konto {user}: der DC verlangt eine verschlüsselte Verbindung (LDAP-Signierung) – StartTLS ging nicht: {err}"])
        else:
            lines.append([True, f"Konto {user}: Anmeldung ok"] if "keine DNS-Einträge" in err else [False, f"Konto {user}: {err}"])
            if "keine DNS-Einträge" in err:
                lines.append([False, "DNS-Einträge nicht lesbar – darf das Konto die DNS-Zonen lesen (DomainDnsZones)?"])
    return {"lines": lines}


def ad_source_run(src):
    """AD-DNS-Quelle abfragen: Domain/DNS-Server fuer die gewaehlten Netze, DCs als Eintraege, alle DNS-Namen.
    Rueckgabe: [(Kategorie, Meldung)]; das Ergebnis steht ausserdem in src["last"]."""
    msgs = []
    ips = [x for x in dict.fromkeys(re.split(r"[,;\s]+", src.get("servers") or "")) if valid_ip(x)]
    found = []
    for ip in ips[:10]:
        try:
            dom, dc = ad_rootdse(ip)
            found.append((ip, dom.lower(), dc))
        except Exception as ex:  # noqa: BLE001
            msgs.append(("err", f"{src['name']}: {ip}: {ex}"))
    if not found:
        src["last"] = {"time": now(), "ok": False, "msg": "kein Domänencontroller erreichbar"}
        return msgs
    want = set(src.get("nets") or [])
    with LOCK:
        d = load("ipplan.json", {})
        sel = [x for x in d.get("nets", []) if x["id"] in want]
        dom = found[0][1]
        dcs = ", ".join(ip for ip, _, _ in found)
        for n in d.get("nets", []):  # Netze, die nicht mehr dazugehoeren, verlieren die Zuordnung
            if n["id"] not in want and n.get("ad_dc") and n.get("ad_dc") in (src.get("servers"), dcs):
                n["ad_dc"] = ""
            if n["id"] not in want:
                dns_drop(n, src["id"])
        for n in sel:  # die Domaenencontroller sind DNS-Server fuer alle gewaehlten Netze
            dns_put(n, src, dns=dcs, domain=dom)
            n["ad_dc"] = dcs
        ents = d.setdefault("entries", [])
        for ip, dm, dc in found:
            e = next((x for x in ents if x["ip"] == ip and x.get("kind") != "alt"), None)
            short = dc.split(".")[0] if dc else ""
            if e:
                e["name"] = e.get("name") or short
                e["func"] = e.get("func") or "Domänencontroller (AD)"
                e["dns"] = e.get("dns") or dc
            elif net_of(ip, d.get("nets", [])):
                ents.append({"id": uuid.uuid4().hex[:10], "ip": ip, "name": short, "mac": "", "mac_fake": False, "dns": dc,
                             "domain": dm, "func": "Domänencontroller (AD)", "kind": "fest", "new_ip": "", "host": "",
                             "note": "aus Active Directory", "changed": now()})
        save("ipplan.json", d)
    extra, ok = "", True
    user, pw = src.get("user") or "", src.get("password") or ""
    if user and pw:
        zs, hid = [], {}
        names, err = ad_dns_names([ip for ip, _, _ in found], user, pw, zs, None, hid)
        if names or zs:
            with LOCK:
                d = load("ipplan.json", {})
                k = apply_dns_names(d, names, src=src["id"], nids=set(want))
                for x in d.get("nets", []):
                    if x["id"] in want and zs:
                        x["zones"], x["zones_hidden"] = sorted(zs), hid
                save("ipplan.json", d)
            for z, cnt in hid.items():
                msgs.append(("err", f"Weitere Domain {z} gefunden, aber {cnt} Einträge darf das Konto {user} nicht lesen – "
                                    "bitte die Zugriffsrechte auf die Zone prüfen."))
            extra = (f" DNS: Zonen {', '.join(sorted(zs))}; {sum(len(v) for v in names.values())} Namen für {len(names)} Adressen "
                     f"gelesen, {k} Einträge ergänzt.")
        else:
            ok = False
            msgs.append(("err", f"{src['name']}: DNS-Einträge aus dem AD: {err}"))
    doms = sorted({dm for _, dm, _ in found})
    msgs.append(("ok", f"{src['name']}: Domain {', '.join(doms)}, Domänencontroller "
                       + ", ".join(f"{dc or ip} ({ip})" for ip, _, dc in found) + f" – für {len(sel)} Netz(e): "
                       + ", ".join(x["name"] or x["cidr"] for x in sel) + "." + extra))
    src["last"] = {"time": now(), "ok": ok and len(found) == len(ips),
                   "msg": f"Domain {', '.join(doms)}" + (extra.replace(" DNS: ", " · ") if extra else "")}
    return msgs


def dns_source_save_last(src):
    with LOCK:
        d = dns_data()
        for x in d["sources"]:
            if x["id"] == src["id"]:
                x["last"] = src.get("last")
        save("dns.json", d, 0o600)


def dns_sources_run(only=None):
    """DNS-Quellen abfragen: AD direkt, Firewall/Router ueber den DHCP-Abgleich."""
    msgs, fw = [], False
    for x in dns_data()["sources"]:
        if not x.get("enabled", True) or (only and x["id"] != only):
            continue
        if x["type"] == "ad":
            msgs += ad_source_run(x)
            dns_source_save_last(x)
        else:
            fw = True
    if fw and not DHCP_STATE.get("running"):
        DHCP_STATE["running"] = True
        start(dhcp_sync_job)
        msgs.append(("ok", "Firewall / Router: Abgleich läuft – DNS-Server und Domain stehen gleich im Netzplan."))
    return msgs


@app.route("/netzplan/dns-quellen", methods=["GET", "POST"])
@admin_required
def dns_sources():
    f = request.form
    if request.method == "POST":
        act = f.get("act")
        if act == "sync":
            for cat, m in dns_sources_run():
                flash(m, cat)
            return redirect(url_for("dns_sources"))
        with LOCK:
            d = dns_data()
            old = next((x for x in d["sources"] if x["id"] == f.get("id")), None)
            if act == "delete":
                if old:
                    d["sources"].remove(old)
                    save("dns.json", d, 0o600)
                if old:
                    p = load("ipplan.json", {})
                    for n in p.get("nets", []):
                        if old["type"] == "ad" and n["id"] in (old.get("nets") or []) and n.get("ad_dc"):
                            n["ad_dc"] = ""
                        dns_drop(n, old["id"])
                    save("ipplan.json", p)
                if old:
                    flash(f"DNS-Quelle {old['name']} gelöscht (die eingetragenen Namen bleiben im Netzplan).", "ok")
                return redirect(url_for("dns_sources"))
            typ = f.get("type") if f.get("type") in DNS_TYPES else "ad"
            known = {n["id"] for n in ipplan()["nets"]}
            ips = [x for x in dict.fromkeys(re.split(r"[,;\s]+", f.get("ip", ""))) if x]
            user = f.get("ad_user", "").strip()[:120]
            src = {"id": (old or {}).get("id") or uuid.uuid4().hex[:8], "type": typ,
                   "name": clean(f.get("name"), 60) or ("Active Directory" if typ == "ad" else "Firewall / Router"),
                   "servers": ", ".join(ips) if typ == "ad" else "", "user": user if typ == "ad" else "",
                   "password": (f.get("ad_password") or ((old or {}).get("password") if (old or {}).get("user") == user else ""))
                   if typ == "ad" else "",
                   "dhcp": f.get("dhcp", "") if typ == "fw" else "", "enabled": bool(f.get("enabled")),
                   "nets": [x for x in f.getlist("nets") if x in known], "last": (old or {}).get("last")}
            err = None
            bad = [x for x in ips if not valid_ip(x)]
            if typ == "ad" and (not ips or bad):
                err = "Bitte die IP-Adressen der Domänencontroller angeben, mehrere mit Komma" + \
                      (f" (ungültig: {', '.join(bad)})" if bad else "") + "."
            elif typ == "ad" and not known:
                err = ("Im Netzplan gibt es noch keine Netze. Zuerst im Netzplan Netze anlegen oder von den DHCP-Quellen "
                       "übernehmen, dann hier auswählen, für welche das Active Directory gilt.")
            elif typ == "ad" and not src["nets"]:
                err = "Bitte die Netze wählen, für die das Active Directory gilt."
            elif typ == "fw" and not any(x["id"] == src["dhcp"] for x in dhcp_data()["sources"]):
                err = "Bitte die Firewall bzw. den Router wählen (angebunden unter DHCP-Quellen)."
            if err:  # Formular mit den Eingaben wieder zeigen, statt sie zu verwerfen
                flash(err, "err")
                return dns_sources_page(dict(src, id=(old or {}).get("id", ""), password=src["password"] or (old or {}).get("password", "")))
            if old:
                d["sources"][d["sources"].index(old)] = src
            else:
                d["sources"].append(src)
            save("dns.json", d, 0o600)
        flash(f"DNS-Quelle {src['name']} gespeichert.", "ok")
        if src["enabled"]:
            for cat, m in dns_sources_run(src["id"]):
                flash(m, cat)
        return redirect(url_for("dns_sources"))
    eid = request.args.get("edit")
    edit = next((x for x in dns_data()["sources"] if x["id"] == eid), None) or \
        ({"type": request.args.get("typ") if request.args.get("typ") in DNS_TYPES else "ad", "enabled": True} if eid else None)
    return dns_sources_page(edit)


def dns_sources_page(edit):
    hide = lambda x: {k: v for k, v in x.items() if k != "password"} | {"has_pw": bool(x.get("password"))}  # noqa: E731
    dh = dhcp_data()["sources"]
    return render_template("dnssrc.html", srcs=[hide(x) for x in dns_data()["sources"]], edit=hide(edit) if edit else None,
                           types=DNS_TYPES, hints=DNS_HINTS, dhcps=[{k: v for k, v in x.items() if k != "password"} for x in dh], dhcpnames={x["id"]: x["name"] for x in dh},
                           nets=nets_with_sources())


@app.post("/netzplan/scan")
@admin_required
def netplan_scan():
    n = next((x for x in ipplan()["nets"] if x["id"] == request.form.get("netz")), None)
    if not n:
        abort(404)
    err = start_netplan_scan(n)
    if err:
        flash(err, "err")
    return redirect(url_for("netplan", netz=n["id"]))


@app.post("/netzplan/portscan")
@admin_required
def netplan_portscan():
    ip = request.form.get("ip", "")
    n = net_of(ip, ipplan()["nets"]) if valid_ip(ip) else None
    if not n:
        return {"error": "IP liegt in keinem Netz des Netzplans."}, 400
    with LOCK:
        if NETSCAN.get("running"):
            return {"error": "Es läuft schon ein Scan – bitte warten, bis er fertig ist."}, 409
        NETSCAN.update(running=True, net=n["id"], phase=f"Ports von {ip}", done=0, total=1, active=[], stamp=None)
    start(device_scan_job, n["id"], ip)
    return {"ok": True, "net": n["id"]}


@app.get("/netzplan/scan/status")
@admin_required
def netplan_scan_status():
    out = {k: NETSCAN.get(k) for k in ("running", "net", "phase", "done", "total", "stamp", "active")}
    since = request.args.get("seit", type=int, default=0)  # fertige Geraete ab dieser Nummer mitliefern
    sc = (ipplan()["scans"] or {}).get(NETSCAN.get("net") or "") or {}
    if sc.get("time") == NETSCAN.get("stamp"):
        done = (sc.get("full") or [])[since:]
        out["n"] = since + len(done)
        out["devs"] = {ip: {"ports": [[p, SCAN_PORTS.get(p) or (sc.get("svc") or {}).get(ip, {}).get(str(p), "")]
                                      for p in (sc.get("ports") or {}).get(ip, [])],
                            "os": (sc.get("os") or {}).get(ip, "")} for ip in done}
    return out


# ---------------------------------------------------------------- DHCP-Quellen
# dhcp.json (0600): {"sources": [{"id","name","type","host","port","user","password","tls_verify","https","machine",
#                                 "enabled","last": {"time","ok","msg","pools","static","dynamic"}}]}
# Jede Quelle liefert Pools und Leases; der Abgleich traegt sie in den Netzplan ein: Reservierungen = "DHCP-Reservierung",
# vergebene dynamische Adressen = "DHCP dynamisch". Was eine Quelle nicht mehr meldet, verschwindet wieder (nur Auto-Eintraege).
DHCP_TYPES = {
    "sophos": "Sophos Firewall (XG / XGS, SFOS) – XML-API",
    "opnsense": "OPNsense – API (Key / Secret)",
    "mikrotik": "MikroTik RouterOS 7 – REST-API",
    "fritzbox": "FRITZ!Box – TR-064",
    "machine": "Server / Firewall aus der Maschinenliste (SSH oder WinRM)",
}
SOPHOS_API_MENU = "Verwaltung → API-Zugriff (Administration → API access), bei älteren Versionen unter Sicherung & Firmware → API"

DHCP_HINTS = {
    "sophos": "Auf der Sophos den API-Zugriff einschalten und die IP-Adresse von Ansible-UI erlauben – ab SFOS 22 unter "
              f"{SOPHOS_API_MENU}. Benutzer mit Admin-Profil; Port = Admin-Konsole (meist 4444). Liefert Pools und "
              "statische Zuordnungen – die gerade vergebenen dynamischen Adressen gibt die API nicht heraus, die zeigt der Netzscan.",
    "opnsense": "System → Zugang → Benutzer → API-Schlüssel erzeugen (Key = Benutzer, Secret = Passwort). Unterstützt ISC-DHCP und Kea.",
    "mikrotik": "RouterOS ab 7.1 mit aktiviertem www-ssl-Dienst (IP → Services). Ein Benutzer mit Leserechten genügt.",
    "fritzbox": "Heimnetz → Netzwerk → Netzwerkeinstellungen: „Zugriff für Anwendungen zulassen“. Benutzer mit FRITZ!Box-Einstellungsrecht.",
    "machine": "Die Maschine mit ihrem Zugangsprofil (sudo/su für Linux) – gelesen werden ISC dhcpd, dnsmasq, Kea "
               "(Linux, Sophos UTM, pfSense, OPNsense, OpenWrt, Pi-hole) bzw. der Windows-DHCP-Server (WinRM).",
}
DHCP_STATE = {"running": False}


class DhcpError(Exception):
    pass


def dhcp_data():
    d = load("dhcp.json", {})
    d.setdefault("sources", [])
    return d


DNS_TYPES = {
    "ad": "Active Directory – Domänencontroller",
    "fw": "Firewall / Router – aus den DHCP-Einstellungen",
}
DNS_HINTS = {
    "ad": "Die Domänencontroller liefern DNS-Server und Domain. Mit einem Konto (zum Lesen genügt ein normaler Domänenbenutzer) "
          "werden zusätzlich alle DNS-Einträge gelesen – so erscheinen alle Namen je IP. Damit Änderungen im Netzplan ins DNS "
          "geschrieben werden können, braucht das Konto auf die Zonen zusätzlich Anlegen/Ändern/Löschen – der Test zeigt, was es darf.",
    "fw": "DNS-Server und Domain kommen aus den DHCP-Einstellungen der Firewall bzw. des Routers. Sie werden bei jedem "
          "DHCP-Abgleich übernommen – nur für die hier gewählten Netze.",
}


# dns.json (0600): {"sources": [{id, name, type: ad|fw, servers, user, password, dhcp, nets, enabled, last}]}
def dns_data():
    d = load("dns.json", None)
    if d is None:  # erstmalig: bisherige Angaben (ad_dc der Netze, AD-Konto, DHCP-Quellen) als DNS-Quellen uebernehmen
        d = {"sources": []}
        a = dir_conf()["ad"]
        grp = {}
        for n in load("ipplan.json", {}).get("nets", []):
            if n.get("ad_dc"):
                grp.setdefault(n["ad_dc"], []).append(n["id"])
        for dc, ids in grp.items():
            d["sources"].append({"id": uuid.uuid4().hex[:8], "name": "Active Directory", "type": "ad", "servers": dc,
                                 "user": a.get("bind_user") or "", "password": a.get("bind_password") or "",
                                 "nets": ids, "enabled": True, "last": None})
        for x in dhcp_data()["sources"]:
            d["sources"].append({"id": uuid.uuid4().hex[:8], "name": x["name"], "type": "fw", "dhcp": x["id"],
                                 "nets": list(x.get("nets") or []), "enabled": True, "last": None})
        save("dns.json", d, 0o600)
    d.setdefault("sources", [])
    return d


def http_req(url, data=None, headers=None, verify=False, basic=None, digest=None, timeout=25):
    import urllib.error
    import urllib.request
    ctx = ssl.create_default_context()
    if not verify:
        ctx.check_hostname, ctx.verify_mode = False, ssl.CERT_NONE
    handlers = [urllib.request.HTTPSHandler(context=ctx)]
    if digest:
        pm = urllib.request.HTTPPasswordMgrWithDefaultRealm()
        pm.add_password(None, "/".join(url.split("/", 3)[:3]), *digest)
        handlers.append(urllib.request.HTTPDigestAuthHandler(pm))
    req = urllib.request.Request(url, data=data, headers=headers or {})
    if basic:
        req.add_header("Authorization", "Basic " + base64.b64encode(f"{basic[0]}:{basic[1]}".encode()).decode())
    try:
        with urllib.request.build_opener(*handlers).open(req, timeout=timeout) as r:
            return r.read().decode("utf-8", "replace")
    except urllib.error.HTTPError as ex:
        raise DhcpError(f"HTTP {ex.code} {ex.reason}" + (" – Benutzer/Passwort bzw. Key/Secret falsch?" if ex.code in (401, 403) else ""))
    except ssl.SSLError as ex:
        raise DhcpError(f"TLS-Fehler: {ex} – „Zertifikat prüfen“ ausschalten bei selbst signiertem Zertifikat?")
    except (urllib.error.URLError, OSError) as ex:
        why = str(getattr(ex, "reason", ex))
        raise DhcpError(f"Keine Verbindung zu {url.split('/')[2]}: {why}" + (
            " – selbst signiertes Zertifikat: „Zertifikat prüfen“ ausschalten." if "CERTIFICATE" in why else ""))


def lease(ip, mac="", name="", kind="dynamic"):
    """Einheitlicher Eintrag: kind static = Reservierung, dynamic = vergeben aus dem Pool, manual = am Geraet fest eingestellt."""
    return {"ip": ip, "mac": norm_mac(mac), "name": clean(name, 80).strip('"'), "kind": kind}


def ip_range(a, b):
    a, b = a.strip(), b.strip()
    return [a, b] if valid_ip(a) and valid_ip(b) and ip_int(a) <= ip_int(b) else None


SOPHOS_MSGS = [
    ("not allowed from the requester ip", "Die Firewall lässt API-Zugriffe von der IP-Adresse von Ansible-UI nicht zu. "
     f"Die IP-Adresse des Docker-Hosts von Ansible-UI bei den erlaubten Adressen eintragen – ab SFOS 22 unter {SOPHOS_API_MENU}."),
    ("authentication fail", "Anmeldung fehlgeschlagen – Benutzer oder Passwort stimmen nicht. "
     "Für die API braucht es ein Administratorkonto der Sophos."),
    ("api access is disabled", f"Der API-Zugriff ist in der Sophos ausgeschaltet. Einschalten – ab SFOS 22 unter {SOPHOS_API_MENU}."),
    ("api is not enabled", f"Der API-Zugriff ist in der Sophos ausgeschaltet. Einschalten – ab SFOS 22 unter {SOPHOS_API_MENU}."),
    ("account is locked", "Das Konto ist in der Sophos gesperrt (zu viele Fehlversuche). Kurz warten oder in der Sophos entsperren."),
]


def sophos_msg(why):
    """Fehlermeldung der Sophos-API auf Deutsch; Unbekanntes mit Originaltext und allgemeinem Hinweis."""
    low = why.lower()
    for key, de in SOPHOS_MSGS:
        if key in low:
            return f"Sophos: {de}"
    return (f"Sophos meldet: „{why}“. Prüfen: API-Zugriff eingeschaltet und die IP-Adresse von Ansible-UI erlaubt "
            f"(ab SFOS 22 unter {SOPHOS_API_MENU}); Benutzer und Passwort stimmen.")


# ---- Sophos: dynamische Leases per SSH (Schluessel nur fuer die Sophos, Konto admin; liest nur Dateien)
SOPHOS_KEY = "ssh/sophos_rsa"  # SFOS nimmt keine ED25519-Schlüssel an
SOPHOS_SSH_MENU = ("Verwaltung → Gerätezugriff (Administration → Device access): „Authentifizierung mit öffentlichem Schlüssel "
                   "für admin“ (Public key authentication for admin) → Schlüssel hinzufügen")


def own_lan_ip():
    """IP, mit der Ansible-UI ins Netz geht (nur Anzeige; unter Docker-NAT die Container-IP)."""
    try:
        with socket.socket(socket.AF_INET, socket.SOCK_DGRAM) as sk:
            sk.connect(("192.0.2.1", 9))
            ip = sk.getsockname()[0]
        return "" if ip.startswith("172.17.") else ip  # Docker-Standardnetz: nicht die echte Adresse
    except OSError:
        return ""


def sophos_pubkey():
    """Eigener Schluessel nur fuer die Sophos-Firewalls (getrennt vom Ansible-Schluessel); wird beim ersten Mal erzeugt."""
    k = p(SOPHOS_KEY)
    if not os.path.exists(k):
        os.makedirs(p("ssh"), mode=0o700, exist_ok=True)
        subprocess.run(["ssh-keygen", "-q", "-t", "rsa", "-b", "4096", "-N", "", "-C", "ansible-ui-sophos", "-f", k], check=True,
                       capture_output=True)
        os.chmod(k, 0o600)
    with open(k + ".pub") as f:
        return f.read().strip()


def sophos_ssh(host, port, cmd, t=120):
    """Ueber das Konsolenmenue der Sophos (Device Management → Advanced Shell) einen Lese-Befehl ausfuehren.
    Die Menuepunkte werden per Text gesucht - fehlt einer, wird abgebrochen (nie eine Nummer blind waehlen)."""
    import pty
    import select
    sophos_pubkey()
    mfd, sfd = pty.openpty()
    pr = subprocess.Popen(["ssh", "-tt", "-i", p(SOPHOS_KEY), "-o", "BatchMode=yes", "-o", "IdentitiesOnly=yes",
                           "-o", "StrictHostKeyChecking=accept-new", "-o", "UserKnownHostsFile=" + p("ssh", "known_hosts_sophos"),
                           "-o", "ConnectTimeout=10", "-p", str(port or 22), f"admin@{host}"],
                          stdin=sfd, stdout=sfd, stderr=sfd, close_fds=True)
    os.close(sfd)
    buf = [bytearray()]

    def until(pat, secs, marker=None):
        """Warten, bis pat im Empfangenen steht. Mit marker wird nur gesucht, wenn marker gerade angekommen ist -
        sonst wuerde eine MB-grosse Lease-Datei nach jedem kleinen Stueck komplett neu durchsucht (viel zu langsam)."""
        end = time.time() + secs
        check = True
        while time.time() < end:
            if check:
                m = re.search(pat, buf[0], re.S)
                if m:
                    return m
            r = select.select([mfd], [], [], 0.5)[0]
            if r:
                try:
                    ch = os.read(mfd, 1 << 20)
                except OSError:
                    ch = b""
                if not ch:
                    break
                buf[0] += ch
                check = marker is None or marker in buf[0][-(len(ch) + len(marker)):]
            elif pr.poll() is not None:
                break
        return re.search(pat, buf[0], re.S)

    def send(x):
        os.write(mfd, x.encode() + b"\r")

    def txt():
        return re.sub(r"\x1b\[[0-9;?]*[A-Za-z]", "", buf[0].decode("utf-8", "replace"))
    try:
        if not until(rb"Select Menu Number", 25):
            out = txt()
            if "Permission denied" in out or "publickey" in out:
                raise DhcpError(f"Die Sophos lehnt den SSH-Schlüssel ab – öffentlichen Schlüssel unter {SOPHOS_SSH_MENU} eintragen.")
            if "refused" in out or "timed out" in out or "No route" in out or "Could not resolve" in out:
                raise DhcpError("SSH auf der Sophos nicht erreichbar – unter Verwaltung → Gerätezugriff SSH nur für die IP von "
                                "Ansible-UI erlauben (Ausnahmeliste für lokale Dienste / Local service ACL exception).")
            raise DhcpError("Kein Sophos-Konsolenmenü nach der Anmeldung: " + (out.strip().splitlines() or ["keine Antwort"])[-1][:160])
        m = re.search(r"(\d+)\.\s*Device Management", txt())
        if not m:
            raise DhcpError("Sophos-Konsolenmenü unbekannt („Device Management“ fehlt) – abgebrochen, nichts ausgeführt.")
        buf[0] = bytearray()
        send(m[1])
        if not until(rb"Advanced Shell.*Select Menu Number", 15):
            raise DhcpError("Sophos-Konsolenmenü unbekannt („Advanced Shell“ fehlt) – abgebrochen, nichts ausgeführt.")
        m = re.search(r"(\d+)\.\s*Advanced Shell", txt())
        buf[0] = bytearray()
        send(m[1])
        until(rb"[#$>] ?$", 10)
        buf[0] = bytearray()
        one = cmd.replace("\\\n", " ").replace("\n", " ")
        send(f"echo ANSIUI_BEGIN; {one}; echo ANSIUI_END")
        t0 = time.time()
        m = until(rb"\nANSIUI_BEGIN\r?\n(?:(.*?)\r?\n)?ANSIUI_END", t, marker=b"ANSIUI_END")  # auch leere Ausgabe (BEGIN direkt vor END)
        if not m:
            got = len(buf[0]) // 1024
            raise DhcpError(f"Die Sophos-Shell hat nicht geantwortet (Zeitüberschreitung nach {int(time.time() - t0)} s, "
                            f"{got} KB empfangen" + (" – die Ausgabe kam an, aber ohne Ende-Markierung)." if got > 2 else ")."))
        send("exit")
        return (m[1] or b"").decode("utf-8", "replace").replace("\r\n", "\n")
    finally:
        pr.kill()
        os.close(mfd)


def sophos_ssh_leases(s):
    """Dynamische Leases der Sophos per SSH (ISC dhcpd / Kea) - nur die dynamischen, Reservierungen liefert die API."""
    out = sophos_ssh(s["host"], s.get("ssh_port") or 22, LEASE_CMD)
    if "##FILE " not in out:
        raise DhcpError("Keine Lease-Datei auf der Firewall gefunden.")
    r = parse_lease_files(out)
    return [x for x in r["leases"] if x.get("kind") == "dynamic"]


def dhcp_sophos(s):
    from xml.sax.saxutils import escape
    import xml.etree.ElementTree as ET
    xml = (f"<Request><Login><Username>{escape(s.get('user', ''))}</Username><Password>{escape(s.get('password', ''))}"
           "</Password></Login><Get><DHCPServer></DHCPServer></Get></Request>")
    txt = http_req(f"https://{s['host']}:{s.get('port') or 4444}/webconsole/APIController",
                   data=urllib.parse.urlencode({"reqxml": xml}).encode(),
                   headers={"Content-Type": "application/x-www-form-urlencoded"}, verify=s.get("tls_verify"))
    try:
        root = ET.fromstring(txt)
    except ET.ParseError:
        raise DhcpError("Antwort ist kein XML – ist das die Admin-Konsole einer Sophos Firewall (Port meist 4444)?")
    st = root.findtext("Login/status") or ""
    if "success" not in st.lower():
        why = (st or root.findtext(".//Status") or txt[:200]).strip().rstrip(".")
        raise DhcpError(sophos_msg(why))
    pools, leases, opts = [], [], []
    ifip = {}  # Schnittstelle (Name und Port, z. B. "Port2.40") -> (IP, Maske, VLAN-ID, Name)
    try:
        xr = ET.fromstring(http_req(f"https://{s['host']}:{s.get('port') or 4444}/webconsole/APIController",
                                    data=urllib.parse.urlencode({"reqxml": xml.replace("<DHCPServer></DHCPServer>", "<Interface></Interface><VLAN></VLAN>")}).encode(),
                                    headers={"Content-Type": "application/x-www-form-urlencoded"}, verify=s.get("tls_verify")))
        for it in list(xr.iter("Interface")) + list(xr.iter("VLAN")):
            ipa = (it.findtext("IPAddress") or it.findtext("IPv4Address") or "").strip()
            if valid_ip(ipa):
                v = (ipa, (it.findtext("Netmask") or "").strip(), (it.findtext("VLANID") or "").strip(), (it.findtext("Name") or "").strip())
                for k in (it.findtext("Name"), it.findtext("Hardware")):
                    if k:
                        ifip[k.strip()] = v
    except Exception:  # noqa: BLE001 - nur Zusatzinfo
        pass
    for srv in root.iter("DHCPServer"):
        rs = []
        for ip in srv.findall("IPLease/IP"):
            r = ip_range(*(ip.text or "").split("-", 1)) if "-" in (ip.text or "") else None
            if r:
                pools.append(r)
                rs.append(r)
        iface = (srv.findtext("Interface") or "").strip()
        ii = ifip.get(iface, ("", "", "", ""))
        gw = (srv.findtext("Gateway") or "").strip()
        if (srv.findtext("UseInterfaceIPasGateway") or "").lower().startswith("useinterface") and valid_ip(ii[0]) or not valid_ip(gw):
            gw = ii[0] or gw
        dns = [x.strip() for x in (srv.findtext("PrimaryDNSServer"), srv.findtext("SecondaryDNSServer")) if valid_ip((x or "").strip())]
        cidr = ""
        mask, base = (srv.findtext("SubnetMask") or ii[1] or "").strip(), gw if valid_ip(gw) else (rs[0][0] if rs else "")
        if mask and base:
            try:
                cidr = str(ipaddress.ip_network(f"{base}/{mask}", strict=False))
            except ValueError:
                pass
        vlan = ii[2] or (iface.rsplit(".", 1)[1] if re.match(r"^\S+\.\d+$", iface) else "")
        opts.append({"ref": (rs[0][0] if rs else gw), "gateway": gw if valid_ip(gw) else "", "dns": dns,
                     "domain": (srv.findtext("DomainName") or "").strip(), "cidr": cidr, "vlan": vlan,
                     "name": (srv.findtext("Name") or ii[3] or "").strip()})
        for le in srv.findall("StaticLease/Lease"):
            if valid_ip(le.findtext("IPAddress")):
                leases.append(lease(le.findtext("IPAddress").strip(), le.findtext("MACAddress") or "", le.findtext("HostName") or "", "static"))
    note = "dynamische Leases liefert die Sophos-API nicht – die zeigt der Netzscan (oder „Leases per SSH lesen“ einschalten)"
    ssh_ok = None
    if s.get("ssh"):
        try:
            have = {x["ip"] for x in leases}
            dyn = [x for x in sophos_ssh_leases(s) if x["ip"] not in have]
            leases += dyn
            note = f"{len(dyn)} dynamische Leases mit Gerätenamen per SSH gelesen"
            ssh_ok = True
        except DhcpError as e:
            note, ssh_ok = f"SSH: {e}", False
        except Exception as e:  # noqa: BLE001
            note, ssh_ok = f"SSH: {e}", False
    return {"pools": pools, "leases": leases, "opts": opts, "note": note, "ssh_ok": ssh_ok}


def dhcp_opnsense(s):
    base, auth = f"https://{s['host']}:{s.get('port') or 443}", (s.get("user", ""), s.get("password", ""))
    body, hdr = json.dumps({"current": 1, "rowCount": -1, "searchPhrase": ""}).encode(), {"Content-Type": "application/json"}

    def rows(path):
        try:
            return json.loads(http_req(base + path, data=body, headers=hdr, verify=s.get("tls_verify"), basic=auth)).get("rows") or []
        except (DhcpError, ValueError, AttributeError) as ex:
            if any(k in str(ex) for k in ("HTTP 401", "HTTP 403", "Keine Verbindung", "TLS")):
                raise
            return None
    pools, leases, used = [], [], []
    isc = rows("/api/dhcpv4/leases/searchLease")
    if isc is not None:
        used.append("ISC-DHCP")
        for r in isc:
            if valid_ip(r.get("address")) and (r.get("type") == "static" or r.get("state", "active") == "active"):
                leases.append(lease(r["address"], r.get("mac", ""), r.get("hostname", ""), "static" if r.get("type") == "static" else "dynamic"))
    kea = rows("/api/kea/leases4/search")
    if kea is not None:
        used.append("Kea")
        for r in kea:
            if valid_ip(r.get("address")):
                leases.append(lease(r["address"], r.get("hwaddr", ""), r.get("hostname", ""), "dynamic"))
        for r in rows("/api/kea/dhcpv4/searchReservation") or []:
            if valid_ip(r.get("ip_address")):
                leases.append(lease(r["ip_address"], r.get("hw_address", ""), r.get("hostname", ""), "static"))
        for r in rows("/api/kea/dhcpv4/searchSubnet") or []:
            for a, b in re.findall(r"([\d.]+)\s*-\s*([\d.]+)", str(r.get("pools", ""))):
                if ip_range(a, b):
                    pools.append(ip_range(a, b))
    if not used:
        raise DhcpError("OPNsense: keine DHCP-API gefunden (weder ISC-DHCP noch Kea).")
    return {"pools": pools, "leases": leases, "note": " + ".join(used)}


def dhcp_mikrotik(s):
    scheme = "https" if s.get("https", True) else "http"
    base = f"{scheme}://{s['host']}" + (f":{s['port']}" if s.get("port") else "")
    auth = (s.get("user", ""), s.get("password", ""))
    try:
        ls = json.loads(http_req(base + "/rest/ip/dhcp-server/lease", verify=s.get("tls_verify"), basic=auth))
        pl = json.loads(http_req(base + "/rest/ip/pool", verify=s.get("tls_verify"), basic=auth))
    except ValueError:
        raise DhcpError("MikroTik: Antwort ist kein JSON – REST-API (RouterOS 7, www-ssl) aktiv?")
    leases = [lease(r["address"], r.get("mac-address", ""), r.get("host-name") or r.get("comment", ""),
                    "dynamic" if str(r.get("dynamic")) == "true" else "static")
              for r in ls if valid_ip(r.get("address"))]
    pools = [ip_range(*x.split("-", 1)) for p in pl for x in str(p.get("ranges", "")).split(",") if "-" in x]
    opts = []
    try:
        for nw in json.loads(http_req(base + "/rest/ip/dhcp-server/network", verify=s.get("tls_verify"), basic=auth)):
            ref = str(nw.get("address", "")).split("/")[0]
            opts.append({"ref": ref, "cidr": str(nw.get("address", "")) if "/" in str(nw.get("address", "")) else "",
                         "name": nw.get("comment", ""), "gateway": nw.get("gateway", ""), "domain": nw.get("domain", ""),
                         "dns": [x for x in str(nw.get("dns-server", "")).split(",") if valid_ip(x)]})
    except (DhcpError, ValueError):
        pass
    return {"pools": [x for x in pools if x], "leases": leases, "opts": opts}


def dhcp_fritzbox(s):
    from xml.sax.saxutils import escape
    import xml.etree.ElementTree as ET
    base = f"http://{s['host']}:{s.get('port') or 49000}"
    dig = (s.get("user", ""), s.get("password", ""))

    def soap(path, svc, action, args=None):
        body = ('<?xml version="1.0" encoding="utf-8"?><s:Envelope xmlns:s="http://schemas.xmlsoap.org/soap/envelope/" '
                's:encodingStyle="http://schemas.xmlsoap.org/soap/encoding/"><s:Body>'
                f'<u:{action} xmlns:u="{svc}">' + "".join(f"<{k}>{escape(str(v))}</{k}>" for k, v in (args or {}).items())
                + f"</u:{action}></s:Body></s:Envelope>")
        txt = http_req(base + path, data=body.encode(), digest=dig, headers={
            "Content-Type": 'text/xml; charset="utf-8"', "SoapAction": f"{svc}#{action}"})
        return {el.tag.split("}")[-1]: (el.text or "") for el in ET.fromstring(txt).iter()}
    hs = "urn:dslforum-org:service:Hosts:1"
    n = int(soap("/upnp/control/hosts", hs, "GetHostNumberOfEntries").get("NewHostNumberOfEntries") or 0)
    leases = []
    for i in range(min(n, 1000)):
        r = soap("/upnp/control/hosts", hs, "GetGenericHostEntry", {"NewIndex": i})
        if not valid_ip(r.get("NewIPAddress")):
            continue
        src = (r.get("NewAddressSource") or "").lower()
        if src == "dhcp" and r.get("NewActive") != "1":
            continue  # nur bekanntes, gerade nicht verbundenes Geraet
        leases.append(lease(r["NewIPAddress"], r.get("NewMACAddress", ""), r.get("NewHostName", ""),
                            "dynamic" if src == "dhcp" else "manual"))
    pools = []
    try:
        info = soap("/upnp/control/lanhostconfigmgm", "urn:dslforum-org:service:LANHostConfigManagement:1", "GetInfo")
        if ip_range(info.get("NewMinAddress", ""), info.get("NewMaxAddress", "")):
            pools.append(ip_range(info["NewMinAddress"], info["NewMaxAddress"]))
            opts = [{"ref": info["NewMinAddress"], "gateway": (info.get("NewIPRouters") or "").split(",")[0].strip(),
                     "dns": [x.strip() for x in (info.get("NewDNSServers") or "").split(",") if valid_ip(x.strip())],
                     "domain": info.get("NewDomainName") or ""}]
    except DhcpError:
        pass
    return {"pools": pools, "leases": leases, "opts": locals().get("opts", [])}


# Lease-/Konfigurationsdateien, die per SSH gelesen werden (erste Treffer; sonst Suche in /var und /etc)
LEASE_CMD = r"""F=0; for f in /tmp/dhcpv4/dhcpd.leases /var/lib/dhcp/dhcpd.leases /var/lib/dhcpd/dhcpd.leases /var/db/dhcpd.leases /var/dhcpd/var/db/dhcpd.leases \
 /var/lib/misc/dnsmasq.leases /tmp/dhcp.leases /etc/pihole/dhcp.leases /var/lib/kea/kea-leases4.csv /var/db/kea/dhcp4.leases \
 /var/lib/kea/dhcp4.leases /etc/dhcp/dhcpd.conf /etc/dhcpd.conf /var/dhcpd/etc/dhcpd.conf /etc/dnsmasq.conf /etc/dnsmasq.d/*.conf \
 /etc/config/dhcp /etc/kea/kea-dhcp4.conf /usr/local/etc/kea/kea-dhcp4.conf /cfs/system/dhcp/dhcpd.conf; do [ -r "$f" ] && { echo "##FILE $f"; tail -c 3000000 "$f"; F=1; }; done; \
 [ $F = 0 ] && for f in $(find /var /etc /tmp /cfs -maxdepth 7 \( -name 'dhcpd*.leases' -o -name 'dhcpd*.conf' \) 2>/dev/null | head -6); do \
 echo "##FILE $f"; tail -c 3000000 "$f"; done; true"""
WIN_DHCP_PS = ("$s=@(Get-DhcpServerv4Scope); $l=@($s|%{Get-DhcpServerv4Lease -ScopeId $_.ScopeId}); "
               "$g=@{}; Get-DhcpServerv4OptionValue -ErrorAction SilentlyContinue|%{$g[[int]$_.OptionId]=@($_.Value)}; "
               "[pscustomobject]@{scopes=@($s|%{$o=@{}+$g; Get-DhcpServerv4OptionValue -ScopeId $_.ScopeId -ErrorAction SilentlyContinue|%{$o[[int]$_.OptionId]=@($_.Value)}; "
               "@{a=$_.StartRange.IPAddressToString;b=$_.EndRange.IPAddressToString;gw=@($o[3])[0];dns=@($o[6]);dom=@($o[15])[0]}});"
               "leases=@($l|%{@{ip=$_.IPAddress.IPAddressToString;mac=$_.ClientId;name=$_.HostName;st=[string]$_.AddressState}})}"
               "|ConvertTo-Json -Depth 4 -Compress")


def parse_lease_files(txt):
    """Ausgabe von LEASE_CMD auswerten (ISC dhcpd, dnsmasq, OpenWrt, Kea)."""
    pools, dyn, stat, opts = [], {}, {}, []
    for m in re.finditer(r"##FILE (\S+)\n(.*?)(?=\n##FILE |\Z)", txt, re.S):
        path, body = m[1], m[2]
        if re.search(r"^lease\s+[\d.]+\s*\{", body, re.M):  # ISC dhcpd.leases (spaetere Bloecke gelten)
            for b in re.finditer(r"^lease\s+([\d.]+)\s*\{(.*?)^\}", body, re.S | re.M):
                st = re.search(r"^\s*binding state (\w+);", b[2], re.M)
                if st and st[1] != "active":
                    dyn.pop(b[1], None)
                    continue
                mac = re.search(r"hardware ethernet ([0-9a-fA-F:]+);", b[2])
                nm = re.search(r'client-hostname "([^"]*)";', b[2])
                dyn[b[1]] = lease(b[1], mac[1] if mac else "", nm[1] if nm else "")
        elif path.endswith(".csv"):  # Kea memfile
            head = []
            for line in body.splitlines():
                c = line.split(",")
                if c and c[0] == "address":
                    head = c
                elif head and len(c) >= len(head) and valid_ip(c[0]):
                    r = dict(zip(head, c))
                    if r.get("state", "0") == "0":
                        dyn[c[0]] = lease(c[0], r.get("hwaddr", ""), r.get("hostname", "").rstrip("."))
        elif "dhcpd" in path and path.endswith(".conf"):  # ISC-Konfiguration
            gdom = re.search(r'^\s*option domain-name\s+"([^"]+)"', body, re.M)
            gdns = re.search(r"^\s*option domain-name-servers\s+([^;]+);", body, re.M)
            for sb in re.finditer(r"subnet\s+([\d.]+)\s+netmask\s+[\d.]+\s*\{(.*?)\n\s*\}", body, re.S):
                gw = re.search(r"option routers\s+([\d.]+)", sb[2])
                dom = re.search(r'option domain-name\s+"([^"]+)"', sb[2]) or gdom
                dns = re.search(r"option domain-name-servers\s+([^;]+);", sb[2]) or gdns
                opts.append({"ref": sb[1], "gateway": gw[1] if gw else "", "domain": dom[1] if dom else "",
                             "dns": [x.strip() for x in dns[1].split(",") if valid_ip(x.strip())] if dns else []})
            pools += [x for x in (ip_range(a, b) for a, b in re.findall(r"^\s*range\s+(?:dynamic-bootp\s+)?([\d.]+)\s+([\d.]+)\s*;", body, re.M)) if x]
            for h in re.finditer(r"host\s+([^\s{]+)\s*\{(.*?)\}", body, re.S):
                ip, mac = re.search(r"fixed-address\s+([\d.]+)", h[2]), re.search(r"hardware ethernet\s+([0-9a-fA-F:]+)", h[2])
                if ip:
                    stat[ip[1]] = lease(ip[1], mac[1] if mac else "", h[1], "static")
        elif path == "/etc/config/dhcp":  # OpenWrt (UCI)
            for blk in re.split(r"^config\s+", body, flags=re.M):
                if blk.startswith("host"):
                    o = dict(re.findall(r"option\s+(\w+)\s+'?([^'\n]*)'?", blk))
                    if valid_ip(o.get("ip")):
                        stat[o["ip"]] = lease(o["ip"], (o.get("mac") or "").split(" ")[0], o.get("name", ""), "static")
        elif "kea" in path:  # Kea-Konfiguration (JSON mit Kommentaren -> per Muster)
            pools += [x for x in (ip_range(a, b) for a, b in re.findall(r'"pool"\s*:\s*"([\d.]+)\s*-\s*([\d.]+)"', body)) if x]
            for blk in re.findall(r"\{[^{}]*\"ip-address\"[^{}]*\}", body):
                ip, mac = re.search(r'"ip-address"\s*:\s*"([\d.]+)"', blk), re.search(r'"hw-address"\s*:\s*"([^"]+)"', blk)
                nm = re.search(r'"hostname"\s*:\s*"([^"]*)"', blk)
                if ip:
                    stat[ip[1]] = lease(ip[1], mac[1] if mac else "", nm[1] if nm else "", "static")
        elif "dnsmasq" in path and path.endswith(".conf"):
            o = {"ref": "", "gateway": "", "dns": [], "domain": ""}
            for line in body.splitlines():
                ln = line.split("#", 1)[0].strip()
                mo = re.match(r"dhcp-option\s*=\s*(?:(?:set|tag):[^,]+,)?(3|option:router|6|option:dns-server)\s*,\s*(.+)", ln)
                if mo:
                    vals = [x.strip() for x in mo[2].split(",") if valid_ip(x.strip())]
                    if mo[1] in ("3", "option:router") and vals:
                        o["gateway"] = vals[0]
                    elif vals:
                        o["dns"] = vals
                elif ln.startswith("domain="):
                    o["domain"] = ln.split("=", 1)[1].split(",")[0].strip()
            if o["gateway"] or o["dns"] or o["domain"]:
                o["ref"] = o["gateway"]
                opts.append(o)
            for line in body.splitlines():
                line = line.split("#", 1)[0].strip()
                k, _, v = line.partition("=")
                toks = [t.strip() for t in v.split(",") if t.strip() and not re.match(r"^(set|tag|id):", t.strip())]
                ips = [t for t in toks if valid_ip(t)]
                if k.strip() == "dhcp-range" and len(ips) >= 2 and ip_range(ips[0], ips[1]):
                    pools.append(ip_range(ips[0], ips[1]))
                elif k.strip() == "dhcp-host" and ips:
                    mac = next((t for t in toks if norm_mac(t)), "")
                    nm = next((t for t in toks if t not in ips and t != mac and not re.match(r"^(\d+[smhdw]?|infinite|ignore)$", t)), "")
                    stat[ips[0]] = lease(ips[0], mac, nm, "static")
        else:  # dnsmasq-Leases: "<ablauf> <mac> <ip> <name> <client-id>"
            for line in body.splitlines():
                c = line.split()
                if len(c) >= 4 and valid_ip(c[2]) and norm_mac(c[1]):
                    dyn[c[2]] = lease(c[2], c[1], "" if c[3] == "*" else c[3])
    if not dyn and not stat and not pools:
        raise DhcpError("Keine DHCP-Daten gefunden (weder ISC dhcpd, dnsmasq noch Kea) – läuft dort der DHCP-Server, "
                        "und hat das Profil Root-Rechte (sudo/su)?")
    for o in opts:  # dnsmasq ohne Gateway: dem ersten Pool zuordnen
        o["ref"] = o["ref"] or (pools[0][0] if pools else "")
    return {"pools": pools, "leases": list(stat.values()) + [v for k, v in dyn.items() if k not in stat], "opts": opts}


def parse_win_dhcp(txt):
    try:
        j = json.loads(txt[txt.index("{"):])
    except ValueError:
        raise DhcpError("Windows-DHCP: unerwartete Antwort – ist die Rolle DHCP-Server mit PowerShell-Modul installiert?")
    pools = [x for x in (ip_range(s.get("a", ""), s.get("b", "")) for s in j.get("scopes") or []) if x]
    opts = [{"ref": s.get("a", ""), "gateway": s.get("gw") or "", "domain": s.get("dom") or "",
             "dns": [x for x in (s.get("dns") or []) if valid_ip(x)]} for s in j.get("scopes") or []]
    leases = []
    for r in j.get("leases") or []:
        st = r.get("st", "")
        if "Reservation" in st:
            leases.append(lease(r.get("ip", ""), r.get("mac", ""), (r.get("name") or "").split(".")[0], "static"))
        elif st == "Active":
            leases.append(lease(r.get("ip", ""), r.get("mac", ""), (r.get("name") or "").split(".")[0], "dynamic"))
    return {"pools": pools, "leases": [x for x in leases if valid_ip(x["ip"])], "opts": opts}


def dhcp_machine(s):
    h = next((x for x in hosts() if x["name"] == s.get("machine")), None)
    if not h or not h.get("address"):
        raise DhcpError("Maschine nicht gefunden oder ohne Adresse.")
    win = h["group"] == "windows"
    pr = profile_for(h) or {}
    inv = write_inventory([dict(h, enabled=True)])
    try:
        cmd = ["ansible", h["name"], "-i", inv, "-T", "20", "-m", "ansible.windows.win_shell" if win else "raw",
               "-a", WIN_DHCP_PS if win else LEASE_CMD]
        if not win and pr.get("become") in ("sudo", "su"):
            cmd.append("-b")
        r = subprocess.run(cmd, capture_output=True, text=True, env=env_json(), timeout=180)
        try:
            res = json.loads(r.stdout[r.stdout.index("{"):])["plays"][0]["tasks"][0]["hosts"][h["name"]]
        except (ValueError, KeyError, IndexError):
            raise DhcpError(explain(r.stderr or r.stdout or "keine Antwort von Ansible"))
        if res.get("unreachable") or (res.get("failed") and not res.get("stdout")):
            raise DhcpError(explain(res.get("msg") or res.get("stderr") or res.get("stdout") or ""))
        out = res.get("stdout", "")
    except subprocess.TimeoutExpired:
        raise DhcpError("Zeitüberschreitung beim Lesen über Ansible.")
    finally:
        os.unlink(inv)
    return parse_win_dhcp(out) if win else parse_lease_files(out.replace("\r\n", "\n"))


def dhcp_fetch(s):
    fn = {"sophos": dhcp_sophos, "opnsense": dhcp_opnsense, "mikrotik": dhcp_mikrotik, "fritzbox": dhcp_fritzbox,
          "machine": dhcp_machine}.get(s.get("type"))
    if not fn:
        raise DhcpError("Unbekannter Typ.")
    res = fn(s)
    seen = {}
    for x in res["leases"]:  # je IP ein Eintrag: Reservierung vor dynamisch
        if x["ip"] not in seen or (x["kind"] == "static" and seen[x["ip"]]["kind"] != "static"):
            seen[x["ip"]] = x
    res["leases"] = sorted(seen.values(), key=lambda x: ip_int(x["ip"]))
    return res


def in_pool(n, ip):
    lo, hi = ip_int(n.get("dhcp_from")), ip_int(n.get("dhcp_to"))
    v = ip_int(ip)
    return bool(lo and lo <= v <= (hi or lo)) or any(ip_int(a) <= v <= ip_int(b) for a, b in n.get("pools") or [])


def dhcp_sync():
    """Alle aktiven Quellen abfragen und in den Netzplan uebernehmen. Rueckgabe: Kurzbericht je Quelle."""
    srcs = [x for x in dhcp_data()["sources"] if x.get("enabled", True)]
    names = {s["id"]: s["name"] for s in srcs}
    got, report = {}, []
    for s in srcs:
        try:
            r = got[s["id"]] = dhcp_fetch(s)
            last = {"time": now(), "ok": True, "pools": len(r["pools"]), "static": sum(x["kind"] == "static" for x in r["leases"]),
                    "dynamic": sum(x["kind"] == "dynamic" for x in r["leases"]), "msg": r.get("note", "")}
            if r.get("ssh_ok") is not None:
                last["ssh_ok"] = r["ssh_ok"]
                prev = (s.get("last") or {}).get("ssh_ok_time")
                last["ssh_ok_time"] = last["time"] if r["ssh_ok"] else prev
        except DhcpError as ex:
            last = {"time": now(), "ok": False, "msg": str(ex)[:400]}
        except Exception as ex:  # noqa: BLE001
            last = {"time": now(), "ok": False, "msg": f"Fehler: {ex}"[:400]}
        report.append(f"{s['name']}: " + ("ok" if last["ok"] else last["msg"]))
        with LOCK:
            d = dhcp_data()
            for x in d["sources"]:
                if x["id"] == s["id"]:
                    x["last"] = last
            save("dhcp.json", d, 0o600)
    if not got:
        return report
    kinds = {"static": "dhcp", "dynamic": "dynamisch", "manual": "fest"}
    stamp = now()
    with LOCK:
        d = load("ipplan.json", {})
        nets, ents = d.setdefault("nets", []), d.setdefault("entries", [])
        allpools = [p for r in got.values() for p in r["pools"]]
        scope = {x["id"]: set(x.get("nets") or []) for x in srcs}  # leer = alle Netze
        dscope, dsrc = {}, {}  # DHCP-Quelle -> Netze, fuer die sie DNS-Server/Domain liefern darf (DNS-Quellen vom Typ fw)
        for x in dns_data()["sources"]:
            if x.get("type") == "fw" and x.get("enabled", True) and x.get("dhcp"):
                cur = dscope.get(x["dhcp"], set())
                dscope[x["dhcp"]] = None if cur is None or not x.get("nets") else cur | set(x["nets"])
                dsrc.setdefault(x["dhcp"], x)

        def dns_ok(sid, n):
            return sid in dscope and (dscope[sid] is None or n["id"] in dscope[sid])

        def ok(sid, n):
            return (not scope.get(sid) or (n is not None and n["id"] in scope[sid])) and \
                (n is None or n.get("dsid") in (None, "", sid))  # Netz einer anderen Firewall (gleiches Netz, anderer Standort)
        for n in nets:  # Netze ohne Quelle: meldet genau eine Firewall dieses Netz, gehoert es ab jetzt zu ihr
            if not n.get("dsid"):
                who = {sid for sid, r in got.items() for o in r.get("opts") or [] if o.get("cidr") == n["cidr"]}
                if len(who) == 1:
                    n["dsid"] = who.pop()
            if n.get("dsid") in names:
                n["dsrc_name"] = names[n["dsid"]]

        def lease_net(sid, ip):
            own = [n for n in nets if n.get("dsid") == sid]
            return net_of(ip, own) or net_of(ip, [n for n in nets if not n.get("dsid")])
        for n in nets:
            net = ipaddress.ip_network(n["cidr"], strict=False)
            n["pools"] = [list(p) for p in dict.fromkeys(tuple(p) for sid, r in got.items() if ok(sid, n) for p in r["pools"]
                                                         if ipaddress.ip_address(p[0]) in net and ipaddress.ip_address(p[1]) in net)]
            for sid, r in got.items():
                if not ok(sid, n):
                    continue
                for o in r.get("opts") or []:
                    ref = o.get("ref") or o.get("gateway")
                    if valid_ip(ref) and ipaddress.ip_address(ref) in net or o.get("cidr") == str(net):
                        if o.get("vlan") and not n.get("vlan"):
                            n["vlan"] = clean(str(o["vlan"]), 20)
                        gw = o.get("gateway") if valid_ip(o.get("gateway")) and ipaddress.ip_address(o["gateway"]) in net else ""
                        net_fill(n, names[sid], gateway=gw)
                        if dns_ok(sid, n):
                            dns_put(n, dsrc[sid], dns=", ".join(o.get("dns") or []), domain=(o.get("domain") or "").lower())
        hostmap = {a: h["name"] for h in hosts() for a in addr_list(h)}
        current = set()
        for sid, r in got.items():
            for x in r["leases"]:
                ln = lease_net(sid, x["ip"])
                if not ok(sid, ln):
                    continue
                if retired(ents, nets, x["ip"], ln["id"] if ln else None, x["mac"]):
                    continue  # stillgelegt: nicht wieder anlegen, ein schon angelegter Auto-Eintrag wird unten entfernt
                current.add((sid, x["ip"]))
                kind = kinds[x["kind"]]
                have = [e for e in ents if e["ip"] == x["ip"] and e.get("kind") != "alt"
                        and (ln is None or (entry_net(e, nets) or {}).get("id") == ln["id"])]
                for e in have:
                    lmac, emac = norm_mac(x["mac"]), norm_mac(e.get("mac") or "")
                    if lmac and emac and lmac != emac and not e.get("mac_fake"):
                        # anderes Geraet auf dieser IP: Name, MAC und Kurznamen des alten Geraets gelten nicht mehr
                        e.update(name=x["name"] or "", mac=x["mac"], aliases=[], changed=stamp)
                    elif x["name"] and e.get("auto") and (e.get("name") or "").lower() != x["name"].lower():
                        e.update(name=x["name"], changed=stamp)  # in der Firewall umbenannt: der Name dort gilt
                        e["aliases"] = [a for a in e.get("aliases") or [] if a.lower() != x["name"].lower()]
                    for k in ("name", "mac"):
                        if x[k] and not e.get(k):
                            e[k] = x[k]
                    add_alias(e, x["name"])
                    if e.get("auto"):  # selbst angelegte/bearbeitete Eintraege nicht umstufen
                        e.update(kind=kind, auto="dhcp", dsrc=sid, note=f"DHCP ({names[sid]})")
                if not have:
                    ents.append({"id": uuid.uuid4().hex[:10], "ip": x["ip"], "name": x["name"], "mac": x["mac"],
                                 "mac_fake": False, "dns": "", "domain": "", "func": "", "kind": kind, "new_ip": "",
                                 "host": hostmap.get(x["ip"], ""), "note": f"DHCP ({names[sid]})",
                                 "changed": stamp, "auto": "dhcp", "dsrc": sid, "nid": ln["id"] if ln else ""})
        for e in list(ents):  # was die (erfolgreich abgefragte) Quelle nicht mehr meldet, ist wieder frei
            if e.get("auto") == "dhcp" and e.get("dsrc") in got and (e["dsrc"], e["ip"]) not in current:
                ents.remove(e)
        for n in nets:  # gescannte Adressen nach dem (neuen) Pool als dynamisch/statisch einstufen
            reclassify(d, n)
        seen = {}
        for sid, r in got.items():  # Netze, die die Quellen kennen (fuer "weitere Netze uebernehmen")
            for o in r.get("opts") or []:
                try:
                    net = ipaddress.ip_network(o.get("cidr") or "", strict=False)
                except ValueError:
                    continue
                if net.version != 4 or net.prefixlen < 16 or (str(net), sid) in seen:
                    continue
                seen[(str(net), sid)] = {"cidr": str(net), "name": clean(o.get("name"), 60), "vlan": clean(str(o.get("vlan") or ""), 20),
                                  "gateway": o.get("gateway") if valid_ip(o.get("gateway")) and ipaddress.ip_address(o["gateway"]) in net else "",
                                  "dns": ", ".join(x for x in o.get("dns") or [] if valid_ip(x)), "domain": (o.get("domain") or "").lower(),
                                  "pools": [list(p) for p in dict.fromkeys(tuple(p) for p in r["pools"]  # nur die eigene Quelle: gleiche Gaeste-Netze an mehreren Standorten
                                                                            if ipaddress.ip_address(p[0]) in net and ipaddress.ip_address(p[1]) in net)],
                                  "sid": sid, "src": names[sid]}
        d["dhcp_nets"] = [x for x in d.get("dhcp_nets") or [] if x.get("sid") in names and x.get("sid") not in got] + list(seen.values())
        d["dhcp_last"] = stamp
        save("ipplan.json", d)
    return report


def dhcp_sync_job():
    try:
        DHCP_STATE["report"] = dhcp_sync()
    finally:
        DHCP_STATE["running"] = False


@app.get("/netzplan/dhcp/status")
@admin_required
def dhcp_status():
    return {"running": bool(DHCP_STATE.get("running"))}


@app.route("/netzplan/dhcp", methods=["GET", "POST"])
@admin_required
def dhcp_sources():
    f = request.form
    test = None
    if request.method == "POST":
        act = f.get("act")
        if act == "sync":
            if not DHCP_STATE.get("running"):
                DHCP_STATE["running"] = True
                start(dhcp_sync_job)
                flash("Abgleich gestartet – die Ergebnisse stehen gleich unten und im Netzplan.", "ok")
            if f.get("back"):
                return redirect(url_for("netplan", netz=f.get("back")))
            return redirect(url_for("dhcp_sources"))
        with LOCK:
            d = dhcp_data()
            old = next((x for x in d["sources"] if x["id"] == f.get("id")), None)
            if act == "delete":
                if old:
                    d["sources"].remove(old)
                    save("dhcp.json", d, 0o600)
                    flash(f"DHCP-Quelle {old['name']} gelöscht (die eingetragenen Adressen bleiben bis zum nächsten Abgleich).", "ok")
                return redirect(url_for("dhcp_sources"))
            typ = f.get("type") if f.get("type") in DHCP_TYPES else "sophos"
            try:
                port = int(f.get("port") or 0) or ""
            except ValueError:
                port = ""
            s = {"id": (old or {}).get("id") or uuid.uuid4().hex[:8], "name": clean(f.get("name"), 60) or DHCP_TYPES[typ].split(" –")[0],
                 "type": typ, "host": f.get("host", "").strip(), "port": port,
                 "user": f.get("user", "").strip()[:120], "password": f.get("password") or (old or {}).get("password", ""),
                 "tls_verify": bool(f.get("tls_verify")), "https": bool(f.get("https")), "machine": f.get("machine", ""),
                 "enabled": bool(f.get("enabled")), "last": (old or {}).get("last"),
                 "ssh": typ == "sophos" and bool(f.get("ssh")), "ssh_port": int(f.get("ssh_port") or 22) if (f.get("ssh_port") or "22").isdigit() else 22,
                 "nets": [x for x in f.getlist("nets") if any(n["id"] == x for n in ipplan()["nets"])]}
            err = None
            if typ == "machine":
                if not any(h["name"] == s["machine"] for h in hosts()):
                    err = "Bitte die Maschine wählen, auf der der DHCP-Server läuft."
            elif not re.match(r"^[A-Za-z0-9][A-Za-z0-9.-]{0,252}$", s["host"]):
                err = "Adresse ungültig (IP oder Name, ohne http://)."
            if err:
                flash(err, "err")
                return redirect(url_for("dhcp_sources", edit=(old or {}).get("id", "neu")))
            if old:
                d["sources"][d["sources"].index(old)] = s
            else:
                d["sources"].append(s)
            save("dhcp.json", d, 0o600)
        if act != "test":
            msg = f"DHCP-Quelle {s['name']} gespeichert."
            if s["enabled"] and not DHCP_STATE.get("running"):
                DHCP_STATE["running"] = True
                start(dhcp_sync_job)
                msg += " Abgleich läuft – Pools, Reservierungen, Gateway, DNS und Domain werden in den Netzplan übernommen."
            flash(msg, "ok")
            return redirect(url_for("dhcp_sources"))
        try:
            r = dhcp_fetch(s)
            test = {"ok": True, "pools": r["pools"], "leases": r["leases"], "opts": r.get("opts") or [], "note": r.get("note", "")}
        except DhcpError as ex:
            test = {"ok": False, "msg": str(ex)}
        except Exception as ex:  # noqa: BLE001
            test = {"ok": False, "msg": f"Fehler: {ex}"}
        edit = s
    else:
        eid = request.args.get("edit")
        edit = next((x for x in dhcp_data()["sources"] if x["id"] == eid), None) or \
            ({"type": request.args.get("typ") if request.args.get("typ") in DHCP_TYPES else "sophos", "enabled": True, "https": True} if eid else None)
    hide = lambda x: {k: v for k, v in x.items() if k != "password"} | {"has_pw": bool(x.get("password"))}  # noqa: E731
    return render_template("dhcp.html", srcs=[hide(x) for x in dhcp_data()["sources"]], edit=hide(edit) if edit else None,
                           test=test, types=DHCP_TYPES, hints=DHCP_HINTS, running=DHCP_STATE.get("running"), sniff=DHCP_SNIFF,
                           sophos_key=sophos_pubkey() if edit else "", my_ip=own_lan_ip() if edit else "", sniff_n=len(dhcp_seen()),
                           nets=nets_with_sources(),
                           hostlist=sorted(hosts(), key=lambda h: display_name(h).lower()),
                           report=DHCP_STATE.get("report"), dhcp_last=load("ipplan.json", {}).get("dhcp_last"))


@app.get("/netzplan/export.xlsx")
@admin_required
def netplan_export():
    from openpyxl import Workbook
    from openpyxl.styles import Alignment, Font, PatternFill
    d, rows = plan_rows()
    nets = net_sorted(d)
    fills = {"fest": "C6EFCE", "dhcp": "C6EFCE", "virtuell": "BDD7EE", "reserviert": "FFEB9C", "geplant": "FFEB9C",
             "alt": "FF9999", "dynamisch": "E4DFEC", "unklar": "EDEDED", "DHCP-Pool": "FCE4D6", "Netzadresse": "D9D9D9", "Broadcast": "D9D9D9", "Gateway": "D9D9D9"}
    head = ["#", "IP", "Hostname", "MAC", "MAC fiktiv", "DNS-Name", "Domain", "Funktion", "Typ", "Neue IP", "Maschine", "Notiz"]
    wb = Workbook()
    wb.remove(wb.active)
    used_titles = set()

    def sheet(title):
        t = re.sub(r"[\[\]:*?/\\]", "_", title)[:28] or "Netz"
        base, i = t, 2
        while t.lower() in used_titles:
            t, i = f"{base}~{i}", i + 1
        used_titles.add(t.lower())
        return wb.create_sheet(t)

    def table(ws, items, start):
        ws.append(head)
        for c in ws[ws.max_row]:
            c.font = Font(bold=True)
        for t in items:
            for e in t["entries"] or [None]:
                if e is None:
                    ws.append([t["n"], t["ip"], t["label"]])
                    key = t["label"]
                else:
                    ws.append([t["n"], t["ip"], ("→ " if e["src"] == "ziel" else "") + (e.get("name") or ""), e.get("mac", ""),
                               "ja" if e.get("mac_fake") else "", e.get("dns", ""), e.get("domain", ""), e.get("func", ""),
                               IP_KINDS.get(e.get("kind"), "") + (f" (von {e['from_ip']})" if e["src"] == "ziel" else ""),
                               e.get("new_ip", "") if e["src"] != "ziel" else "", e.get("hdisp", ""), e.get("note", "")])
                    key = e.get("kind")
                if key in fills:
                    for c in ws[ws.max_row][:len(head)]:
                        c.fill = PatternFill("solid", fgColor=fills[key])
                if e and e.get("kind") == "alt":
                    for c in ws[ws.max_row]:
                        c.font = Font(strike=True)
        for col, w in zip("ABCDEFGHIJKL", (6, 16, 34, 19, 9, 24, 16, 30, 22, 16, 22, 40)):
            ws.column_dimensions[col].width = w
        ws.freeze_panes = ws.cell(start + 1, 1)

    for n in nets:
        info, items, used = net_table(n, rows)
        ws = sheet(n["name"] or info["cidr"])
        ws.append([n["name"] or info["cidr"]])
        ws["A1"].font = Font(bold=True, size=14)
        for a, b in (("Netzwerkadressblock", info["cidr"]), ("Host-/Subnetzanzahl", info["total"]),
                     ("Subnetzmaske", f"{info['mask']}/{info['prefix']}"), ("Subnetzanzahl", 1),
                     ("Host-Adressbereich", f"{info['first']} - {info['last']}"), ("Broadcast-Adresse", info["broadcast"]),
                     ("Platzhaltermaske", info["wildcard"]), ("CIDR-Notation", info["cidr"]), ("belegt", used),
                     ("Gateway", n.get("gateway", "")), ("DNS-Server", n.get("dns", "")), ("DHCP-Pool", f"{n.get('dhcp_from', '')} - {n.get('dhcp_to', '')}".strip(" -")),
                     ("Domain", n.get("domain", "")), ("VLAN", n.get("vlan", "")), ("Notiz", n.get("note", ""))):
            ws.append([a, None, b])
            ws.cell(ws.max_row, 1).font = Font(bold=True)
            ws.cell(ws.max_row, 3).alignment = Alignment(horizontal="left")
        ws.append([])
        table(ws, items, ws.max_row + 1)
    orphans = [r for r in rows if not r["net"]]
    if orphans:
        table(sheet("Ohne Netz"), [{"ip": r["ip"], "n": "", "label": "", "entries": [r]} for r in orphans], 1)
    if not wb.worksheets:
        wb.create_sheet("Netzplan").append(["Noch keine Netze angelegt."])
    import io
    buf = io.BytesIO()
    wb.save(buf)
    return app.response_class(buf.getvalue(), mimetype="application/vnd.openxmlformats-officedocument.spreadsheetml.sheet",
                              headers={"Content-Disposition": f"attachment; filename=netzplan-{datetime.date.today()}.xlsx"})


def xlsx_import(fobj):
    """Excel-Netzplan einlesen: jede Kopfzeile mit "IP" (+ Hostname/MAC/DNS-Name/Domain/Funktion daneben) ist ein Block,
    darunter je Zeile eine Adresse. Durchgestrichen oder rot hinterlegt = ausser Betrieb, "DHCP..." = DHCP-Pool."""
    from openpyxl import load_workbook
    wb = load_workbook(fobj, data_only=True)
    found, pools, cidrs = [], [], []
    for ws in wb.worksheets:
        heads = []
        for row in ws.iter_rows():
            for c in row:
                v = str(c.value).strip() if c.value is not None else ""
                if re.fullmatch(r"\d{1,3}(\.\d{1,3}){3}/\d{1,2}", v):
                    try:
                        cidrs.append(ipaddress.ip_network(v, strict=False))
                    except ValueError:
                        pass
                elif v.lower() in ("ip", "ip-adresse", "ipv4"):
                    heads.append((c.row, c.column))
        for hr, hc in heads:
            def col(names, lo, hi):
                for cc in range(max(1, lo), hi + 1):
                    if str(ws.cell(hr, cc).value or "").strip().lower() in names:
                        return cc
                return None
            cols = {"name": col({"hostname", "name", "gerät", "geraet", "bezeichnung"}, hc - 4, hc + 2),
                    "mac": col({"mac", "mac-adresse", "mac adresse"}, hc - 4, hc + 3),
                    "dns": col({"dns-name", "dns", "dns name"}, hc + 1, hc + 6),
                    "domain": col({"domain", "domäne"}, hc + 1, hc + 7),
                    "func": col({"funktion", "beschreibung", "function"}, hc + 1, hc + 8),
                    "typ": col({"typ", "art"}, hc + 1, hc + 9),
                    "new_ip": col({"neue ip"}, hc + 1, hc + 10),
                    "fake": col({"mac fiktiv"}, hc + 1, hc + 5),
                    "note": col({"notiz", "bemerkung", "kommentar"}, hc + 1, hc + 12)}
            for r in range(hr + 1, ws.max_row + 1):
                ip = str(ws.cell(r, hc).value or "").strip()
                if not valid_ip(ip):
                    continue
                val = {k: clean(ws.cell(r, c).value, 160) if c else "" for k, c in cols.items()}
                if re.match(r"^dhcp", val["name"], re.I):
                    pools.append(ip)
                    continue
                if (not val["name"] and not val["mac"]) or val["name"].startswith("→") \
                        or val["name"].lower() in ("subnet", "netz", "netzadresse", "broadcast", "gateway", "frei"):
                    continue  # leer, Zielzeile einer geplanten Aenderung (eigener Export) oder Beschriftung
                cell = ws.cell(r, cols["name"] or hc)
                rgb = str(getattr(cell.fill.fgColor, "rgb", "") or "") if cell.fill and cell.fill.fill_type else ""
                alt = bool(cell.font and cell.font.strike) or rgb.upper().endswith("FF0000")
                kind = next((k for k, v in IP_KINDS.items() if val["typ"] and val["typ"].lower().startswith(v.lower())), None)
                found.append({"ip": ip, **val, "kind": kind or ("alt" if alt else "fest"),
                              "new_ip": val["new_ip"] if valid_ip(val["new_ip"]) else "", "fake": val["fake"].lower() == "ja"})
    return found, pools, cidrs


@app.post("/netzplan/import")
@admin_required
def netplan_import():
    up = request.files.get("file")
    if not up or not up.filename.lower().endswith(".xlsx"):
        flash("Bitte eine Excel-Datei (.xlsx) wählen.", "err")
        return redirect(url_for("netplan"))
    try:
        found, pools, cidrs = xlsx_import(up.stream)
    except Exception as ex:  # noqa: BLE001
        flash(f"Excel-Datei konnte nicht gelesen werden: {ex}", "err")
        return redirect(url_for("netplan"))
    if not found and not pools:
        flash("Keine Adressen gefunden. Erwartet wird eine Kopfzeile mit „Hostname“, „MAC“ und „IP“.", "err")
        return redirect(url_for("netplan"))
    hs = hosts()
    added = skipped = newnets = 0
    with LOCK:
        d = load("ipplan.json", {})
        nets, ents = d.setdefault("nets", []), d.setdefault("entries", [])

        def ensure_net(ip):
            nonlocal newnets
            if net_of(ip, nets):
                return net_of(ip, nets)
            cand = [c for c in cidrs if ipaddress.ip_address(ip) in c and c.prefixlen >= 16]
            net = max(cand, key=lambda c: c.prefixlen) if cand else ipaddress.ip_network(ip + "/24", strict=False)
            n = {"id": uuid.uuid4().hex[:8], "name": str(net), "cidr": str(net), "domain": "", "gateway": "",
                 "dhcp_from": "", "dhcp_to": "", "vlan": "", "note": "aus Excel importiert"}
            nets.append(n)
            newnets += 1
            return n
        have = {(e["ip"], (e.get("name") or "").lower()) for e in ents}
        for x in found:
            ensure_net(x["ip"])
            if (x["ip"], x["name"].lower()) in have:
                skipped += 1
                continue
            mac = norm_mac(x["mac"])
            owners = [h["name"] for h in hs if x["ip"] in addr_list(h)]
            ents.append({"id": uuid.uuid4().hex[:10], "ip": x["ip"], "name": x["name"], "mac": mac,
                         "mac_fake": x["fake"], "dns": x["dns"], "domain": x["domain"], "func": x["func"], "kind": x["kind"],
                         "new_ip": x["new_ip"] if x["kind"] == "geplant" else "", "host": owners[0] if len(owners) == 1 and x["kind"] == "fest" else "",
                         "note": x["note"] if mac or not x["mac"] else clean(f"MAC laut Excel: {x['mac']} {x['note']}", 300),
                         "changed": now()})
            have.add((x["ip"], x["name"].lower()))
            added += 1
        by_net = {}
        for ip in pools:
            by_net.setdefault(ensure_net(ip)["id"], []).append(ip)
        for n in nets:
            ips = sorted(by_net.get(n["id"], []), key=ip_int)
            if ips and not n.get("dhcp_from"):
                n["dhcp_from"], n["dhcp_to"] = ips[0], ips[-1]
        save("ipplan.json", d)
    flash(f"Import: {added} Einträge übernommen, {skipped} schon vorhanden, {newnets} Netz(e) angelegt"
          + (f", DHCP-Pool erkannt ({len(pools)} Adressen)" if pools else "") + ". Netze bitte prüfen/benennen.", "ok")
    return redirect(url_for("netplan"))


@app.errorhandler(403)
def forbidden(_e):
    return render_template("forbidden.html"), 403

@app.get("/health")
def health():
    return {"ok": True}


# ---------------------------------------------------------------- Vorlagen
BASE = """<!doctype html><html lang="de"><head><meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1">
<title>{% block title %}Ansible{% endblock %} - Ansible-UI</title>
{% block head %}{% endblock %}
<style>
:root{--bg:#14181f;--panel:#1d2430;--line:#2c3545;--text:#e6e9ef;--mut:#93a0b4;--acc:#f28c28;--ok:#3fb950;--err:#f85149;--warn:#d29922}
*{box-sizing:border-box}body{margin:0;font:14px/1.45 system-ui,Segoe UI,Roboto,sans-serif;background:var(--bg);color:var(--text)}
a{color:#7cb7ff;text-decoration:none}a:hover{text-decoration:underline}
header{display:flex;gap:18px;align-items:center;padding:10px 20px;background:#0f1a2b;border-bottom:2px solid var(--acc)}
header b{font-size:17px;color:var(--acc)}header nav a{color:var(--text);margin-right:14px}header .sp{flex:1}
main{padding:18px 20px;max-width:1900px;margin:auto}
.fit{width:fit-content;max-width:100%;margin:0 auto}table.auto{width:auto}
h1{font-size:20px;margin:4px 0 14px}h2{font-size:16px;margin:22px 0 8px;color:var(--mut)}
table{width:100%;border-collapse:collapse;background:var(--panel);border-radius:8px;overflow:hidden}table.netsel td,table.netsel th{padding:4px 8px}table.netsel td input,table.netsel th input{width:auto;margin:0}
th,td{padding:8px 10px;border-bottom:1px solid var(--line);text-align:left;vertical-align:top}
th{background:#243044;color:var(--mut);font-weight:600;font-size:12px;text-transform:uppercase;letter-spacing:.03em}
tr.off td{opacity:.5}
tr.locstart td{border-top:3px solid #3a4a63}
select.thsel{width:auto;background:transparent;border:1px solid transparent;color:var(--mut);font-size:12px;font-weight:600;text-transform:uppercase;padding:2px 4px;cursor:pointer}
select.thsel:hover{border-color:#3c4b66}select.thsel.on{color:var(--acc);border-color:var(--acc)}
select.thsel option{text-transform:none;color:var(--text);background:var(--panel)}
.dot{display:inline-block;width:10px;height:10px;border-radius:50%;background:#56606f;margin-right:6px}
.dot.ok{background:var(--ok)}.dot.err{background:var(--err)}
.mut{color:var(--mut)}.small{font-size:12px}
.btn,button{background:#2d3a50;color:var(--text);border:1px solid #3c4b66;border-radius:6px;padding:5px 11px;cursor:pointer;font:inherit}
.btn:hover,button:hover{border-color:var(--acc);text-decoration:none}
.btn.acc,button.acc{background:var(--acc);border-color:var(--acc);color:#111;font-weight:600}
button.danger{background:#5a1d1d;border-color:#8a2c2c}
form.inl{display:inline}
.bar{display:flex;gap:8px;flex-wrap:wrap;align-items:center;margin-bottom:14px}
.flash{padding:9px 12px;border-radius:6px;margin-bottom:12px}.flash.ok{background:#173b22}.flash.err{background:#4a1c1c}
.card{background:var(--panel);border:1px solid var(--line);border-radius:8px;padding:14px 16px;margin-bottom:14px}
.grid{display:grid;grid-template-columns:repeat(auto-fill,minmax(260px,1fr));gap:12px;align-items:end}
.grid.top{align-items:start}
.hint{color:var(--mut);font-size:12px;margin-top:3px;min-height:1.2em}
label{display:block;color:var(--mut);font-size:12px;margin:8px 0 3px}
input,select,textarea{width:100%;background:#111722;color:var(--text);border:1px solid var(--line);border-radius:6px;padding:7px 9px;font:inherit}
textarea{font-family:ui-monospace,Consolas,monospace;font-size:13px}
pre{background:#0c1118;border:1px solid var(--line);border-radius:6px;padding:12px;overflow:auto;white-space:pre-wrap;font-size:12.5px}
pre.log .lg-err{color:var(--err);font-weight:600}pre.log .lg-warn{color:var(--warn)}pre.log .lg-ok{color:var(--ok)}pre.log .lg-head{color:#8fb3ff}
.errbox{background:#3a1a1c;border:1px solid var(--err);border-radius:6px;padding:10px 14px;margin-bottom:12px}
.errbox ul{margin:6px 0 0;padding-left:20px}.errbox li{margin:4px 0}.errbox li span{opacity:.9}
.tag{display:inline-block;padding:1px 7px;border-radius:10px;background:#2b3648;font-size:12px}
.tag.windows{background:#1f3b63}.tag.linux{background:#3b3a1f}
.st-ok{color:var(--ok)}.st-err{color:var(--err)}.st-run{color:var(--warn)}.st-warn{color:var(--warn)}
.tag.sec{background:#5a1d1d}
dialog{background:var(--panel);color:var(--text);border:1px solid var(--line);border-radius:10px;padding:16px 18px;width:min(720px,94vw)}
dialog::backdrop{background:rgba(0,0,0,.6)}table.dlg{border-radius:0}table.dlg td{padding:6px 9px}
label.plain{display:inline;color:var(--text);font-size:14px;margin:0;cursor:pointer}
input[type=checkbox],input[type=radio]{width:auto}
.when{display:flex;gap:14px;align-items:center;flex-wrap:wrap;margin-top:12px}
.flash.plan{background:#1d2f4d}button.small{padding:2px 8px;font-size:12px}
.pwr{position:relative;display:block}.pwr input{padding-right:38px}.pwr .eye{position:absolute;right:4px;top:50%;transform:translateY(-50%);background:none;border:0;padding:2px 6px;cursor:pointer;color:var(--mut,#8b98a9);font-size:16px;line-height:1;opacity:.7}.pwr .eye:hover{opacity:1}.spin{display:inline-block;animation:spin 1.2s linear infinite}@keyframes spin{to{transform:rotate(360deg)}}
</style></head><body>
{% if session.user %}<header><b>&#9881; Ansible-UI</b><nav>
<a href="/">Maschinen</a>{% if admin %}<a href="/playbooks">Playbooks</a>{% endif %}<a href="/laeufe">Läufe</a>{% if admin %}<a href="/netzplan">Netzplan</a><a href="/einstellungen">Einstellungen</a><a href="/benutzer">Benutzer</a>{% endif %}</nav>
<span class="sp"></span>{% if upd %}<a href="{{ upd.url }}" target="_blank" rel="noopener" class="small" style="color:var(--warn)">Update {{ upd.latest }} verfügbar</a>{% endif %}<span class="mut small" title="Ansible-UI-Version">v{{ version }}</span><span class="mut">{{ session.user }}{% if not admin %} <a href="/passwort" class="small">Passwort</a> <a href="/zwei-faktor" class="small">2FA</a>{% endif %}</span><a href="/logout">Abmelden</a></header>{% endif %}
<main>{% for cat,m in get_flashed_messages(with_categories=true) %}<div class="flash {{cat}}">{{m}}</div>{% endfor %}
{% block body %}{% endblock %}</main>
<script>
document.querySelectorAll('input[type=password]').forEach(function(i){var w=document.createElement('span');w.className='pwr';i.parentNode.insertBefore(w,i);w.appendChild(i);
var b=document.createElement('button');b.type='button';b.className='eye';b.tabIndex=-1;b.textContent='👁';b.title='Passwort anzeigen';
b.onclick=function(){var v=i.type==='password';i.type=v?'text':'password';b.textContent=v?'🙈':'👁';b.title=v?'Passwort verbergen':'Passwort anzeigen';i.focus()};w.appendChild(b)});
</script><script>/* Quellen-Filter in Netzlisten: nach dem Neuladen wieder anwenden (der Browser stellt nur die Auswahl wieder her) */
(function(){function go(){document.querySelectorAll('select.nsf').forEach(function(sel,i){var k='nsf:'+location.pathname+location.search+':'+i;
 try{var v=sessionStorage.getItem(k);if(v!==null)sel.value=v}catch(e){}
 if(!sel.dataset.nsfOn){sel.dataset.nsfOn=1;sel.addEventListener('change',function(){try{sessionStorage.setItem(k,sel.value)}catch(e){}})}
 if(sel.onchange)sel.onchange()})}
 window.addEventListener('load',go);window.addEventListener('pageshow',go)})();</script></body></html>"""

LOGIN = """{% extends "base.html" %}{% block title %}Anmelden{% endblock %}{% block body %}
<div class="card" style="max-width:360px;margin:80px auto"><h1>Ansible-UI</h1>
<form method="post"><label>Benutzer</label><input name="user" autofocus>
<label>Passwort</label><input name="password" type="password">
<p><button class="acc">Anmelden</button></p></form></div>{% endblock %}"""

INDEX = """{% extends "base.html" %}{% block title %}Maschinen{% endblock %}
{% block head %}{% if running %}<script>setTimeout(function r(){if(document.querySelector('dialog[open]'))return setTimeout(r,5000);location.reload()},5000)</script>{% endif %}{% endblock %}
{% block body %}<div class="fit"><h1>Maschinen <span class="mut small">({{ rows|length }})</span></h1>
<div class="bar"><span class="mut small" style="width:70px">Standort</span>
 <a class="btn {{ 'acc' if not loc }}" href="{{ qs(gruppe=grp, status=stat, updates=updf) }}">Alle</a>
 {% for l in locations %}<a class="btn {{ 'acc' if loc==l }}" href="{{ qs(gruppe=grp, standort=l, status=stat, updates=updf) }}">{{ l }} <span class="mut small">{{ counts[l] }}</span></a>{% endfor %}
</div>
<div class="bar"><span class="mut small" style="width:70px">System</span>
 <a class="btn {{ 'acc' if not grp }}" href="{{ qs(standort=loc, status=stat, updates=updf) }}">Alle</a>
 {% for g in groups %}<a class="btn {{ 'acc' if grp==g }}" href="{{ qs(gruppe=g, standort=loc, status=stat, updates=updf) }}">{{ g|capitalize }}</a>{% endfor %}
 <span style="flex:1"></span>
 {% if can.ping %}<form class="inl" method="post" action="/aktion"><input type="hidden" name="csrf" value="{{csrf}}">
  <input type="hidden" name="kind" value="ping"><input type="hidden" name="gruppe" value="{{grp}}"><input type="hidden" name="standort" value="{{loc}}"><input type="hidden" name="status" value="{{stat}}"><input type="hidden" name="updates" value="{{updf}}"><button>{{ 'Alle' if not (grp or loc or stat or updf) else 'Auswahl' }} pingen</button></form>{% endif %}
 {% if can.facts %}<form class="inl" method="post" action="/aktion"><input type="hidden" name="csrf" value="{{csrf}}">
  <input type="hidden" name="kind" value="facts"><input type="hidden" name="gruppe" value="{{grp}}"><input type="hidden" name="standort" value="{{loc}}"><input type="hidden" name="status" value="{{stat}}"><input type="hidden" name="updates" value="{{updf}}"><button>Info Device {{ 'alle' if not (grp or loc or stat or updf) else 'Auswahl' }}</button></form>{% endif %}
 {% if can.upd_check %}<form class="inl" method="post" action="/aktion"><input type="hidden" name="csrf" value="{{csrf}}">
  <input type="hidden" name="kind" value="updates"><input type="hidden" name="gruppe" value="{{grp}}"><input type="hidden" name="standort" value="{{loc}}"><input type="hidden" name="status" value="{{stat}}"><input type="hidden" name="updates" value="{{updf}}"><button title="sucht nur, installiert nichts">Updates {{ 'aller' if not (grp or loc or stat or updf) else 'der Auswahl' }} prüfen</button></form>
 <form class="inl" method="post" action="/massen"><input type="hidden" name="csrf" value="{{csrf}}">
  <input type="hidden" name="kind" value="check"><input type="hidden" name="gruppe" value="{{grp}}"><input type="hidden" name="standort" value="{{loc}}"><input type="hidden" name="status" value="{{stat}}"><input type="hidden" name="updates" value="{{updf}}"><button title="Probelauf der Update-Playbooks – installiert nichts" {{ 'disabled' if not upd_rows }}>Update Check {{ 'alle' if not (grp or loc or stat or updf) else 'Auswahl' }} ({{ upd_rows|length }})</button></form>
 {% endif %}{% if can.upd_install %}<button type="button" class="acc" {{ 'disabled' if not upd_rows }} title="Maschinen auswählen, sofort oder geplant" onclick="document.getElementById('dlg-upd').showModal();updCount()">Update {{ 'alle' if not (grp or loc or stat or updf) else 'Auswahl' }} ({{ n_upd }})</button>
 {% endif %}{% if reboot_rows and can.reboot %}<button type="button" class="danger" title="Reihenfolge festlegen – streng nacheinander" onclick="document.getElementById('dlg-rb').showModal();rbUpd()">Neustart {{ 'alle' if not (grp or loc or stat or updf) else 'Auswahl' }} ({{ n_reboot }})</button>{% endif %}
 {% if admin %}<a class="btn acc" href="/maschine/neu{{ ('?standort=' ~ loc) if loc }}">+ Maschine</a> <a class="btn" href="/scan" title="Geräte aus dem Netzplan als Maschinen aufnehmen">&#128269; Aus dem Netz hinzufügen</a>{% endif %}
</div>
{% for pl in plans %}<div class="flash plan">{% if can.plan %}<form class="inl" method="post" action="/geplant/loeschen" style="float:right;margin-left:12px"><input type="hidden" name="csrf" value="{{csrf}}"><input type="hidden" name="id" value="{{ pl.id }}"><button class="small" onclick="return confirm('Geplanten Lauf {{ pl.when }} entfernen?')">{{ 'Löschen' if pl.status == 'geplant' else 'Ausblenden' }}</button></form>{% endif %}
 &#128339; {% if pl.status == 'geplant' %}Geplant{% elif pl.status == 'gestartet' %}Gestartet{% else %}<span class="st-err">Verpasst</span>{% endif %}: {{ 'Neustart' if pl.kind == 'reboot' else 'Update' }} am <b>{{ pl.when[8:10] }}.{{ pl.when[5:7] }}.{{ pl.when[:4] }} um {{ pl.when[11:] }}</b> – {{ pl.names|length }} Maschine(n){% if pl.kind == 'reboot' %}{% if pl.stages %} in {{ pl.stages|length }} Stufe(n){% else %} nacheinander{% endif %}{% if pl.wait %}, je {{ pl.wait }} min Pause{% endif %}{% endif %}
 <div class="small mut">{% if pl.kind == 'reboot' and pl.stages %}{% for st in pl.stages %}{% for n in st %}{{ disp.get(n, n) }}{% if not loop.last %} + {% endif %}{% endfor %}{% if not loop.last %} → {% endif %}{% endfor %}{% else %}{% for n in pl.names %}{{ disp.get(n, n) }}{% if not loop.last %}{{ ' → ' if pl.kind == 'reboot' else ', ' }}{% endif %}{% endfor %}{% endif %}{% if pl.status == 'verpasst' %} · nicht ausgeführt, Container war zum Zeitpunkt nicht aktiv{% endif %}</div></div>{% endfor %}
<dialog id="dlg-rb"><form method="post" action="/neustart" onsubmit="return rbSubmit(this)"><input type="hidden" name="csrf" value="{{csrf}}">
<h2 style="margin:0 0 4px;color:var(--text)">Neustart – Reihenfolge in Stufen</h2>
<div class="small mut" style="margin-bottom:8px">Die Zahl ist die <b>Stufe</b>: gleiche Zahl = gleichzeitig. Die nächste Stufe startet erst, wenn <b>alle</b> Maschinen der vorigen vollständig wieder laufen
(Linux: <code>systemctl is-system-running</code> = running, Windows: keine Dienste mehr im Start). Kommt eine nicht zurück, bricht die Kette ab.</div>
<div style="max-height:46vh;overflow:auto;border:1px solid var(--line);border-radius:8px"><table class="dlg" id="rb-list">
{% for r in reboot_rows %}<tr data-n="{{ r.name }}"><td style="width:1%"><input type="checkbox" class="rbh" name="host" value="{{ r.name }}" id="rb-{{ loop.index }}" {{ '' if r.no_mass else 'checked' }} onchange="rbUpd()"></td>
<td style="width:1%"><input type="number" class="rbnum" name="st_{{ r.name }}" min="1" style="width:58px;padding:4px 6px" title="Stufe – gleiche Zahl = gleichzeitig" onchange="rbSort()"></td>
<td><label for="rb-{{ loop.index }}" class="plain"><b>{{ r.display or r.name }}</b>{% if r.no_mass %} <span class="st-warn small">nur einzeln</span>{% endif %}</label>{% if r.location %}<div class="mut small">&#128205; {{ r.location }}</div>{% endif %}</td>
<td><span class="tag {{ r.group }}">{{ r.group }}</span></td>
<td style="white-space:nowrap;width:1%"><button type="button" class="small" title="eine Stufe früher" onclick="rbMove(this,-1)">&#9650;</button> <button type="button" class="small" title="eine Stufe später" onclick="rbMove(this,1)">&#9660;</button></td></tr>{% endfor %}
</table></div><div class="small" id="rb-sum" style="margin-top:8px"></div>
<div class="when"><label class="plain">zwischen den Stufen noch <input type="number" name="wait" value="0" min="0" max="120" style="width:70px"> min warten</label></div>
<div class="when"><label class="plain"><input type="radio" name="mode" value="jetzt" checked onchange="rbUpd()"> sofort starten</label>
{% if can.plan %}<label class="plain"><input type="radio" name="mode" value="plan" id="rb-plan" onchange="rbUpd()"> geplant am</label>{% else %}<input type="radio" id="rb-plan" hidden disabled>{% endif %}
<input type="datetime-local" name="when" id="rb-when" {{ '' if can.plan else 'hidden' }} min="{{ now_min }}" style="width:auto" onfocus="document.getElementById('rb-plan').checked=true;rbUpd()" onchange="document.getElementById('rb-plan').checked=true;rbUpd()"></div>
<p style="text-align:right;margin:12px 0 0"><button type="button" onclick="this.closest('dialog').close()">Abbrechen</button> <button class="danger" id="rb-go">Neu starten</button></p>
</form></dialog>
<script>
function rbRows(){return [].slice.call(document.querySelectorAll('#rb-list tr'))}
function rbMove(b,d){var n=b.closest('tr').querySelector('.rbnum'),c=b.closest('tr').querySelector('.rbh');if(!c.checked)return;n.value=Math.max(1,(parseInt(n.value,10)||1)+d);rbSort()}
function rbSort(){var rows=rbRows(),tb=rows.length?rows[0].parentNode:null;if(!tb)return;
 rows.sort(function(a,b){var ca=a.querySelector('.rbh').checked,cb=b.querySelector('.rbh').checked;if(ca!==cb)return ca?-1:1;
  return (parseInt(a.querySelector('.rbnum').value,10)||999)-(parseInt(b.querySelector('.rbnum').value,10)||999)});
 rows.forEach(function(r){tb.appendChild(r)});rbUpd()}
function rbStages(){var st={};rbRows().forEach(function(tr){var c=tr.querySelector('.rbh');if(!c.checked)return;var k=parseInt(tr.querySelector('.rbnum').value,10)||1;
 (st[k]=st[k]||[]).push(tr.querySelector('b').textContent)});return Object.keys(st).map(Number).sort(function(a,b){return a-b}).map(function(k){return st[k]})}
function rbUpd(){var mx=0;rbRows().forEach(function(tr){var c=tr.querySelector('.rbh'),n=tr.querySelector('.rbnum');if(c.checked&&n.value)mx=Math.max(mx,parseInt(n.value,10)||0)});
 var k=0;rbRows().forEach(function(tr){var c=tr.querySelector('.rbh'),n=tr.querySelector('.rbnum');if(c.checked){k++;if(!n.value)n.value=++mx}else n.value='';n.disabled=!c.checked;tr.style.opacity=c.checked?1:.55});
 var sts=rbStages();document.getElementById('rb-sum').innerHTML=sts.length?sts.map(function(s,i){return '<b>Stufe '+(i+1)+':</b> '+s.join(', ')}).join(' &nbsp;→&nbsp; '):'';
var pl=document.getElementById('rb-plan').checked,b=document.getElementById('rb-go');b.textContent=(pl?'Planen':'Jetzt neu starten')+' ('+k+(sts.length>1?' in '+sts.length+' Stufen':'')+')';b.disabled=!k}
function rbSubmit(f){var sts=rbStages();if(!sts.length)return false;
 if(document.getElementById('rb-plan').checked){var w=document.getElementById('rb-when').value;if(!w){alert('Bitte Datum und Uhrzeit angeben.');return false}
  if(new Date(w)<=new Date()){alert('Der Zeitpunkt liegt in der Vergangenheit.');return false}return true}
 return confirm('Jetzt in Stufen neu starten?\\n\\n'+sts.map(function(s,i){return 'Stufe '+(i+1)+': '+s.join(', ')}).join('\\n'))}
</script>
<dialog id="dlg-upd"><form method="post" action="/massen" onsubmit="return updSubmit(this)"><input type="hidden" name="csrf" value="{{csrf}}"><input type="hidden" name="kind" value="update"><input type="hidden" name="pick" value="1">
<h2 style="margin:0 0 4px;color:var(--text)">Updates installieren{% if admin %} <button type="button" class="small" style="float:right" title="Stufen, Nacheinander-Gruppen und „nur einzeln“ festlegen" onclick="document.getElementById('dlg-updopt').showModal()">&#9881; Update-Optionen</button>{% endif %}</h2>
<div class="small mut" style="margin-bottom:8px">Maschinen mit offenen Updates{{ ' (aktueller Filter)' if (grp or loc or stat or updf) }} · ohne Neustart · <a href="#" onclick="updAll(true);return false">alle</a> · <a href="#" onclick="updAll(false);return false">keine</a></div>
<div style="max-height:52vh;overflow:auto;border:1px solid var(--line);border-radius:8px"><table class="dlg">
{% for r in upd_rows %}{% set u = r.st.upd %}<tr><td style="width:1%"><input type="checkbox" class="updh" name="host" value="{{ r.name }}" id="uh-{{ loop.index }}" {{ 'disabled' if r.run else ('' if r.no_mass else 'checked') }} onchange="updCount()"></td>
<td><label for="uh-{{ loop.index }}" class="plain"><b>{{ r.display or r.name }}</b>{% if r.run %} <a class="st-run small" href="/laeufe/{{ r.run.id }}" title="seit {{ r.run.start[11:16] }}">{{ 'Update läuft bereits' if r.run.what == 'Update läuft' else r.run.what }}</a>{% elif r.no_mass %} <span class="st-warn small">nur einzeln</span>{% endif %}</label><div class="mut small">&#128205; {{ r.location }}{% set o = updopt.get(r.name, {}) %}{% if (o.st or 1) > 1 %} · Stufe {{ o.st }}{% endif %}{% if o.after %} · nach {{ udisp.get(o.after, o.after) }}{% endif %}</div></td>
<td><span class="tag {{ r.group }}">{{ r.group }}</span></td>
<td class="small" style="white-space:nowrap"><span class="st-warn">{{ u.count }} Update{{ 's' if u.count != 1 }}</span>{% if u.security %}<div class="st-err">{{ u.security }} Sicherheit</div>{% endif %}</td></tr>{% endfor %}
</table></div><div class="small" id="upd-sum" style="margin-top:8px"></div>
<div class="when"><label class="plain"><input type="radio" name="mode" value="jetzt" checked onchange="updCount()"> sofort starten</label>
{% if can.plan %}<label class="plain"><input type="radio" name="mode" value="plan" id="upd-plan" onchange="updCount()"> geplant am</label>{% else %}<input type="radio" id="upd-plan" hidden disabled>{% endif %}
<input type="datetime-local" name="when" id="upd-when" {{ '' if can.plan else 'hidden' }} min="{{ now_min }}" style="width:auto" onfocus="document.getElementById('upd-plan').checked=true;updCount()" onchange="document.getElementById('upd-plan').checked=true;updCount()"></div>
<div class="hint">Geplante Läufe stehen oben auf der Startseite und lassen sich dort wieder löschen.</div>
<p style="text-align:right;margin:12px 0 0"><button type="button" onclick="this.closest('dialog').close()">Abbrechen</button> <button class="acc" id="upd-go">Installieren</button></p>
</form></dialog>
<script>
function updAll(v){document.querySelectorAll('.updh:not(:disabled)').forEach(function(c){c.checked=v});updCount()}
var UPO={{ updopt|tojson }},UDISP={{ udisp|tojson }};
function updPlan(names){var st={};names.forEach(function(n){var o=UPO[n]||{},k=Math.max(1,parseInt(o.st,10)||1),g=(o.seq||'').trim().toLowerCase(),s=st[k]=st[k]||{par:[],seq:{}};
  if(g)(s.seq[g]=s.seq[g]||[]).push(n);else s.par.push(n)});
 return Object.keys(st).map(Number).sort(function(a,b){return a-b}).map(function(k){var s=st[k],lanes=[];
  Object.keys(s.seq).forEach(function(g){var ns=s.seq[g].slice().sort(function(a,b){var pa=(UPO[a]||{}).pos,pb=(UPO[b]||{}).pos;return (pa==null?9999:pa)-(pb==null?9999:pb)});
   if(ns.length>1)lanes.push(ns);else s.par.push(ns[0])});return {par:s.par,seq:lanes}})}
function updPlanText(pl,sep,html){var d=function(n){var t=UDISP[n]||n;return html?t.replace(/&/g,'&amp;').replace(/</g,'&lt;'):t};
 return pl.map(function(s,i){return (pl.length>1?(html?'<b>Stufe '+(i+1)+':</b> ':'Stufe '+(i+1)+': '):'')+s.par.map(d).concat(s.seq.map(function(l){return '('+l.map(d).join(' → ')+')'})).join(' + ')}).join(sep)}
function updNames(){return [].slice.call(document.querySelectorAll('.updh:checked')).map(function(c){return c.value})}
function updCount(){var n=document.querySelectorAll('.updh:checked').length,pl=document.getElementById('upd-plan').checked,b=document.getElementById('upd-go');
 var p=updPlan(updNames()),ord=p.length>1||p.some(function(s){return s.seq.length});
 document.getElementById('upd-sum').innerHTML=ord?'<span class="mut">Ablauf laut Update-Optionen – (…) = nacheinander:</span><br>'+updPlanText(p,' &nbsp;→&nbsp; ',true):(n>1?'<span class="mut">alle gleichzeitig</span>':'');
 b.textContent=(pl?'Planen':'Jetzt installieren')+' ('+n+(p.length>1?' in '+p.length+' Stufen':'')+')';b.disabled=!n}
function updSubmit(f){var n=f.querySelectorAll('.updh:checked').length;if(!n)return false;
 var p=updPlan(updNames()),ord=p.length>1||p.some(function(s){return s.seq.length});
 if(document.getElementById('upd-plan').checked){var w=document.getElementById('upd-when').value;
  if(!w){alert('Bitte Datum und Uhrzeit angeben.');return false}
  if(new Date(w)<=new Date()){document.getElementById('upd-when').setCustomValidity('Zeitpunkt liegt in der Vergangenheit');document.getElementById('upd-when').reportValidity();document.getElementById('upd-when').setCustomValidity('');return false}
  return true}
 return confirm('Updates jetzt auf '+n+' Maschine(n) installieren (ohne Neustart)?'+(ord?'\\n\\n'+updPlanText(p,'\\n'):''))}
</script>
{% if admin %}<dialog id="dlg-updopt"><form method="post" action="/update-optionen"><input type="hidden" name="csrf" value="{{csrf}}">
<h2 style="margin:0 0 4px;color:var(--text)">Update-Optionen</h2>
<div class="small mut" style="margin-bottom:8px">Gilt für „Update alle“ und geplante Updates.
<b>Stufe</b>: kleinere Zahl zuerst – die nächste Stufe startet erst, wenn alle der vorigen fehlerfrei fertig sind (Abhängigkeit).
<b>Nach</b>: die Maschine wird erst aktualisiert, wenn die gewählte fertig ist – nie gleichzeitig, und sie übernimmt deren Stufe. Verbundene Maschinen bilden eine Kette (z. B. Dionysos nach Herakles); schlägt eine fehl, folgen die übrigen nicht.
<b>Nur einzeln</b>: bei „Update alle“ nicht vorausgewählt (z. B. Docker-Host).</div>
<div style="max-height:56vh;overflow:auto;border:1px solid var(--line);border-radius:8px"><table class="dlg" id="uo-list">
<tr><th>Maschine</th><th></th><th>Stufe</th><th>Nach</th><th>Nur einzeln</th></tr>
{% for r in opt_rows %}{% set o = updopt.get(r.name, {}) %}<tr><td><input type="hidden" name="n" value="{{ r.name }}"><b>{{ r.display or r.name }}</b><div class="mut small">&#128205; {{ r.location }}</div></td>
<td><span class="tag {{ r.group }}">{{ r.group }}</span></td>
<td style="width:1%"><input type="number" class="uo-st" data-n="{{ r.name }}" onchange="uoStage(this)" name="st_{{ r.name }}" min="1" max="99" value="{{ o.st or 1 }}" style="width:58px;padding:4px 6px" title="Stufe – kleinere Zahl zuerst"></td>
<td style="width:1%"><select class="uo-af" data-n="{{ r.name }}" name="after_{{ r.name }}" style="width:220px;padding:4px 6px" title="erst nach dieser Maschine aktualisieren (nie gleichzeitig)" onchange="uoAfter(this)"><option value="">– gleichzeitig erlaubt –</option>{% for x in opt_rows if x.name != r.name %}<option value="{{ x.name }}" {{ 'selected' if o.after == x.name }}>nach {{ udisp.get(x.name, x.name) }}</option>{% endfor %}</select></td>
<td style="width:1%;text-align:center"><input type="checkbox" name="nm_{{ r.name }}" value="1" style="width:auto" {{ 'checked' if r.no_mass }}></td></tr>{% endfor %}
</table></div>
<p style="text-align:right;margin:12px 0 0"><button type="button" onclick="this.closest('dialog').close()">Abbrechen</button> <button class="acc">Speichern</button></p>
</form></dialog>
<script>
function uoEl(c,n){return document.querySelector('#uo-list .'+c+'[data-n="'+CSS.escape(n)+'"]')}
function uoAfter(s){var p=s.value&&uoEl('uo-st',s.value);if(p){var me=uoEl('uo-st',s.dataset.n);me.value=p.value;uoStage(me)}}
function uoStage(inp,seen){seen=seen||{};if(seen[inp.dataset.n])return;seen[inp.dataset.n]=1;
 document.querySelectorAll('#uo-list .uo-af').forEach(function(s){if(s.value==inp.dataset.n){var c=uoEl('uo-st',s.dataset.n);c.value=inp.value;uoStage(c,seen)}})}
if(location.hash=='#upd'){history.replaceState(null,'',location.pathname+location.search);var _u=document.getElementById('dlg-upd');if(_u){_u.showModal();updCount()}}
</script>{% endif %}
{% if running %}<div class="flash ok">Läuft gerade: {% for r in running %}<a href="/laeufe/{{r.id}}">{{ r.title }}</a>{% if not loop.last %}, {% endif %}{% endfor %} – Seite aktualisiert sich selbst.</div>{% endif %}
<table class="auto"><tr><th><select class="thsel{{ ' on' if stat }}" onchange="location=this.value" title="nach Status filtern">
 <option value="{{ qs(gruppe=grp, standort=loc, updates=updf) }}">Status: alle</option>
 {% for k, v in slabels.items() %}<option value="{{ qs(gruppe=grp, standort=loc, status=k, updates=updf) }}" {{ 'selected' if stat==k }}>{{ v }} ({{ scounts[k] }})</option>{% endfor %}
</select></th><th>Name</th><th>Standort</th><th>Gruppe</th><th>Adresse</th><th style="min-width:200px">Betriebssystem</th><th style="white-space:nowrap;min-width:90px">CPU / RAM</th><th>Laufzeit</th><th><select class="thsel{{ ' on' if updf }}" onchange="location=this.value" title="nach Updates filtern">
 <option value="{{ qs(gruppe=grp, standort=loc, status=stat) }}">Updates: alle</option>
 {% for k, v in ulabels.items() %}<option value="{{ qs(gruppe=grp, standort=loc, status=stat, updates=k) }}" {{ 'selected' if updf==k }}>{{ v }} ({{ ucounts[k] }})</option>{% endfor %}
</select></th><th style="white-space:nowrap">Update-Aktion</th><th style="white-space:nowrap">Letzter Kontakt</th><th>Aktionen</th></tr>
{% for r in rows %}<tr class="{{ '' if r.enabled else 'off' }}{{ ' locstart' if not loop.first and r.location != loop.previtem.location }}">
<td>{% if not r.enabled %}<span class="dot"></span><span class="mut small">inaktiv</span>
 {% elif r.st.ping_time %}<span class="dot {{ 'ok' if r.st.ping_ok else 'err' }}"></span><span class="small {{ 'st-ok' if r.st.ping_ok else 'st-err' }}">{{ 'erreichbar' if r.st.ping_ok else 'Fehler' }}</span>
 {% else %}<span class="dot"></span><span class="mut small">unbekannt</span>{% endif %}</td>
<td style="white-space:nowrap"><a href="/maschine/{{ r.name }}"><b>{{ r.display or r.name }}</b></a>{% if r.notes %}<div class="mut small" style="white-space:normal">{{ r.notes }}</div>{% endif %}</td>
<td style="white-space:nowrap">&#128205; {{ r.location }}</td>
<td><span class="tag {{ r.group }}">{{ r.group }}</span></td>
<td>{% if not r.addrs %}–{% elif r.addrs|length == 1 %}{{ r.addrs[0] }}{% if r.port %}<span class="mut small">:{{ r.port }}</span>{% endif %}
 {% else %}{% set via = r.st.via %}{% for a in r.addrs %}<div class="{{ '' if via and via.ok and via.addr == a else 'mut small' }}">{{ a }}{% if loop.first and r.port %}<span class="mut small">:{{ r.port }}</span>{% endif %}{% if via and via.ok and via.addr == a %} <span class="st-ok small" title="zuletzt erreicht {{ via.time }}">&#10003; aktiv</span>{% endif %}</div>{% endfor %}
 {% if via and not via.ok %}<div class="st-err small">keine Adresse erreichbar ({{ via.time[11:16] }})</div>{% endif %}{% endif %}<div class="mut small">{{ r.prof }}{% if r.user %} · {{ r.user }}{% endif %}{% if not r.prof_own %} <i>(Standard)</i>{% endif %}</div></td>
<td style="min-width:200px">{{ (r.sum.os or '–')|replace('Microsoft ', '') }}{% if r.sum.kernel %}<div class="mut small">{{ r.sum.kernel }}</div>{% endif %}</td>
<td style="white-space:nowrap">{% if r.sum.cpu %}{{ r.sum.cpu }} vCPU<div class="mut small">{{ r.sum.ram }}</div>{% else %}–{% endif %}</td>
<td>{{ r.sum.uptime or '–' }}</td>
<td class="small" style="white-space:nowrap"><div>{% if r.lastfail and not r.run %}<div style="margin-bottom:4px;white-space:normal;max-width:260px"><a class="st-err" href="/laeufe/{{ r.lastfail.id }}">&#10007; {{ r.lastfail.what }} {{ r.lastfail.time }} {{ r.lastfail.verb }}</a>{% if r.lastfail.why and r.lastfail.why != 'abgebrochen' %}<div class="st-err" style="opacity:.8">{{ r.lastfail.why }}</div>{% endif %}</div>{% endif %}{% if r.run %}<div style="margin-bottom:4px"><a class="st-run" href="/laeufe/{{ r.run.id }}" title="seit {{ r.run.start }}"><span class="spin">&#10227;</span> {{ r.run.what }}…</a></div>{% endif %}{% set u = r.st.upd %}{% if not u %}<span class="mut">–</span>
 {% elif not u.ok %}<span class="st-err" title="{{ u.msg }}">Prüfung fehlgeschlagen</span>
 {% elif not u.count %}<span class="st-ok">&#10004; aktuell</span>
 {% else %}<a class="st-warn" href="/maschine/{{ r.name }}#updates">{{ u.count }} Update{{ 's' if u.count != 1 }}</a>{% if u.security %}<div class="st-err">davon {{ u.security }} Sicherheit</div>{% endif %}{% endif %}
 {% if u and u.reboot %}<div class="st-warn">Neustart nötig</div>{% endif %}
 {% if u and u.release and u.release.new %}<div style="color:#7cb7ff" title="aktuell: {{ u.release.cur }}">&#11014; {{ u.release.new }} verfügbar</div>{% endif %}
 {% if u %}<div class="mut" title="{{ u.stale or '' }}">{{ u.time[:16] }}{% if u.stale %} *{% endif %}</div>{% endif %}
</div></td>
<td style="white-space:nowrap;width:1%">{% set pb = 'updates-installieren-' ~ r.group ~ '.yml' %}{% if r.enabled and r.address and pb in pbs and ((can.upd_check and u and u.ok and u.count) or (can.upd_install and u and u.ok and u.count) or (can.reboot and u and u.reboot) or (admin and u and u.release and u.release.new)) %}
 <div style="white-space:nowrap;text-align:center"><div><form class="inl" method="post" action="/playbook/start"><input type="hidden" name="csrf" value="{{csrf}}"><input type="hidden" name="playbook" value="{{ pb }}"><input type="hidden" name="target" value="{{ r.name }}"><input type="hidden" name="check" value="1"><button title="Probelauf: zeigt, was installiert würde" {{ '' if (can.upd_check and u and u.ok and u.count) else 'hidden' }}>Update Check</button></form>
 {% if u and u.ok and u.count and can.upd_install %}<form class="inl" method="post" action="/playbook/start" onsubmit="return confirm('{{ u.count }} Update(s) auf {{ r.display or r.name }} jetzt installieren?{{ ' (Windows: kann dauern, Programme vorher schließen)' if r.group == 'windows' }}')"><input type="hidden" name="csrf" value="{{csrf}}"><input type="hidden" name="playbook" value="{{ pb }}"><input type="hidden" name="target" value="{{ r.name }}"><button class="acc" title="Updates installieren (ohne Neustart)">Update</button></form>{% endif %}
 {% if u and u.reboot and can.reboot %}<form class="inl" method="post" action="/neustart" onsubmit="return confirm('{{ r.display or r.name }} jetzt neu starten?{{ ' ACHTUNG: Docker-Host bzw. nur-einzeln-Maschine – dabei sind alle Dienste darauf weg, auch diese Seite.' if r.no_mass }}')"><input type="hidden" name="csrf" value="{{csrf}}"><input type="hidden" name="target" value="{{ r.name }}"><button class="danger" title="Maschine neu starten">Neustart</button></form>{% endif %}
 {% if admin and u and u.release and u.release.new and r.group == 'linux' and 'pve' not in (r.sum.kernel or '') %}<form class="inl" method="post" action="/upgrade" onsubmit="return confirm('Distributions-Upgrade von {{ r.display or r.name }} auf {{ u.release.new }} starten?\\n\\nVORHER einen Snapshot bzw. ein Backup machen!\\nDauert 20–60 Minuten, die Maschine startet dabei neu und ist zeitweise nicht erreichbar.')"><input type="hidden" name="csrf" value="{{csrf}}"><input type="hidden" name="target" value="{{ r.name }}"><button style="background:#1f3b63;border-color:#2f5b93" title="auf {{ u.release.new }} aktualisieren">Upgrade</button></form>{% endif %}</div>{% if r.no_mass %}<div class="mut" title="wird bei „Update alle“ ausgelassen">nur einzeln</div>{% endif %}</div>{% endif %}</td>
<td class="small" style="white-space:nowrap" title="{{ r.st.ping_time or '' }}">{% if r.st.ping_time %}{{ r.st.ping_time[8:10] }}.{{ r.st.ping_time[5:7] }}. {{ r.st.ping_time[11:16] }}{% else %}–{% endif %}{% if r.st.ping_msg and not r.st.ping_ok %}<div class="st-err" style="white-space:normal;max-width:220px">{{ r.st.ping_msg }}</div>{% endif %}</td>
<td style="white-space:nowrap">{% if r.enabled and r.address %}
 {% if can.ping %}<form class="inl" method="post" action="/aktion"><input type="hidden" name="csrf" value="{{csrf}}"><input type="hidden" name="kind" value="ping"><input type="hidden" name="target" value="{{ r.name }}"><button>Ping</button></form>{% endif %}
 {% if can.facts %}<form class="inl" method="post" action="/aktion"><input type="hidden" name="csrf" value="{{csrf}}"><input type="hidden" name="kind" value="facts"><input type="hidden" name="target" value="{{ r.name }}"><button>Info</button></form>{% endif %}
 {% if can.upd_check %}<form class="inl" method="post" action="/aktion"><input type="hidden" name="csrf" value="{{csrf}}"><input type="hidden" name="kind" value="updates"><input type="hidden" name="target" value="{{ r.name }}"><button title="Updates suchen (installiert nichts)">Updates</button></form>{% endif %}{% endif %}
 <a class="btn" href="/maschine/{{ r.name }}">Details</a></td></tr>{% endfor %}
</table></div>{% endblock %}"""

MACHINE = """{% extends "base.html" %}{% block title %}{{ (h.display or name) if name else 'Neue Maschine' }}{% endblock %}{% block body %}
<h1>{{ (h.display or name) if name else 'Neue Maschine' }} {% if name %}{% if h.display %}<span class="mut small">{{ name }}</span> {% endif %}<span class="tag {{h.group}}">{{h.group}}</span> <span class="tag">&#128205; {{ h.location }}</span>{% endif %}</h1>
{% if name %}<div class="grid top">
<div class="card"><h2 style="margin-top:0">Status</h2>
 {% if st.ping_time %}<span class="dot {{ 'ok' if st.ping_ok else 'err' }}"></span>{{ 'erreichbar' if st.ping_ok else st.ping_msg }}<div class="mut small">{{ st.ping_time }}</div>{% else %}<span class="mut">noch nie geprüft</span>{% endif %}
 <div class="mut small">Info Device: {{ st.facts_time or 'noch keine' }}</div>
 {% if st.via %}<div class="small {{ 'mut' if st.via.ok else 'st-err' }}">{{ ('zuletzt erreicht über ' ~ st.via.addr) if st.via.ok else 'keine der Adressen erreichbar' }} ({{ st.via.time }})</div>{% endif %}
 <p>{% if h.enabled and h.address %}
 {% if can.ping %}<form class="inl" method="post" action="/aktion"><input type="hidden" name="csrf" value="{{csrf}}"><input type="hidden" name="kind" value="ping"><input type="hidden" name="target" value="{{ name }}"><button>Ping</button></form>{% endif %}
 {% if can.facts %}<form class="inl" method="post" action="/aktion"><input type="hidden" name="csrf" value="{{csrf}}"><input type="hidden" name="kind" value="facts"><input type="hidden" name="target" value="{{ name }}"><button>Info Device</button></form>{% endif %}{% endif %}</p></div>
<div class="card"><h2 style="margin-top:0">System</h2>{% if admin %}<div class="small mut">Zugang: {{ plabel }}</div>{% endif %}{% if s %}
 <div>{{ s.os }}</div><div class="mut small">{{ s.hostname }}</div>
 <div class="small">Kernel {{ s.kernel }} · {{ s.arch }} · {{ s.virt }}</div>
 <div class="small">{{ s.cpu }} vCPU · {{ s.ram }} RAM · läuft seit {{ s.uptime }}</div>
 <div class="small mut">IPs: {{ s.ips }}</div>{% else %}<span class="mut">Noch keine Infos – „Info Device“ drücken.</span>{% endif %}</div>
{% if can.upd_check or can.upd_install %}<div class="card"><h2 style="margin-top:0">{{ 'Playbook ausführen' if admin else 'Updates installieren' }}</h2>
 {% if playbooks and h.enabled and h.address %}<form method="post" action="/playbook/start"><input type="hidden" name="csrf" value="{{csrf}}">
 <input type="hidden" name="target" value="{{ name }}"><select name="playbook">{% for pb in playbooks %}<option {{ 'selected' if pb == pb_default }}>{{pb}}</option>{% endfor %}</select>
 {% if can.upd_install %}<label><input type="checkbox" name="check" value="1" style="width:auto" checked> nur Probelauf (--check)</label>{% else %}<input type="hidden" name="check" value="1"><div class="mut small">nur Probelauf (--check) erlaubt</div>{% endif %}
 <p><button class="acc">Starten</button></p></form>{% else %}<span class="mut">{{ 'Maschine inaktiv oder ohne Adresse.' if playbooks else 'Kein Playbook für ' ~ h.group ~ ' vorhanden.' }}</span>{% endif %}</div>{% endif %}
</div>
<div class="card" id="updates"><h2 style="margin-top:0">Updates</h2>{% set u = st.upd %}
 {% if not u %}<span class="mut">Noch nicht geprüft.</span>
 {% elif not u.ok %}<span class="st-err">Prüfung fehlgeschlagen: {{ u.msg }}</span><div class="mut small">{{ u.time }}</div>
 {% else %}<div>{% if not u.count %}<span class="st-ok">&#10004; Alles aktuell</span>{% else %}<b class="st-warn">{{ u.count }} Update{{ 's' if u.count != 1 }} verfügbar</b>{% if u.security %} · <span class="st-err">davon {{ u.security }} Sicherheit</span>{% endif %}{% endif %}
 {% if u.reboot %} · <span class="st-warn">Neustart nötig</span>{% endif %}</div>
 <div class="mut small">Geprüft {{ u.time }} über {{ u.pm }}{% if u.stale %} · letzter Versuch {{ u.stale }}{% endif %}</div>
 {% if u.release %}<div class="small" style="margin-top:4px">Version: {{ u.release.cur or s.os }}{% if u.release.new %} · <b style="color:#7cb7ff">&#11014; {{ u.release.new }} verfügbar</b> <span class="mut">(Distributions-Upgrade, nicht in den normalen Updates enthalten)</span>
 {% if admin and h.group == 'linux' and 'pve' not in (s.kernel or '') and h.enabled and h.address %}<form class="inl" method="post" action="/upgrade" onsubmit="return confirm('Distributions-Upgrade auf {{ u.release.new }} starten?\\n\\nVORHER einen Snapshot bzw. ein Backup machen!\\nDauert 20–60 Minuten, die Maschine startet dabei neu.')"><input type="hidden" name="csrf" value="{{csrf}}"><input type="hidden" name="target" value="{{ name }}"><button style="background:#1f3b63;border-color:#2f5b93">Upgrade auf {{ u.release.new }}</button></form>{% endif %}{% else %} · <span class="st-ok">neueste Version</span>{% endif %}</div>{% endif %}
 {% if u.warn %}<div class="st-warn small">{{ u.warn }}</div>{% endif %}
 {% if (u.get('items') or []) %}<details {{ 'open' if (u.get('items') or [])|length <= 15 }} style="margin-top:8px"><summary class="mut">Liste ({{ (u.get('items') or [])|length }})</summary>
 <table style="margin-top:6px"><tr><th>Paket / Update</th><th>Installiert</th><th>Neu</th><th></th></tr>
 {% for i in (u.get('items') or []) %}<tr><td>{{ i.name }}</td><td class="small mut">{{ i.from }}</td><td class="small">{{ i.to }}</td><td>{% if i.sec %}<span class="tag sec">Sicherheit</span>{% endif %}</td></tr>{% endfor %}</table></details>{% endif %}
 {% endif %}
 {% if h.enabled and h.address and can.upd_check %}<form method="post" action="/aktion" style="margin-top:10px"><input type="hidden" name="csrf" value="{{csrf}}"><input type="hidden" name="kind" value="updates"><input type="hidden" name="target" value="{{ name }}"><button>Updates prüfen</button> <span class="mut small">sucht nur – installiert wird mit einem Playbook (z. B. updates-installieren-{{ h.group }}.yml)</span></form>{% endif %}
</div>{% endif %}
{% if plan %}<div class="card"><h2 style="margin-top:0">Netzplan</h2><table><tr><th>IP</th><th>Hostname</th><th>MAC</th><th>Typ</th><th>Funktion</th></tr>
{% for e in plan %}<tr{% if e.kind == 'alt' %} style="text-decoration:line-through;opacity:.6"{% endif %}><td><a href="/netzplan?ip={{ e.ip }}#ip-{{ e.ip }}">{{ e.ip }}</a>{% if e.conflict %} <span class="tag sec">Konflikt</span>{% endif %}</td><td>{{ e.name }}</td>
<td style="font-family:ui-monospace,Consolas,monospace">{{ e.mac }}{% if e.mac_fake %} <span class="tag">fiktiv</span>{% endif %}</td><td>{{ kinds[e.kind] }}{% if e.new_ip %} → {{ e.new_ip }}{% endif %}</td><td>{{ e.func }}</td></tr>{% endfor %}</table>
<div class="hint">Bearbeiten im <a href="/netzplan?ip={{ plan[0].ip }}#ip-{{ plan[0].ip }}">Netzplan</a> – eine geänderte IP wird hier in die Adresse übernommen und umgekehrt.</div></div>{% endif %}
{% if admin %}<div class="card"><h2 style="margin-top:0">{{ 'Bearbeiten' if name else 'Anlegen' }}</h2>
<form method="post"><input type="hidden" name="csrf" value="{{csrf}}"><div class="grid">
 <div><label>Anzeigename (frei wählbar)</label><input name="display" value="{{ h.display or h.name }}" placeholder="z. B. Webserver – Büro" required></div>
 <div><label>Technischer Name für Ansible {{ '' if name else '(leer = automatisch)' }}</label><input name="name" value="{{ h.name }}" placeholder="wird aus dem Anzeigenamen gebildet" pattern="[A-Za-z0-9][A-Za-z0-9._-]{0,62}" title="nur Buchstaben, Ziffern, Punkt, Minus, Unterstrich"></div>
 <div><label>Adresse(n) – IP oder DNS, mehrere mit Komma (z. B. LAN, WLAN)</label><input name="address" value="{{ h.address }}" placeholder="192.168.1.10, 192.168.1.11"></div>
 <div><label>Gruppe</label><select name="group">{% for g in groups %}<option {{ 'selected' if h.group==g }}>{{g}}</option>{% endfor %}</select></div>
 <div><label>Standort</label><select name="location">{% for l in locations %}<option {{ 'selected' if h.location==l }}>{{l}}</option>{% endfor %}</select></div>
 <div><label>Zugangsprofil</label><select name="profile"><option value="">Standard der Gruppe</option>
  {% for x in profiles.profiles %}<option value="{{x.id}}" {{ 'selected' if h.profile==x.id }}>{{ x.name }} ({{ x.type }})</option>{% endfor %}</select></div>
 <div><label>Benutzer (leer = aus dem Profil)</label><input name="user" value="{{ h.user }}"></div>
 <div><label>Port (SSH 22 / WinRM 5985)</label><input name="port" type="number" value="{{ h.port }}"></div>
 <div><label>Aktiv</label><input type="checkbox" name="enabled" value="1" style="width:auto" {{ 'checked' if h.enabled }}></div>
 <div><label><input type="checkbox" name="no_mass" value="1" style="width:auto" {{ 'checked' if h.no_mass }}> Nicht bei „Update alle“</label><div class="hint">nur einzeln aktualisieren (z. B. Docker-Host, Domänencontroller)</div></div>
</div><label>Notiz</label><input name="notes" value="{{ h.notes }}">
<p><button class="acc">Speichern</button></p></form>
{% if name %}<form method="post" onsubmit="return confirm('{{name}} wirklich löschen?')"><input type="hidden" name="csrf" value="{{csrf}}">
<input type="hidden" name="delete" value="1"><button class="danger">Maschine löschen</button></form>{% endif %}</div>{% endif %}
{% if name and runs %}<h2>Letzte Läufe</h2><table><tr><th>Start</th><th>Lauf</th><th>Status</th></tr>
{% for r in runs %}<tr><td class="small">{{r.start}}</td><td><a href="/laeufe/{{r.id}}">{{r.title}}</a></td>
<td class="{{ 'st-ok' if r.status=='ok' else ('st-run' if r.status=='laeuft' else 'st-err') }}">{{ 'läuft' if r.status=='laeuft' else r.status }}</td></tr>{% endfor %}</table>{% endif %}
{% if f %}<h2>Alle Device-Infos</h2><details><summary class="mut">anzeigen ({{ f|length }} Einträge)</summary><pre>{{ facts_json }}</pre></details>{% endif %}
{% endblock %}"""

PLAYBOOKS = """{% extends "base.html" %}{% block title %}Playbooks{% endblock %}{% block body %}
<h1>Playbooks</h1><div class="grid top" style="grid-template-columns:280px 1fr">
<div class="card"><h2 style="margin-top:0">Dateien</h2>
{% for i in items %}<div><a href="/playbooks?datei={{i}}">{{ i }}</a></div>{% else %}<span class="mut">keine</span>{% endfor %}
<p><a class="btn" href="/playbooks?datei=neu.yml">+ Neues Playbook</a></p></div>
<div class="card">{% if edit %}<form method="post"><input type="hidden" name="csrf" value="{{csrf}}">
<label>Dateiname</label><input name="filename" value="{{ edit }}">
<label>Inhalt (YAML)</label><textarea name="content" rows="26">{{ content }}</textarea>
<p><button class="acc">Speichern</button></p></form>
{% if edit in items %}<form method="post" action="/playbook/start"><input type="hidden" name="csrf" value="{{csrf}}">
<input type="hidden" name="playbook" value="{{edit}}"><div class="bar"><span class="mut">Ausführen auf</span>
<select name="target" style="width:auto"><option value="all">alle</option>{% for g in groups %}<option>{{g}}</option>{% endfor %}</select>
<label style="margin:0"><input type="checkbox" name="check" value="1" style="width:auto" checked> Probelauf</label>
<button class="acc">Starten</button></div></form>
<form method="post" onsubmit="return confirm('{{edit}} löschen?')"><input type="hidden" name="csrf" value="{{csrf}}">
<input type="hidden" name="filename" value="{{edit}}"><input type="hidden" name="delete" value="1"><button class="danger">Löschen</button></form>{% endif %}
{% else %}<span class="mut">Links ein Playbook wählen oder ein neues anlegen. Einzelne Maschinen startest du auf ihrer Detailseite.</span>{% endif %}</div></div>{% endblock %}"""

RUNS = """{% extends "base.html" %}{% block title %}Läufe{% endblock %}
{% block head %}<meta http-equiv="refresh" content="10">{% endblock %}{% block body %}
<h1>Läufe</h1><table><tr><th>Start</th><th>Ende</th><th>Lauf</th><th>Ziel</th><th>Status</th></tr>
{% for r in runs %}<tr><td class="small">{{r.start}}</td><td class="small">{{r.end or ''}}</td><td><a href="/laeufe/{{r.id}}">{{r.title}}</a></td><td>{{r.target}}</td>
<td class="{{ 'st-ok' if r.status=='ok' else ('st-run' if r.status=='laeuft' else 'st-err') }}">{{ 'läuft' if r.status=='laeuft' else r.status }}</td></tr>
{% else %}<tr><td colspan="5" class="mut">noch keine Läufe</td></tr>{% endfor %}</table>{% endblock %}"""

RUN = """{% extends "base.html" %}{% block title %}Lauf{% endblock %}
{% block head %}{% if r.status=='laeuft' %}<meta http-equiv="refresh" content="3">{% endif %}{% endblock %}{% block body %}
<h1>{{ r.title }}</h1><p class="mut">Start {{ r.start }}{% if r.end %} · Ende {{ r.end }}{% endif %} · Status
<b class="{{ 'st-ok' if r.status=='ok' else ('st-run' if r.status=='laeuft' else 'st-err') }}">{{ 'läuft' if r.status=='laeuft' else r.status }}</b></p>
{% if probs %}<div class="errbox"><b>Was ist schiefgelaufen?</b><ul>{% for x in probs %}<li>{% if x.host %}<b>{{ x.host }}</b> {{ x.kind }}{% if x.task %} bei „{{ x.task }}“{% endif %}:<br>{% endif %}<span>{{ x.msg }}</span></li>{% endfor %}</ul></div>{% endif %}
<pre class="log">{% for c, l in lines %}{% if c %}<span class="{{ c }}">{{ l }}</span>{% else %}{{ l }}{% endif %}
{% else %}…{% endfor %}</pre><p>{% if back %}<a class="btn acc" href="/maschine/{{ back.name }}">Zurück zu {{ back.display or back.name }}</a> {% endif %}<a class="btn" href="/">Zur Maschinenliste</a></p>{% endblock %}"""

SETTINGS = """{% extends "base.html" %}{% block title %}Einstellungen{% endblock %}{% block body %}
<h1>Einstellungen</h1>
<div class="card"><h2 style="margin-top:0">SSH-Schlüssel für Linux</h2>
<p class="mut">Diesen öffentlichen Schlüssel auf jeder Linux-Maschine beim Benutzer <code>ansible-ui</code> in <code>~/.ssh/authorized_keys</code> eintragen – der Befehl dafür steht unten unter „Maschine vorbereiten › Linux“, Schritt 3:</p>
<pre class="cp">{{ pub }}</pre></div>
<div class="card" id="vorbereiten"><h2 style="margin-top:0">Maschine vorbereiten</h2>
<p class="mut small">Einmal auf jeder neuen Maschine ausführen, bevor sie hier angelegt wird. Die Freigaben gelten nur für das eigene Subnetz und die Netze unten – dort muss die Adresse enthalten sein, von der die Ansible-UI zugreift.</p>
<form method="post"><input type="hidden" name="csrf" value="{{csrf}}"><input type="hidden" name="form" value="prep"><div class="grid">
<div style="grid-column:span 2"><label>Netze für die Freigaben (CIDR, Komma-getrennt)</label><input name="fw_net" value="{{ conf.fw_net or '' }}" placeholder="{{ fwn }}"></div>
<div><button>Speichern</button></div></div></form>
{% if not conf.fw_net %}<p class="small st-warn">Noch nicht festgelegt – unten steht vorläufig „{{ fwn }}“{{ ' (aus dem ersten Standort)' if fwn != '192.168.1.0/24' }}.</p>{% endif %}
<details><summary><b>Windows</b> – PowerShell als Administrator</summary>
<p class="small">1. Ping freischalten:</p>
<pre class="cp">New-NetFirewallRule -DisplayName "Ping (Ansible)" -Direction Inbound -Protocol ICMPv4 -IcmpType 8 -RemoteAddress LocalSubnet, {{ fwn }} -Action Allow -Profile Any</pre>
<p class="small">2. WinRM (Port 5985 für Ansible) freischalten:</p>
<pre class="cp">New-NetFirewallRule -DisplayName "WinRM (Ansible)" -Direction Inbound -Protocol TCP -LocalPort 5985 -RemoteAddress LocalSubnet, {{ fwn }} -Action Allow -Profile Any</pre>
<p class="small">3. WinRM selbst einschalten (einmalig), damit Ansible sich anmelden kann:</p>
<pre class="cp">Enable-PSRemoting -Force -SkipNetworkProfileCheck</pre>
<p class="small">4. Nur bei einem <i>lokalen</i> Konto, das nicht das eingebaute „Administrator“ ist (bei Domänenkonten nicht nötig) – sonst lehnt Windows die Anmeldung über das Netz mit eingeschränkten Rechten ab:</p>
<pre class="cp">New-ItemProperty -Path "HKLM:\\SOFTWARE\\Microsoft\\Windows\\CurrentVersion\\Policies\\System" -Name LocalAccountTokenFilterPolicy -Value 1 -PropertyType DWord -Force</pre>
<p class="mut small">Das Konto muss lokaler Administrator sein. Benutzer und Passwort kommen in ein Windows-Zugangsprofil (Verfahren meist <code>ntlm</code>, im Domänennetz auch <code>kerberos</code>). Test: Maschine anlegen und „Ping“.</p>
</details>
<details><summary><b>Linux</b> – als root bzw. mit <code>sudo</code></summary>
<p class="small">1. SSH-Server, Python und sudo installieren und SSH starten:</p>
<pre class="cp"># Debian / Ubuntu / Raspberry Pi OS
apt update && apt install -y openssh-server python3 sudo && systemctl enable --now ssh
# Fedora / RHEL / Rocky / Alma
dnf install -y openssh-server python3 sudo && systemctl enable --now sshd
# openSUSE
zypper install -y openssh python3 sudo && systemctl enable --now sshd</pre>
<p class="small">2. Benutzer <code>ansible-ui</code> anlegen, Passwort setzen (wird für sudo gebraucht) und sudo erlauben – die Gruppe (<code>sudo</code> bzw. <code>wheel</code>) wird selbst erkannt:</p>
<pre class="cp">id ansible-ui &gt;/dev/null 2&gt;&amp;1 || useradd -m -s /bin/bash ansible-ui
passwd ansible-ui
usermod -aG $(getent group sudo &gt;/dev/null && echo sudo || echo wheel) ansible-ui</pre>
<p class="small">3. Den SSH-Schlüssel von oben beim Benutzer <code>ansible-ui</code> eintragen (weiter als root):</p>
<pre class="cp">mkdir -p ~ansible-ui/.ssh && echo '{{ pub }}' &gt;&gt; ~ansible-ui/.ssh/authorized_keys && chown -R ansible-ui: ~ansible-ui/.ssh && chmod 700 ~ansible-ui/.ssh && chmod 600 ~ansible-ui/.ssh/authorized_keys</pre>
<p class="small">4. Nur falls eine Firewall aktiv ist – SSH freigeben (Ping ist dort meist schon erlaubt):</p>
<pre class="cp"># ufw (Debian / Ubuntu)
{% for n in fwn_list %}ufw allow from {{ n }} to any port 22 proto tcp
{% endfor %}# firewalld (Fedora / RHEL / openSUSE)
{% for n in fwn_list %}firewall-cmd --permanent --add-rich-rule='rule family="ipv4" source address="{{ n }}" service name="ssh" accept'
{% endfor %}firewall-cmd --reload</pre>
<p class="mut small">Im Linux-Zugangsprofil als Benutzer <code>ansible-ui</code>, Anmeldung per Schlüssel und „sudo“ wählen, als sudo-Passwort das in Schritt 2 gesetzte Passwort eintragen. Geht nur <code>su</code> (Root-Passwort), stattdessen „su“ wählen. Test: Maschine anlegen und „Ping“.</p>
</details>
<script>
document.querySelectorAll('pre.cp').forEach(function(p){var b=document.createElement('button');b.type='button';b.className='small';b.textContent='Kopieren';b.style.cssText='float:right;margin:-4px -4px 0 8px';
b.onclick=function(){var ok=function(){b.textContent='Kopiert ✓';setTimeout(function(){b.textContent='Kopieren'},1500)};
var old=function(){var a=document.createElement('textarea');a.value=p.dataset.t;document.body.appendChild(a);a.select();document.execCommand('copy');a.remove();ok()};
if(navigator.clipboard&&window.isSecureContext){navigator.clipboard.writeText(p.dataset.t).then(ok,old)}else{old()}};
p.dataset.t=p.textContent;p.insertBefore(b,p.firstChild)})
</script></div>
<div class="card"><h2 style="margin-top:0">Zugangsprofile</h2>
<p class="mut small">Ein Profil beschreibt, wie Ansible sich anmeldet und wie es Rechte bekommt (z. B. Anmeldung als Benutzer, dann <code>su</code> zu root). Jede Maschine nutzt das Standardprofil ihrer Gruppe oder ein eigenes (auf ihrer Detailseite).</p>
<table><tr><th>Name</th><th>Typ</th><th>Zugang</th><th>Passwörter</th><th>Verwendet von</th><th></th></tr>
{% for x in sec.profiles %}<tr><td><b>{{ x.name }}</b>{% if sec.defaults[x.type]==x.id %} <span class="tag">Standard {{ x.type }}</span>{% endif %}</td>
<td><span class="tag {{x.type}}">{{ x.type }}</span></td><td>{{ label(x) }}</td>
<td class="small">{% if x.password %}Anmeldung ✓ {% endif %}{% if x.become_password %}{{ x.become }} ✓{% endif %}{% if not x.password and not x.become_password %}<span class="mut">–</span>{% endif %}</td>
<td class="small">{{ (used[x.id] or [])|join(', ') or '–' }}</td><td><a class="btn" href="/profil/{{x.id}}">Bearbeiten</a></td></tr>{% endfor %}</table>
<div class="bar" style="margin-top:12px"><a class="btn acc" href="/profil/neu?typ=linux">+ Linux-Profil</a><a class="btn acc" href="/profil/neu?typ=windows">+ Windows-Profil</a></div>
<form method="post"><input type="hidden" name="csrf" value="{{csrf}}"><input type="hidden" name="form" value="defaults"><div class="grid">
{% for g in groups %}<div><label>Standardprofil {{ g }}</label><select name="default_{{g}}">{% for x in sec.profiles if x.type==g %}<option value="{{x.id}}" {{ 'selected' if sec.defaults[g]==x.id }}>{{ x.name }}</option>{% endfor %}</select></div>{% endfor %}
<div><button>Standards speichern</button></div></div></form>
<p class="mut small">Passwörter werden nur im Daten-Volume (Datei mit Rechten 0600) gespeichert und nie wieder angezeigt.</p></div>
<div class="card" id="updates"><h2 style="margin-top:0">Update-Prüfung</h2>
<p class="mut small">Sucht auf allen aktiven Maschinen nach Updates und zeigt sie in der Spalte „Updates“ – installiert wird dabei nichts. Ist eine Maschine zur Prüfzeit aus, bleibt das letzte Ergebnis stehen (mit * markiert).</p>
<form method="post"><input type="hidden" name="csrf" value="{{csrf}}"><input type="hidden" name="form" value="updates"><div class="grid">
<div><label><input type="checkbox" name="upd_nightly" value="1" style="width:auto" {{ 'checked' if conf.upd_nightly }}> jede Nacht automatisch prüfen</label></div>
<div><label>Uhrzeit</label><input name="upd_time" type="time" value="{{ conf.upd_time }}"></div>
<div><button>Speichern</button></div></div></form>
<p class="mut small">{{ ('Zuletzt automatisch geprüft: ' ~ (conf.upd_last|de_date)) if conf.upd_last else 'Noch keine automatische Prüfung.' }}</p></div>
<div class="card" id="standorte"><h2 style="margin-top:0">Standorte</h2>
<p class="mut small">Reihenfolge = Reihenfolge in der Maschinenliste und im Netzplan. Die Netze kommen aus dem <a href="/netzplan">Netzplan</a> – jedes Netz gehört zu höchstens einem Standort. Neue Maschinen werden über ihre IP-Adresse automatisch dem Standort ihres Netzes zugeordnet.</p>
<table><tr><th style="width:70px">Pos.</th><th>Name</th><th>Netze</th><th>Maschinen / Geräte</th><th></th></tr>
{% for l in locs %}{% set i = loop.index0 %}<tr>
<td style="white-space:nowrap">{% if not loop.first %}<form class="inl" method="post"><input type="hidden" name="csrf" value="{{csrf}}"><input type="hidden" name="form" value="location"><input type="hidden" name="act" value="up"><input type="hidden" name="idx" value="{{i}}"><button title="nach oben">&#9650;</button></form>{% endif %}
{% if not loop.last %}<form class="inl" method="post"><input type="hidden" name="csrf" value="{{csrf}}"><input type="hidden" name="form" value="location"><input type="hidden" name="act" value="down"><input type="hidden" name="idx" value="{{i}}"><button title="nach unten">&#9660;</button></form>{% endif %}</td>
<td><form method="post" style="display:flex;gap:8px"><input type="hidden" name="csrf" value="{{csrf}}"><input type="hidden" name="form" value="location"><input type="hidden" name="act" value="save"><input type="hidden" name="idx" value="{{i}}">
<input name="name" value="{{ l.name }}" style="flex:1"><button>Speichern</button></form></td>
<td><div style="display:flex;gap:10px;align-items:flex-start"><div style="display:flex;gap:6px;flex-wrap:wrap;flex:1">{% for x in pnets if x.location == l.name and not x.new %}<span class="tag" title="{{ x.cidr }}">{{ x.name or x.cidr }}</span>{% else %}{% if not l.nets %}<span class="mut small">keine</span>{% endif %}{% endfor %}
{% for pre in l.nets %}<span class="tag" style="opacity:.7" title="frühere Angabe (Anfang der IP-Adresse) – dazu gibt es noch kein Netz im Netzplan">{{ pre }}*</span>{% endfor %}
</div><button type="button" class="small" style="flex:none;white-space:nowrap" onclick="document.getElementById('ln{{i}}').showModal()">&#9998; Netze wählen</button></div>
<dialog id="ln{{i}}"><form method="post"><input type="hidden" name="csrf" value="{{csrf}}"><input type="hidden" name="form" value="location"><input type="hidden" name="act" value="nets"><input type="hidden" name="idx" value="{{i}}">
<h2 style="margin-top:0;color:var(--text)">Netze für „{{ l.name }}“</h2>
{% set avail = pnets|selectattr('location', 'in', ['', none, l.name])|list %}{% set taken = pnets|rejectattr('location', 'in', ['', none, l.name])|list %}
{% if avail %}<table class="netsel"><tr><th style="width:30px"></th><th>Netz</th><th>Adressbereich</th><th>VLAN</th><th>Quelle</th></tr>{% for x in avail %}<tr onclick="if(event.target.tagName!='INPUT'){var c=this.querySelector('input');c.checked=!c.checked}" style="cursor:pointer"><td><input type="checkbox" name="net" value="{{ x.id }}" {{ 'checked' if x.location == l.name }}></td><td>{{ x.name or x.cidr }}{% if x.new %} <span class="tag" title="noch nicht im Netzplan – wird beim Speichern übernommen">neu</span>{% endif %}</td><td class="mono small">{{ x.cidr }}</td><td class="small">{{ x.vlan or '–' }}</td><td class="small mut">{{ x.new or x.dsrc_name or '' }}</td></tr>{% endfor %}</table>
{% else %}<p class="mut">{% if pnets %}Alle Netze sind schon anderen Standorten zugeordnet.{% else %}Im Netzplan gibt es noch keine Netze.{% endif %}</p>{% endif %}
{% if taken %}<p class="mut small">{{ taken|length }} weitere Netze gehören schon zu anderen Standorten.</p>{% endif %}
<p><button class="acc">Speichern</button> <button type="button" onclick="this.closest('dialog').close()">Abbrechen</button></p></form></dialog></td>
<td style="white-space:nowrap;min-width:190px"><b>{{ loc_count[l.name] or 0 }}</b> Maschinen <span class="mut small">(Patchen)</span><div class="small mut" title="belegte Adressen in den Netzen dieses Standorts laut Netzplan">{{ dev_count.get(l.name, 0) }} Geräte im Netz</div></td>
<td style="white-space:nowrap"><form method="post" style="display:flex;gap:6px" onsubmit="return confirm('Standort {{ l.name }} löschen?')"><input type="hidden" name="csrf" value="{{csrf}}"><input type="hidden" name="form" value="location"><input type="hidden" name="act" value="delete"><input type="hidden" name="idx" value="{{i}}">
{% if loc_count[l.name] %}<select name="move_to" style="width:180px;flex:none" title="Maschinen verschieben nach">{% for o in locs if o.name != l.name %}<option>{{ o.name }}</option>{% endfor %}</select>{% else %}<span style="width:180px;flex:none"></span>{% endif %}<button class="danger" style="min-width:190px">{{ 'Löschen + verschieben' if loc_count[l.name] else 'Löschen' }}</button></form></td></tr>{% endfor %}
</table>
<form method="post" style="margin-top:12px"><input type="hidden" name="csrf" value="{{csrf}}"><input type="hidden" name="form" value="location"><input type="hidden" name="act" value="add"><div class="grid">
<div><label>Neuer Standort</label><input name="name" placeholder="z. B. Büro"></div>
<div><label>Netze danach mit „Netze wählen“ zuordnen</label><button class="acc">+ Standort hinzufügen</button></div></div></form></div>
<div class="card" id="passwort"><h2 style="margin-top:0">Admin-Passwort ändern</h2><form method="post"><input type="hidden" name="csrf" value="{{csrf}}"><input type="hidden" name="form" value="password"><div class="grid">
<div><label>Aktuelles Passwort</label><input name="old_password" type="password" autocomplete="current-password" required></div>
<div><label>Neues Passwort (mind. 10 Zeichen)</label><input name="new_password" type="password" autocomplete="new-password" minlength="10" required></div>
<div><label>Neues Passwort wiederholen</label><input name="new_password2" type="password" autocomplete="new-password" minlength="10" required></div>
</div><p><button class="acc">Passwort ändern</button></p></form>
<p class="mut small">{{ ('Zuletzt geändert: ' ~ auth.changed ~ '. ') if auth.changed and auth.hash else 'Es gilt noch das Start-Passwort aus der Umgebungsvariable ADMIN_PASSWORD. ' }}Das Passwort wird nur als Hash im Daten-Volume gespeichert.</p></div>
<div class="card" id="zwei-faktor"><h2 style="margin-top:0">Zwei-Faktor-Anmeldung (Admin)</h2>{% if auth.totp %}<span class="st-ok">&#10004; eingeschaltet</span>{% else %}<span class="st-warn">aus</span> – empfohlen, vor allem wenn Ansible-UI aus dem Netz erreichbar ist.{% endif %}
<p><a class="btn {{ '' if auth.totp else 'acc' }}" href="/zwei-faktor">{{ 'Verwalten' if auth.totp else 'Jetzt einschalten' }}</a></p></div>
<p class="mut small">{{ ver }}</p>{% endblock %}"""

PROFILE = """{% extends "base.html" %}{% block title %}Zugangsprofil{% endblock %}{% block body %}
<h1>{{ pr.name or ('Neues ' ~ pr.type ~ '-Profil') }} <span class="tag {{pr.type}}">{{ pr.type }}</span></h1>
<div class="card"><form method="post"><input type="hidden" name="csrf" value="{{csrf}}">
<h2 style="margin-top:0">Anmeldung</h2><div class="grid">
 <div><label>Name des Profils</label><input name="name" value="{{ pr.name }}" required placeholder="z. B. Domäne FIRMA, root über su …"></div>
 <div><label>Benutzer</label><input name="user" value="{{ pr.user }}" placeholder="{{ 'FIRMA\\\\ansible' if pr.type=='windows' else 'z. B. admin' }}"></div>
 {% if pr.type=='linux' %}<div><label>Anmeldung per</label><select name="auth" id="auth" onchange="tg()">
  <option value="key" {{ 'selected' if pr.auth=='key' }}>SSH-Schlüssel der Ansible-UI</option>
  <option value="password" {{ 'selected' if pr.auth=='password' }}>Passwort</option></select></div>{% endif %}
 {% if pr.type=='windows' %}<div><label>WinRM-Verfahren</label><select name="transport">{% for x in ['ntlm','kerberos','credssp','basic'] %}<option {{ 'selected' if pr.transport==x }}>{{x}}</option>{% endfor %}</select></div>{% endif %}
 <div id="pwbox"><label>{{ 'Windows-Passwort' if pr.type=='windows' else 'SSH-Passwort' }}</label><input name="password" type="password" autocomplete="new-password" placeholder="{{ 'gespeichert – leer lassen zum Behalten' if pr.password else '' }}"></div>
</div>{% if pr.password %}<label><input type="checkbox" name="clear_password" value="1" style="width:auto"> gespeichertes Anmelde-Passwort entfernen</label>{% endif %}
{% if pr.type=='linux' %}<h2>Rechte erhöhen (für Playbooks mit <code>become: true</code>)</h2><div class="grid">
 <div><label>Verfahren</label><select name="become" id="become" onchange="tg()">
  <option value="none" {{ 'selected' if pr.become=='none' }}>keines</option>
  <option value="sudo" {{ 'selected' if pr.become=='sudo' }}>sudo (eigenes Passwort)</option>
  <option value="su" {{ 'selected' if pr.become=='su' }}>su (Passwort des Zielbenutzers)</option></select></div>
 <div class="bb"><label>Zielbenutzer</label><input name="become_user" value="{{ pr.become_user or 'root' }}"></div>
 <div class="bb"><label id="bpl">Passwort für sudo / su</label><input name="become_password" type="password" autocomplete="new-password" placeholder="{{ 'gespeichert – leer lassen zum Behalten' if pr.become_password else 'leer bei sudo ohne Passwort (NOPASSWD)' }}"></div>
</div>{% if pr.become_password %}<label class="bb"><input type="checkbox" name="clear_become_password" value="1" style="width:auto"> gespeichertes sudo/su-Passwort entfernen</label>{% endif %}{% endif %}
<p><button class="acc">Speichern</button> <a class="btn" href="/einstellungen">Abbrechen</a></p></form>
{% if pid %}<form method="post" onsubmit="return confirm('Profil löschen?')"><input type="hidden" name="csrf" value="{{csrf}}"><input type="hidden" name="delete" value="1"><button class="danger">Profil löschen</button></form>{% endif %}</div>
<script>function tg(){var a=document.getElementById('auth'),b=document.getElementById('become');
if(a)document.getElementById('pwbox').style.display=a.value=='password'?'':'none';
if(b){document.querySelectorAll('.bb').forEach(function(e){e.style.visibility=b.value=='none'?'hidden':''});
document.getElementById('bpl').textContent=b.value=='su'?'Passwort des Zielbenutzers (für su)':'sudo-Passwort des Anmeldebenutzers';}}tg();</script>
{% endblock %}"""


USERS = """{% extends "base.html" %}{% block title %}Benutzer{% endblock %}{% block body %}<div class="fit">
<h1>Benutzer <span class="mut small">({{ users|length }})</span></h1>
<div class="bar"><a class="btn acc" href="/benutzer/neu">+ Benutzer</a><a class="btn" href="/benutzer/ad">+ AD-Benutzer</a><a class="btn" href="/benutzer/gruppen">&#128101; Benutzergruppen</a><span style="flex:1"></span><a class="btn" href="/benutzer/verzeichnis">&#9881; E-Mail &amp; AD</a></div>
<p class="mut small">Der Admin <b>{{ session.user }}</b> sieht und darf alles. Benutzer sehen nur die freigegebenen Standorte bzw. Maschinen.</p>
<table class="auto"><tr><th>Benutzer</th><th>Anmeldung</th><th>Darf</th><th>Sieht</th><th>Geändert</th><th></th></tr>
{% for u in users %}<tr><td><b>{{ u.display or u.name }}</b>{% if u.display %}<div class="mut small">{{ u.name }}</div>{% endif %}{% if u.email %}<div class="mut small">{{ u.email }}</div>{% endif %}</td>
<td class="small">{% if u.source == 'ad' %}<span class="tag windows">AD</span>{% else %}<span class="tag">lokal</span>{% endif %}
 {% if u.invite and u.invite.expires > now_ts %}<div class="st-warn">Einladung offen</div>{% elif u.source != 'ad' and not u.hash %}<div class="st-err">kein Passwort</div>{% elif u.must_change %}<div class="st-warn">muss Passwort ändern</div>{% endif %}{% if u.totp %} <span class="tag" title="Zwei-Faktor-Anmeldung aktiv">2FA</span>{% endif %}</td>
<td class="small">{% set ea = eff_actions(u) %}{% if ea %}<span class="st-ok">{{ actions.keys()|select('in', ea)|map('extract', actions)|join(', ') }}</span>{% else %}<span class="mut">nur ansehen</span>{% endif %}
 {% if u.groups %}<div class="mut">Gruppen: {{ u.groups|map('extract', gname)|join(', ') }}</div>{% endif %}</td>
<td class="small">{% for x in summary(u) %}<div>&#128205; {{ x }}</div>{% else %}{% if u.groups %}<span class="mut">über Gruppen</span>{% else %}<span class="st-err">nichts freigegeben</span>{% endif %}{% endfor %}</td>
<td class="small mut" style="white-space:nowrap">{{ (u.changed or u.created or '')|de_date }}</td>
<td><a class="btn" href="/benutzer/{{ u.name }}">Bearbeiten</a></td></tr>
{% else %}<tr><td colspan="6" class="mut">Noch keine Benutzer.</td></tr>{% endfor %}</table></div>{% endblock %}"""

USER = """{% extends "base.html" %}{% block title %}{{ uname or 'Neuer Benutzer' }}{% endblock %}{% block body %}<div class="fit" style="min-width:min(780px,100%)">
<h1>{{ (u.display or uname) if uname else 'Neuer Benutzer' }} {% if u.source == 'ad' %}<span class="tag windows">AD</span>{% elif uname %}<span class="tag">lokal</span>{% endif %}</h1>
<form method="post" id="uf"><input type="hidden" name="csrf" value="{{csrf}}">
<div class="card"><h2 style="margin-top:0">Anmeldung</h2><div class="grid">
 <div><label>Benutzername</label><input name="name" value="{{ u.name }}" {{ 'disabled' if uname else 'required autofocus' }} pattern="[A-Za-z0-9][A-Za-z0-9._@\\-]{1,40}"></div>
 <div><label>E-Mail{{ ' (aus dem AD)' if u.source == 'ad' }}</label><input name="email" type="email" value="{{ u.email or '' }}" placeholder="fuer Einladung / Passwort-Link"></div>
</div>
{% if u.source == 'ad' %}<p class="small mut">Meldet sich mit dem Domänen-Passwort an (geprüft per LDAP). {{ u.ad_dn or '' }}</p>
{% else %}<div class="grid">
 <div><label>{{ 'Neues Passwort (leer = unverändert)' if uname else 'Passwort' }}</label><input name="password" id="pw1" type="password" autocomplete="new-password" minlength="10"></div>
 <div><label>Passwort wiederholen</label><input name="password2" id="pw2" type="password" autocomplete="new-password"></div>
 <div><button type="button" onclick="genPw()">&#127922; Passwort erzeugen</button></div>
</div><div class="hint">mindestens 10 Zeichen · ein erzeugtes Passwort wird angezeigt, damit du es weitergeben kannst</div>
<label class="plain" style="display:block;margin-top:6px"><input type="checkbox" name="must_change" value="1" {{ 'checked' if not uname }}> beim ersten Login ändern lassen</label>
{% if not uname %}<label class="plain" style="display:block;margin-top:6px"><input type="checkbox" name="send_invite" value="1" {{ '' if mail_ok else 'disabled' }} onchange="document.getElementById('pw1').required=false"> stattdessen per E-Mail einladen – der Benutzer legt sein Passwort selbst fest{% if not mail_ok %} <span class="mut small">(erst <a href="/benutzer/verzeichnis">E-Mail einrichten</a>)</span>{% endif %}</label>{% endif %}
{% endif %}
</div>
<div class="card"><h2 style="margin-top:0">Gruppen</h2>{% for g in all_groups %}
<label class="plain" style="display:block"><input type="checkbox" name="grp" value="{{ g.id }}" {{ 'checked' if g.id in (u.groups or []) }}> <b>{{ g.name }}</b> <span class="mut small">{{ g.actions|map('extract', actions)|join(', ') or 'nur ansehen' }}</span></label>
{% else %}<span class="mut small">Noch keine Gruppen – <a href="/benutzer/gruppen">Benutzergruppe anlegen</a>.</span>{% endfor %}</div>
<div class="card"><h2 style="margin-top:0">Was darf {{ uname or 'der Benutzer' }}?</h2>{% set acts = own_actions(u) %}{% set inherited = eff_actions(u) %}{% include "acts.html" %}</div>
{% set pobj = u.perms %}{% set ptitle = 'Was darf ' ~ (uname or 'der Benutzer') ~ ' selbst sehen?' %}{% set phint = 'zusätzlich zu dem, was die Gruppen freigeben' if all_groups else '' %}{% include "perms.html" %}
<p><button class="acc">Speichern</button> <a class="btn" href="/benutzer">Zurück</a></p></form>
{% if uname %}<div class="card"><h2 style="margin-top:0">{{ 'Zugang' if u.source == 'ad' else 'Passwort zurücksetzen / einladen' }}</h2><div class="bar" style="margin:0">
{% if u.source != 'ad' %}<form class="inl" method="post" onsubmit="return confirm('Neues Zufallspasswort für {{ uname }} erzeugen? Das alte gilt dann nicht mehr.')"><input type="hidden" name="csrf" value="{{csrf}}"><input type="hidden" name="act" value="resetpw"><button>&#127922; Zufallspasswort setzen</button></form>{% endif %}
<form class="inl" method="post"><input type="hidden" name="csrf" value="{{csrf}}"><input type="hidden" name="act" value="{{ 'invite' if u.source == 'ad' else 'resetmail' }}"><button {{ '' if (mail_ok and u.email) else 'disabled' }}>&#9993; {{ 'Zugangsinfo per E-Mail' if u.source == 'ad' else 'Link zum Passwort-Festlegen per E-Mail' }}</button></form>
</div><div class="hint">{% if not mail_ok %}E-Mail noch nicht eingerichtet – <a href="/benutzer/verzeichnis">E-Mail &amp; AD</a>{% elif not u.email %}keine E-Mail-Adresse eingetragen{% elif u.source != 'ad' %}Der Link gilt 72 Stunden; das Zufallspasswort wird einmal angezeigt und muss beim nächsten Login geändert werden.{% endif %}</div></div>
<div class="card"><h2 style="margin-top:0">Zwei-Faktor-Anmeldung</h2>{% if u.totp %}<span class="st-ok">&#10004; eingeschaltet</span>
<form class="inl" method="post" onsubmit="return confirm('2FA für {{ uname }} zurücksetzen? Danach reicht wieder das Passwort; {{ uname }} kann sie neu einrichten.')"><input type="hidden" name="csrf" value="{{csrf}}"><input type="hidden" name="act" value="reset2fa"> <button>Zurücksetzen (z. B. Handy verloren)</button></form>
{% else %}<span class="mut">aus – {{ uname }} kann sie nach der Anmeldung unter „2FA“ selbst einschalten.</span>{% endif %}</div>
<form method="post" onsubmit="return confirm('Benutzer {{ uname }} wirklich löschen?')"><input type="hidden" name="csrf" value="{{csrf}}"><input type="hidden" name="act" value="delete"><button class="danger">Benutzer löschen</button></form>{% endif %}
</div>
<script>
function tick(a,g){a.closest('.hl').querySelectorAll('input[type=checkbox]').forEach(function(c){c.checked = g==='*' || (g!=='' && c.dataset.g===g)});return false}
function genPw(){var al='ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz23456789!#%+-=?',pw='',r=new Uint32Array(16);
 do{crypto.getRandomValues(r);pw='';for(var i=0;i<16;i++)pw+=al[r[i]%al.length]}while(!(/[A-Z]/.test(pw)&&/[a-z]/.test(pw)&&/[0-9]/.test(pw)&&/[!#%+\\-=?]/.test(pw)));
 ['pw1','pw2'].forEach(function(id){var e=document.getElementById(id);e.value=pw;e.type='text'})}
</script>{% endblock %}"""

DIRECTORY = """{% extends "base.html" %}{% block title %}E-Mail & AD{% endblock %}{% block body %}<div class="fit" style="min-width:min(780px,100%)">
<h1>E-Mail &amp; Active Directory</h1>
<form method="post" class="card" id="mail"><input type="hidden" name="csrf" value="{{csrf}}"><input type="hidden" name="form" value="mail">
<h2 style="margin-top:0">E-Mail-Versand (Einladungen, Passwort-Links)</h2><div class="grid">
 <div><label>SMTP-Server</label><input name="host" value="{{ mail.host }}" placeholder="mail.example.com"></div>
 <div><label>Verschlüsselung</label><select name="security">{% for k, v in [('starttls','STARTTLS (587)'),('ssl','SSL/TLS (465)'),('none','keine')] %}<option value="{{k}}" {{ 'selected' if mail.security==k }}>{{v}}</option>{% endfor %}</select></div>
 <div><label>Port</label><input name="port" type="number" value="{{ mail.port }}"></div>
 <div><label>Benutzer (leer = ohne Anmeldung)</label><input name="user" value="{{ mail.user }}" autocomplete="off"></div>
 <div><label>Passwort {{ '(gespeichert – leer = unverändert)' if mail.password }}</label><input name="password" type="password" autocomplete="new-password"></div>
 <div><label>Absender</label><input name="sender" value="{{ mail.sender }}" placeholder="Ansible-UI &lt;ansible@example.com&gt;"></div>
 <div><label>Adresse der Ansible-UI (für Links)</label><input name="base_url" value="{{ mail.base_url }}" placeholder="https://ansible.example.com"></div>
 <div><label>Test-E-Mail an (optional)</label><input name="test_to" type="email" placeholder="du@example.com"></div>
</div>{% if mail.password %}<label class="plain" style="display:block;margin-top:6px"><input type="checkbox" name="clear_password" value="1"> gespeichertes Passwort löschen</label>{% endif %}
<p><button class="acc">Speichern</button> <span class="mut small">mit Test-Adresse wird gleich eine Test-E-Mail geschickt</span></p></form>
<form method="post" class="card" id="ad"><input type="hidden" name="csrf" value="{{csrf}}"><input type="hidden" name="form" value="ad">
<h2 style="margin-top:0">Active Directory (Anmeldung mit Domänen-Konto)</h2>
<label class="plain" style="display:block;margin-bottom:6px"><input type="checkbox" name="enabled" value="1" {{ 'checked' if ad.enabled }}> AD-Anmeldung aktiv</label><div class="grid">
 <div><label>Domänencontroller (mehrere mit Komma)</label><input name="servers" value="{{ ad.servers }}" placeholder="dc1.example.local, dc2.example.local"></div>
 <div><label>Verbindung</label><select name="security">{% for k, v in [('starttls','LDAP + StartTLS (389)'),('ldaps','LDAPS (636)'),('none','LDAP unverschlüsselt (389)')] %}<option value="{{k}}" {{ 'selected' if ad.security==k }}>{{v}}</option>{% endfor %}</select></div>
 <div><label>Port</label><input name="port" type="number" value="{{ ad.port }}"></div>
 <div><label>Basis-DN</label><input name="base_dn" value="{{ ad.base_dn }}" placeholder="DC=example,DC=local"></div>
 <div><label>Dienstkonto (zum Suchen)</label><input name="bind_user" value="{{ ad.bind_user }}" placeholder="svc-ansible@example.local" autocomplete="off"></div>
 <div><label>Passwort Dienstkonto {{ '(gespeichert – leer = unverändert)' if ad.bind_password }}</label><input name="bind_password" type="password" autocomplete="new-password"></div>
 <div><label>Zusätzlicher Filter (optional)</label><input name="user_filter" value="{{ ad.user_filter }}" placeholder="memberOf=CN=Ansible-Benutzer,OU=Gruppen,DC=example,DC=local"></div>
 <div><label>Domäne (Anzeige, optional)</label><input name="domain" value="{{ ad.domain }}" placeholder="EXAMPLE"></div>
</div><label class="plain" style="display:block;margin-top:6px"><input type="checkbox" name="verify" value="1" {{ 'checked' if ad.verify }}> Zertifikat des DCs prüfen (nur mit vertrauenswürdigem Zertifikat)</label>
<div class="hint">Unverschlüsselt würde das Passwort im Klartext übers Netz gehen – besser StartTLS oder LDAPS.</div>
<p><button class="acc">Speichern</button> <button name="test" value="1">Speichern + Verbindung testen</button></p></form>
<p><a class="btn" href="/benutzer">Zurück zu den Benutzern</a></p></div>{% endblock %}"""

AD_ADD = """{% extends "base.html" %}{% block title %}AD-Benutzer hinzufügen{% endblock %}{% block body %}<div class="fit" style="min-width:min(780px,100%)">
<h1>AD-Benutzer hinzufügen</h1>
{% if not conf.enabled %}<div class="flash err">AD ist noch nicht eingerichtet bzw. nicht aktiv – <a href="/benutzer/verzeichnis#ad">E-Mail &amp; AD</a>.</div>{% endif %}
<form method="get" class="bar"><input name="q" value="{{ q }}" placeholder="Name, Anmeldename oder E-Mail" style="width:320px" autofocus><button class="acc">Suchen</button></form>
{% if err %}<div class="flash err">{{ err }}</div>{% endif %}
{% if res %}<table class="auto"><tr><th>Name</th><th>Anmeldename</th><th>E-Mail</th><th></th></tr>
{% for e in res %}<tr class="{{ 'off' if e.disabled }}"><td>{{ e.display or '–' }}{% if e.disabled %} <span class="mut small">(deaktiviert)</span>{% endif %}</td><td>{{ e.sam }}</td><td class="small">{{ e.mail or '–' }}</td>
<td>{% if e.sam|lower in have %}<span class="mut small">schon vorhanden</span>{% elif not e.disabled %}<form method="post" class="inl"><input type="hidden" name="csrf" value="{{csrf}}"><input type="hidden" name="sam" value="{{ e.sam }}"><button>Hinzufügen</button></form>{% endif %}</td></tr>{% endfor %}</table>
{% if res|length >= 50 %}<p class="mut small">Nur die ersten 50 Treffer – Suche genauer eingrenzen.</p>{% endif %}
{% elif q is defined and request.args.get('q') is not none and not err %}<p class="mut">Keine Treffer.</p>{% endif %}
<p><a class="btn" href="/benutzer">Zurück</a></p></div>{% endblock %}"""

INVITE = """{% extends "base.html" %}{% block title %}Passwort festlegen{% endblock %}{% block body %}
<div class="card" style="max-width:420px;margin:60px auto"><h1>Ansible-UI</h1>{% if not u %}<p class="st-err">Dieser Link ist ungültig oder abgelaufen.</p><p class="mut">Bitte beim Admin einen neuen anfordern.</p><p><a class="btn" href="/login">Zur Anmeldung</a></p>
{% else %}<p>Passwort festlegen für <b>{{ u.name }}</b></p><form method="post">
<label>Neues Passwort (mind. 10 Zeichen)</label><input name="new_password" type="password" autocomplete="new-password" minlength="10" required autofocus>
<label>Wiederholen</label><input name="new_password2" type="password" autocomplete="new-password" required>
<p><button class="acc">Speichern</button></p></form>{% endif %}</div>{% endblock %}"""

PASSWORD = """{% extends "base.html" %}{% block title %}Passwort{% endblock %}{% block body %}
<div class="card" style="max-width:420px;margin:30px auto"><h1>Passwort ändern</h1><form method="post"><input type="hidden" name="csrf" value="{{csrf}}">
<label>Aktuelles Passwort</label><input name="old_password" type="password" autocomplete="current-password" required>
<label>Neues Passwort (mind. 10 Zeichen)</label><input name="new_password" type="password" autocomplete="new-password" minlength="10" required>
<label>Neues Passwort wiederholen</label><input name="new_password2" type="password" autocomplete="new-password" required>
<p><button class="acc">Ändern</button></p></form></div>{% endblock %}"""

FORBIDDEN = """{% extends "base.html" %}{% block title %}Keine Berechtigung{% endblock %}{% block body %}
<div class="card" style="max-width:480px;margin:40px auto"><h1>Keine Berechtigung</h1><p class="mut">Dafür fehlen dir die Rechte. Wende dich an den Admin.</p>
<p><a class="btn acc" href="/">Zur Maschinenliste</a></p></div>{% endblock %}"""

PERMS = """<div class="card"><h2 style="margin-top:0">{{ ptitle }}</h2>{% if phint %}<div class="hint" style="margin-bottom:8px">{{ phint }}</div>{% endif %}
<table class="dlg">{% for loc in locs %}{% set i = loop.index0 %}{% set v = pobj.get(loc) %}{% set mode = 'all' if v == '*' else ('linux' if v == 'group:linux' else ('windows' if v == 'group:windows' else ('sel' if v else ''))) %}
{% set lh = hs|selectattr('location', 'equalto', loc)|list if loc else hs|rejectattr('location')|list %}
<tr><td style="width:28%"><b>&#128205; {{ loc or 'ohne Standort' }}</b><div class="mut small">{{ lh|length }} Maschine(n): {{ lh|selectattr('group', 'equalto', 'linux')|list|length }} Linux · {{ lh|selectattr('group', 'equalto', 'windows')|list|length }} Windows</div></td>
<td><select name="m{{i}}" style="width:auto" onchange="this.closest('td').querySelector('.hl').hidden = this.value != 'sel'">
 <option value="" {{ 'selected' if not mode }}>nichts</option><option value="all" {{ 'selected' if mode == 'all' }}>alle Maschinen</option>
 <option value="linux" {{ 'selected' if mode == 'linux' }}>alle Linux-Maschinen</option><option value="windows" {{ 'selected' if mode == 'windows' }}>alle Windows-Maschinen</option>
 <option value="sel" {{ 'selected' if mode == 'sel' }}>nur ausgewählte</option></select>
 <span class="mut small">„alle …“ gilt auch für künftige Maschinen</span>
 <div class="hl" {{ '' if mode == 'sel' else 'hidden' }} style="margin-top:6px"><div class="small" style="margin-bottom:4px">Anhaken: <a href="#" onclick="return tick(this,'linux')">alle Linux</a> · <a href="#" onclick="return tick(this,'windows')">alle Windows</a> · <a href="#" onclick="return tick(this,'*')">alle</a> · <a href="#" onclick="return tick(this,'')">keine</a></div>
 {% for g in groups %}{% set gh = lh|selectattr('group', 'equalto', g)|list %}{% if gh %}<div class="mut small" style="margin-top:4px;text-transform:uppercase">{{ g }}</div>{% for h in gh %}
 <label class="plain" style="display:block"><input type="checkbox" name="h{{i}}" value="{{ h.name }}" data-g="{{ h.group }}" {{ 'checked' if v and v is not string and h.name in v }}> {{ h.display or h.name }} <span class="tag {{ h.group }}">{{ h.group }}</span>{% if not h.enabled %} <span class="mut small">inaktiv</span>{% endif %}</label>
 {% endfor %}{% endif %}{% endfor %}{% if not lh %}<span class="mut small">keine Maschinen</span>{% endif %}</div></td></tr>
{% else %}<tr><td class="mut">Noch keine Standorte – unter Einstellungen anlegen.</td></tr>{% endfor %}</table></div>"""

ACTS = """<div class="grid top" style="grid-template-columns:repeat(auto-fill,minmax(230px,1fr));gap:4px 12px">{% for k, v in actions.items() %}
<label class="plain" style="display:block"><input type="checkbox" name="a_{{ k }}" value="1" {{ 'checked' if k in acts }}> {{ v }}{% if k in inherited and k not in acts %} <span class="mut small">(über Gruppe)</span>{% endif %}</label>{% endfor %}</div>
<div class="hint">ohne Haken nur ansehen. „Planen“ braucht zusätzlich „Updates installieren“ bzw. „Neustart“. Maschinen, Playbooks, Einstellungen, Upgrades und Benutzer bleiben immer beim Admin.</div>"""

GROUPS_T = """{% extends "base.html" %}{% block title %}Benutzergruppen{% endblock %}{% block body %}<div class="fit">
<h1>Benutzergruppen <span class="mut small">({{ grps|length }})</span></h1>
<p class="mut small">Eine Gruppe bündelt Rechte und sichtbare Standorte/Maschinen. Ein Benutzer darf alles, was die eigenen Gruppen und die eigenen Einstellungen zusammen erlauben.</p>
<table class="auto"><tr><th>Gruppe</th><th>Darf</th><th>Sieht</th><th>Mitglieder</th><th></th></tr>
{% for g in grps %}<tr><td><b>{{ g.name }}</b></td><td class="small">{{ g.actions|map('extract', actions)|join(', ') or 'nur ansehen' }}</td>
<td class="small">{% for x in summary(g) %}<div>&#128205; {{ x }}</div>{% else %}<span class="mut">nichts</span>{% endfor %}</td>
<td class="small">{{ members[g.id]|join(', ') or '–' }}</td><td><a class="btn" href="/benutzer/gruppe/{{ g.id }}">Bearbeiten</a></td></tr>
{% else %}<tr><td colspan="5" class="mut">Noch keine Gruppen.</td></tr>{% endfor %}</table>
<p><a class="btn acc" href="/benutzer/gruppe/neu">+ Gruppe</a> <a class="btn" href="/benutzer">Zu den Benutzern</a></p></div>{% endblock %}"""

GROUP_T = """{% extends "base.html" %}{% block title %}{{ g.name or 'Neue Gruppe' }}{% endblock %}{% block body %}<div class="fit" style="min-width:min(780px,100%)">
<h1>{{ g.name or 'Neue Gruppe' }}</h1><form method="post"><input type="hidden" name="csrf" value="{{csrf}}">
<div class="card"><label>Name der Gruppe</label><input name="name" value="{{ g.name }}" required placeholder="z. B. Techniker Büro" style="max-width:360px"></div>
<div class="card"><h2 style="margin-top:0">Was darf die Gruppe?</h2>{% set acts = g.actions %}{% set inherited = [] %}{% include "acts.html" %}</div>
{% set pobj = g.perms %}{% set ptitle = 'Was sieht die Gruppe?' %}{% set phint = '' %}{% include "perms.html" %}
<div class="card"><h2 style="margin-top:0">Mitglieder</h2>{% for u in us %}
<label class="plain" style="display:block"><input type="checkbox" name="member" value="{{ u.name }}" {{ 'checked' if u.name in members }}> {{ u.display or u.name }}{% if u.source == 'ad' %} <span class="tag windows">AD</span>{% endif %}</label>
{% else %}<span class="mut small">Noch keine Benutzer.</span>{% endfor %}</div>
<p><button class="acc">Speichern</button> <a class="btn" href="/benutzer/gruppen">Zurück</a></p></form>
{% if gid %}<form method="post" onsubmit="return confirm('Gruppe {{ g.name }} löschen? Die Mitglieder verlieren die Rechte dieser Gruppe.')"><input type="hidden" name="csrf" value="{{csrf}}"><input type="hidden" name="act" value="delete"><button class="danger">Gruppe löschen</button></form>{% endif %}
</div><script>function tick(a,g){a.closest('.hl').querySelectorAll('input[type=checkbox]').forEach(function(c){c.checked = g==='*' || (g!=='' && c.dataset.g===g)});return false}</script>{% endblock %}"""

SCAN_T = """{% extends "base.html" %}{% block title %}Maschinen hinzufügen{% endblock %}
{% block head %}<style>.mono{font-family:ui-monospace,Consolas,monospace;white-space:nowrap}table.scan td{padding:5px 8px;vertical-align:middle}
table.scan input,table.scan select{padding:4px 6px}tr.known td{opacity:.55}.tag.p{margin:1px}</style>{% endblock %}{% block body %}
<h1>Maschinen hinzufügen <span class="mut small">aus dem Netzplan</span></h1>
<div class="card"><form method="post"><input type="hidden" name="csrf" value="{{csrf}}"><input type="hidden" name="act" value="scan">
<div style="display:flex;justify-content:space-between;align-items:baseline;gap:10px;flex-wrap:wrap"><label style="margin:0">Netze aus dem <a href="/netzplan">Netzplan</a> <span class="mut small">– anhaken und neu scannen, oder einfach die Liste unten nehmen (letzter Scan je Netz)</span></label>
<span class="small"><a href="#" onclick="document.querySelectorAll('input[name=nets]:not(:disabled)').forEach(function(c){c.checked=true});return false">alle</a> · <a href="#" onclick="document.querySelectorAll('input[name=nets]').forEach(function(c){c.checked=false});return false">keine</a></span></div>
{% if nlist %}<div style="display:grid;grid-template-columns:repeat(auto-fill,minmax(260px,1fr));gap:4px 14px;margin:6px 0 8px">{% for n in nlist %}
<label class="plain" style="margin:0" title="{{ n.cidr }}{% if n.big %} – zu groß für einen Scan (höchstens 4096 Adressen){% endif %}"><input type="checkbox" name="nets" value="{{ n.id }}" {{ 'checked' if n.id in (st.nets_sel or []) }} {{ 'disabled' if n.big }}> {{ n.name }}
<span class="mut small">{% if n.loc %}{{ n.loc }} · {% endif %}{% if n.time %}{{ n.on }} online · {{ n.time[5:16] }}{% else %}noch nicht gescannt{% endif %}</span></label>{% endfor %}</div>
<button class="acc" {{ 'disabled' if ns.running }}>&#128269; Ausgewählte Netze neu scannen</button>
<div class="hint">Es ist derselbe Scan wie im Netzplan („Netz / Port scannen“): Namen (DNS/NetBIOS), MAC, offene Dienste – das Ergebnis steht danach in beiden Seiten.
Die Liste unten zeigt alle Geräte, die der Netzplan kennt: online beim letzten Scan oder als Eintrag (z. B. DHCP-Reservierung der Firewall).
Ein Bereich fehlt? Zuerst im <a href="/netzplan">Netzplan</a> als Netz anlegen.</div>
{% else %}<p class="mut">Im <a href="/netzplan">Netzplan</a> sind noch keine Netze angelegt. Lege dort zuerst deine Netze an (oder übernimm sie von der Firewall) – dann erscheinen die Geräte hier.</p>{% endif %}</form>
<div id="prog" style="margin-top:8px">{% if ns.running %}<span class="spin">&#10227;</span> <span id="pt">{{ (ns.multi ~ ' · ') if ns.multi }}{{ ns.phase }} {{ ns.done }} / {{ ns.total }}</span>{% endif %}</div></div>
{% if rows %}
<form method="post" id="sf"><input type="hidden" name="csrf" value="{{csrf}}">
<div class="bar"><label class="plain"><input type="checkbox" id="hk" checked onchange="flt()"> bekannte ausblenden</label>
<label class="plain"><input type="checkbox" id="om" onchange="flt()"> nur mit SSH / WinRM</label>
<label class="plain" title="Geräte, die du mit „ausblenden“ weggelegt hast"><input type="checkbox" id="sh" onchange="flt()"> ausgeblendete anzeigen ({{ n_hidden }})</label>
<button name="act" value="hide" class="small hidb" title="alle links angehakten Geräte ausblenden – z. B. Handys, Fernseher, Drucker">&#128065; Ausgewählte ausblenden</button>
<button name="act" value="unhide" class="small unhb" title="alle links angehakten ausgeblendeten Geräte wieder in der Liste anzeigen">&#128065; Ausgewählte einblenden</button><span style="flex:1"></span>
<span class="mut small">Für ausgewählte setzen:</span><select id="bg" style="width:auto"><option value="">Gruppe …</option>{% for g in groups %}<option>{{ g }}</option>{% endfor %}</select>
<select id="bp" style="width:auto"><option value="-">Profil …</option><option value="">Standard der Gruppe</option>{% for pr in profiles.profiles %}<option value="{{ pr.id }}" data-t="{{ pr.type }}">{{ pr.name }} ({{ pr.type }})</option>{% endfor %}</select>
<select id="bl" style="width:auto"><option value="">Standort …</option>{% for l in locs %}<option>{{ l }}</option>{% endfor %}</select><button type="button" onclick="bulk()">setzen</button></div>
<table class="scan"><tr><th><input type="checkbox" onclick="document.querySelectorAll('tr:not([style*=none]) input[name=sel]').forEach(function(c){c.checked=this.checked},this)"></th><th>IP</th><th title="statisch oder per DHCP – aus dem Netzplan bzw. nach dem DHCP-Pool des Netzes">IP-Art</th><th>Dienste</th><th title="Vorschlag aus DNS, NetBIOS, Netzplan oder DHCP – frei änderbar, gilt beim Hinzufügen als Name der Maschine">Hostname <span class="mut">&#9432;</span></th><th>Gruppe</th><th title="Womit sich Ansible anmeldet: Benutzer und Passwort bzw. SSH-Schlüssel. „Standard der Gruppe“ = das Standardprofil von linux bzw. windows (Einstellungen → Zugangsprofile).">Zugangsprofil <span class="mut">&#9432;</span></th><th title="Anmeldename für SSH bzw. WinRM. Leer = der Benutzer aus dem Zugangsprofil (bei „Standard der Gruppe“ das Standardprofil von linux bzw. windows). Nur ausfüllen, wenn sich an diesem Gerät ein anderer Benutzer anmelden soll, z. B. pi – Passwort bzw. Schlüssel kommen weiter aus dem Profil.">Benutzer <span class="mut">&#9432;</span></th><th>Standort</th><th>Verbindungstest</th><th>Ausblenden</th></tr>
<tr class="sfr"><th><span class="mut" style="cursor:help;font-size:15px" title="Suche mit Platzhaltern: * = beliebig viele Zeichen, ? = genau ein Zeichen – auch mehrfach, z. B. *5*. Beispiele: *.1 = nur Adressen, die auf .1 enden (nicht .15); 192.168.*.250; sophos* = Wörter, die mit sophos beginnen; *5* = alles mit einer 5. Ohne * wird der Text irgendwo im Eintrag gesucht. Groß/klein ist egal.">&#9432;</span></th><th><input data-c="1" placeholder="IP / MAC …"></th><th><select data-c="2" data-x="1"><option value="">alle</option>{% for k in ["fest", "dhcp", "dynamisch", "virtuell"] %}<option>{{ kshort[k] }}</option>{% endfor %}</select></th><th><input data-c="3" placeholder="z. B. SSH"></th><th><input data-c="4" placeholder="Hostname …"></th>
<th><select data-c="5" data-x="1"><option value="">alle</option>{% for g in groups %}<option>{{ g }}</option>{% endfor %}</select></th>
<th><select data-c="6" data-x="1"><option value="">alle</option><option>Standard der Gruppe</option>{% for pr in profiles.profiles %}<option>{{ pr.name }}</option>{% endfor %}</select></th>
<th><input data-c="7" placeholder="Benutzer …"></th>
<th><select data-c="8" data-x="1"><option value="">alle</option>{% for l in locs %}<option>{{ l }}</option>{% endfor %}</select></th>
<th><input data-c="9" placeholder="z. B. Fehler"></th><th><button type="button" class="small" onclick="document.querySelectorAll('tr.sfr input,tr.sfr select').forEach(function(e){e.value=''});flt()" title="alle Spaltenfilter leeren">&#10005; Filter</button></th></tr>
{% for x in rows %}{% set c = st.choice.get(x.ip, {}) %}{% set t = st.tests.get(x.ip) %}
<tr class="{{ 'known' if x.known }}{{ ' mgmt' if (22 in x.ports or 5985 in x.ports or 5986 in x.ports) }}{{ ' hid' if x.hidden and not x.known }}">
<td>{% if not x.known %}<input type="checkbox" name="sel" value="{{ x.ip }}" {{ 'checked' if x.ip in (st.sel or []) }}>{% endif %}</td>
<td class="mono">{{ x.ip }}<div class="small mut" title="MAC-Adresse{{ ' – ' ~ x.mac_src if x.mac_src }}">{{ x.mac or 'MAC unbekannt' }}</div>{% if x.dtype %}<span class="tag" style="font-family:inherit" title="{{ x.dtype[1] }} (nur aus dem Netz erkannt)">{{ x.dtype[0] }}</span>{% endif %}{% if x.hid_new %}<div class="small st-warn" title="war ausgeblendet (seit {{ x.hid_time }}) – jetzt ist mehr offen">wieder da: neu {% for pn in x.hid_new %}{{ ports.get(pn, pn) }}{{ ', ' if not loop.last }}{% endfor %}</div>{% endif %}</td>
<td class="small nw" title="{{ x.ipk[1] }}">{{ kshort[x.ipk[0]] }}</td>
<td class="small">{% for pn in x.ports %}<span class="tag p">{{ ports[pn] }}</span>{% endfor %}{% if x.ping %}<span class="tag p">Ping</span>{% endif %}{% if x.dns %}<div class="mut">{{ x.dns }}</div>{% endif %}</td>
{% if x.known %}<td colspan="7"><a href="/maschine/{{ x.known.name }}">{{ x.known.disp }}</a> <span class="mut small">– schon in der Maschinenliste</span></td>
{% else %}<td><input name="n_{{ x.ip }}" value="{{ c.name or x.suggest }}" placeholder="{{ x.ip }}" style="min-width:150px" title="Name, unter dem das Gerät als Maschine angelegt wird – frei änderbar">{% if c.name and c.name != x.suggest and c.name != x.ip %}<div class="small mut">von dir geändert{% if x.suggest %} (Vorschlag: {{ x.suggest }}){% endif %}</div>{% elif x.suggest %}<div class="small mut">aus {{ x.suggest_src }}</div>{% else %}<div class="small mut">kein Name gefunden</div>{% endif %}</td>
<td><select name="g_{{ x.ip }}" onchange="pf(this)" style="width:auto">{% for g in groups %}<option {{ 'selected' if (c.group or x.guess or 'linux') == g }}>{{ g }}</option>{% endfor %}</select>{% if not c.group and not x.guess %}<div class="small st-warn">geraten</div>{% endif %}</td>
<td><select name="p_{{ x.ip }}" style="width:auto;max-width:220px"><option value="">Standard der Gruppe</option>{% for pr in profiles.profiles %}<option value="{{ pr.id }}" data-t="{{ pr.type }}" {{ 'selected' if c.profile == pr.id }}>{{ pr.name }}</option>{% endfor %}</select></td>
<td><input name="u_{{ x.ip }}" value="{{ c.user }}" placeholder="aus Profil" style="width:110px" title="Anmeldename für SSH bzw. WinRM. Leer = der Benutzer aus dem Zugangsprofil (bei „Standard der Gruppe“ das Standardprofil von linux bzw. windows). Nur ausfüllen, wenn sich an diesem Gerät ein anderer Benutzer anmelden soll, z. B. pi – Passwort bzw. Schlüssel kommen weiter aus dem Profil."></td>
<td><select name="l_{{ x.ip }}" style="width:auto">{% for l in locs %}<option {{ 'selected' if (c.location or x.loc) == l }}>{{ l }}</option>{% endfor %}</select></td>
<td class="small" id="t-{{ x.ip|replace('.', '-') }}" style="max-width:320px">{% if t %}{% if t.state == 'ok' %}<span class="st-ok">&#10004; {{ t.msg }}</span>{% elif t.state == 'laeuft' %}<span class="st-run"><span class="spin">&#10227;</span> teste …</span>{% else %}<span class="st-err">&#10007; {{ t.msg }}</span>{% endif %} <span class="mut">{{ t.time }}</span>{% else %}<span class="mut">–</span>{% endif %}</td>
<td>{% if x.hidden %}<button class="small unhb" name="act" value="unhide:{{ x.ip }}" title="ausgeblendet seit {{ x.hid_time }} – wieder in der Liste anzeigen">einblenden</button>{% else %}<button class="small hidb" name="act" value="hide:{{ x.ip }}" title="dieses Gerät ausblenden – bleibt auch bei späteren Scans weg, bis du es über „ausgeblendete anzeigen“ wieder einblendest">ausblenden</button>{% endif %}</td>{% endif %}</tr>
{% endfor %}</table>
<p style="display:flex;gap:10px;align-items:center;flex-wrap:wrap"><button name="act" value="test">&#128268; Verbindung testen</button> <button class="acc" name="act" value="add">+ Ausgewählte hinzufügen</button>
<label class="plain"><input type="checkbox" name="after" value="1" checked> danach Info Device + Updates prüfen</label></p>
<style>tr.sfr th{position:static;padding:4px 6px;background:var(--panel)}tr.sfr input,tr.sfr select{width:100%;min-width:70px;font-size:12px;padding:3px 6px}button.hidb{background:#3a2a12;border-color:var(--warn);color:var(--warn)}button.unhb{background:#15301d;border-color:var(--ok);color:var(--ok)}tr:hover button.hidb{opacity:1}</style>
<div class="hint"><b>Filter:</b> In den Textfeldern über der Tabelle gehen Platzhalter – <code>*</code> = beliebig viele Zeichen, <code>?</code> = genau eines, auch mehrfach (z. B. <code>*.1</code>, <code>192.168.*.250</code>, <code>*5*</code>). Ohne <code>*</code> wird der Text irgendwo gesucht.<br>
<b>Hostname:</b> Der Name aus dem Netzplan – fehlt er dort, aus DNS (Reverse-Lookup) oder der mitgehörten DHCP-Anfrage; die Quelle steht unter dem Feld. Du kannst ihn hier frei ändern; er wird beim Hinzufügen der Name der Maschine (im Netzplan und im DNS ändert sich dadurch nichts).<br>
<b>Zugangsprofil / Benutzer:</b> Das Zugangsprofil legt fest, womit sich Ansible anmeldet (Benutzer und Passwort bzw. SSH-Schlüssel). „Benutzer“ leer lassen = Benutzer aus dem Profil; nur ausfüllen, wenn sich an diesem einen Gerät ein anderer Benutzer anmelden soll (z. B. pi) – Passwort bzw. Schlüssel kommen trotzdem aus dem Profil.<br>
„Verbindung testen“ meldet sich mit genau diesen Einstellungen per SSH bzw. WinRM an (Ansible-Ping) – die Geräte werden dafür nicht angelegt.
Kein passendes Zugangsprofil? <a href="/profil/neu?typ=linux">Linux-Profil</a> / <a href="/profil/neu?typ=windows">Windows-Profil</a> anlegen.
Den SSH-Schlüssel und die Vorbereitung der Maschinen (Firewall, WinRM) findest du unter <a href="/einstellungen">Einstellungen</a>.</div></form>{% endif %}
<script>
function wm(p,ts){p=(p||'').toLowerCase().trim();if(!p)return true;ts=ts.map(function(t){return (t||'').toLowerCase().replace(/\\s+/g,' ').trim()});
 if(!/[*?]/.test(p))return ts.join(' ').indexOf(p)>=0;
 var r=new RegExp('^'+p.replace(/[.+^${}()|[\\]\\\\]/g,'\\\\$&').replace(/\\*/g,'.*').replace(/\\?/g,'.')+'$');
 return ts.some(function(t){return r.test(t)||t.split(/[\\s(),;\\[\\]]+/).some(function(w){return w&&r.test(w)})})}
function tx(el){var a=[];(function w(n){n.childNodes.forEach(function(c){if(c.nodeType===3)a.push(c.nodeValue);else if(c.nodeType===1)w(c)})})(el);return a.join(' ')}
function cellv(tr,col){var i=0,tds=tr.children;for(var k=0;k<tds.length;k++){i+=tds[k].colSpan||1;if(i>col){var td=tds[k],e=td.querySelector('select,input:not([type=checkbox])');
 return (e?(e.tagName==='SELECT'?(e.selectedOptions[0]||{}).text||'':(e.value||e.placeholder)):tx(td)).replace(/\\s+/g,' ').trim()}}return ''}
function flt(){var hk=document.getElementById('hk'),om=document.getElementById('om'),sh=document.getElementById('sh');if(!hk)return;
 var fs=[].slice.call(document.querySelectorAll('tr.sfr [data-c]')).filter(function(e){return e.value}).map(function(e){return {c:+e.dataset.c,v:e.value.toLowerCase(),x:!!e.dataset.x}});
 try{var sv={};document.querySelectorAll('tr.sfr [data-c]').forEach(function(e){sv[e.dataset.c]=e.value});sessionStorage.setItem('scflt',JSON.stringify(sv))}catch(e){}
 document.querySelectorAll('table.scan tr.known, table.scan tr:not(.known)').forEach(function(tr){if(!tr.querySelector('td'))return;
  var h=tr.classList.contains('hid'),hide=(hk.checked&&tr.classList.contains('known'))||(om.checked&&!tr.classList.contains('mgmt'))||(h&&!sh.checked)||
   fs.some(function(f){var v=cellv(tr,f.c);return f.x?v.toLowerCase()!==f.v:!wm(f.v,[v])});
  tr.style.display=hide?'none':'';tr.querySelectorAll('td:not(:last-child)').forEach(function(td){td.style.opacity=h?'.55':''});var c=tr.querySelector('input[name=sel]');if(c&&hide)c.checked=false})}
function pf(sel){var p=sel.closest('tr').querySelector('select[name^=p_]');if(!p)return;
 p.querySelectorAll('option[data-t]').forEach(function(o){o.hidden=o.dataset.t!==sel.value});
 if(p.selectedOptions[0]&&p.selectedOptions[0].hidden)p.value=''}
function bulk(){var g=bg.value,pv=bp.value,l=bl.value;document.querySelectorAll('input[name=sel]:checked').forEach(function(c){var tr=c.closest('tr');
 if(g){var s=tr.querySelector('select[name^=g_]');s.value=g;pf(s)}
 if(pv!=='-'){var p=tr.querySelector('select[name^=p_]'),o=p.querySelector('option[value="'+pv+'"]');if(!o||!o.hidden)p.value=pv}
 if(l)tr.querySelector('select[name^=l_]').value=l})}
document.querySelectorAll('select[name^=g_]').forEach(pf);
try{var sv=JSON.parse(sessionStorage.getItem('scflt')||'{}');document.querySelectorAll('tr.sfr [data-c]').forEach(function(e){if(sv[e.dataset.c])e.value=sv[e.dataset.c]})}catch(e){}
document.querySelectorAll('tr.sfr input').forEach(function(e){e.addEventListener('input',flt)});
(function(){var sf=document.getElementById('sf');if(!sf)return;var tm;
 sf.addEventListener('change',function(ev){if(!/^[ngpul]_/.test(ev.target.name||''))return;clearTimeout(tm);tm=setTimeout(function(){
  var fd=new FormData(sf);fd.set('act','keep');fetch('/scan',{method:'POST',body:fd}).then(function(r){if(r.ok){var t=ev.target;t.style.transition='box-shadow .4s';t.style.boxShadow='0 0 0 2px var(--ok)';setTimeout(function(){t.style.boxShadow=''},900)}})},150)})})();document.querySelectorAll('tr.sfr select').forEach(function(e){e.addEventListener('change',flt)});
(function(){var ip=new URLSearchParams(location.search).get('ip');if(!ip)return;var c=document.querySelector('input[name=sel][value="'+ip+'"]');
 var f=document.querySelector('tr.sfr [data-c="1"]');if(f)f.value=ip;if(c){c.checked=true;if(c.closest('tr').classList.contains('hid'))document.getElementById('sh').checked=true}
 setTimeout(function(){var tr=c&&c.closest('tr');if(tr){tr.scrollIntoView({block:'center'});tr.style.outline='2px solid var(--acc)'}},50)})();
flt();
(function poll(){fetch('/scan/status').then(function(r){return r.json()}).then(function(s){
 var pt=document.getElementById('pt');if(pt)pt.textContent=s.phase+' '+s.done+' / '+s.total;
 if(!s.running&&pt){location.reload();return}
 var busy=s.running;Object.keys(s.tests).forEach(function(ip){var t=s.tests[ip],td=document.getElementById('t-'+ip.replace(/\\./g,'-'));if(!td)return;
  if(t.state==='laeuft')busy=true;var sp=document.createElement('span');
  sp.className=t.state==='ok'?'st-ok':(t.state==='laeuft'?'st-run':'st-err');
  sp.textContent=t.state==='ok'?'\\u2714 '+t.msg:(t.state==='laeuft'?'\\u27f3 teste \\u2026':'\\u2717 '+t.msg);
  var tm=document.createElement('span');tm.className='mut';tm.textContent=' '+t.time;td.replaceChildren(sp,tm)});
 if(busy)setTimeout(poll,2000)}).catch(function(){})})();
</script>{% endblock %}"""

DNSWRITE_T = """{% extends "base.html" %}{% block title %}DNS übernehmen{% endblock %}{% block body %}
<h1>Ins DNS übernehmen? <span class="mut small">{{ title }}</span></h1>
<p class="mut">Die Änderung im Netzplan betrifft diese DNS-Einträge im Active Directory. Ausgewähltes wird ins DNS geschrieben – vorher kommt noch eine Sicherheitsabfrage.</p>
<form method="post" onsubmit="return dnsAsk(this)"><input type="hidden" name="csrf" value="{{csrf}}"><input type="hidden" name="t" value="{{ tok }}">
<table class="netsel"><tr><th style="width:30px"><input type="checkbox" class="nall" checked title="alle an/aus" onclick="this.closest('table').querySelectorAll('input[name=op]').forEach(c=>c.checked=this.checked)"></th><th>Aktion</th><th>Typ</th><th>Name</th><th>Wert</th></tr>
{% for r in rows %}<tr onclick="if(event.target.tagName!='INPUT'){var c=this.querySelector('input');c.checked=!c.checked}" style="cursor:pointer">
<td><input type="checkbox" name="op" value="{{ r.i }}" checked data-del="{{ 1 if r.act == 'löschen' else 0 }}" data-txt="{{ r.typ }} {{ r.fq if r.op != 'set_ptr' and r.op != 'del_ptr' else r.ip }} → {{ r.ip if r.op == 'add_a' or r.op == 'del_a' else r.fq }}"></td>
<td>{% if r.act == 'löschen' %}<span class="tag sec">löschen</span>{% else %}<span class="tag">{{ r.act }}</span>{% endif %}</td><td class="small">{{ r.typ }}</td>
<td class="mono">{{ r.ip if r.op in ('set_ptr', 'del_ptr') else r.fq }}</td><td class="mono">{{ r.fq if r.op in ('set_ptr', 'del_ptr') else r.ip }}{% if r.old %} <span class="mut small">(bisher {{ r.old|join(', ') }})</span>{% endif %}</td></tr>{% endfor %}</table>
<p style="margin-top:14px"><button class="acc">Ins DNS übernehmen</button> <a class="btn" href="{{ back }}">Nicht ins DNS schreiben</a></p></form>
<script>
function dnsAsk(f){var on=[...f.querySelectorAll('input[name=op]:checked')];if(!on.length){return confirm('Nichts ausgewählt – ohne DNS-Änderung zurück?')}
 var del=on.filter(c=>c.dataset.del=='1').map(c=>'  – '+c.dataset.txt),add=on.filter(c=>c.dataset.del!='1').map(c=>'  + '+c.dataset.txt);
 var m='Diese Änderungen werden jetzt im DNS (Active Directory) geschrieben:\\n\\n'+add.concat(del).join('\\n');
 if(del.length)m+='\\n\\nACHTUNG: '+del.length+' DNS-Eintrag/Einträge werden GELÖSCHT.';
 return confirm(m+'\\n\\nFortfahren?')}
</script>{% endblock %}"""

NETLOC_T = """{% extends "base.html" %}{% block title %}Standorte{% endblock %}{% block body %}
<h1>Standorte <span class="mut small">– welche Netze zu welchem Standort gehören</span></h1>
<div class="bar"><a class="btn" href="/netzplan">&#8592; Netzplan</a><a class="btn" href="/einstellungen#standorte">Reihenfolge, Umbenennen, Löschen: Einstellungen › Standorte</a></div>
<form method="post" class="card" style="margin-bottom:12px"><input type="hidden" name="csrf" value="{{csrf}}"><input type="hidden" name="form" value="location"><input type="hidden" name="act" value="add">
<div style="display:flex;gap:10px;align-items:flex-end"><div style="flex:0 1 320px"><label>Neuer Standort</label><input name="name" placeholder="z. B. Büro" required></div><button class="acc">+ Standort erstellen</button></div></form>
{% if not nets %}<div class="card">Es gibt noch keine Netze – im <a href="/netzplan">Netzplan</a> Netze anlegen oder unter <a href="/netzplan/dhcp">DHCP-Quellen</a> eine Firewall anbinden.</div>{% else %}
<form method="post"><input type="hidden" name="csrf" value="{{csrf}}"><input type="hidden" name="act" value="assign">
<p class="mut small">Ein Netz kann nur zu einem Standort gehören: sobald es bei einem Standort angehakt ist, verschwindet es bei den anderen.{% if nets|selectattr('new')|list %} Netze mit <span class="tag">neu</span> kommen von den DHCP-Quellen und werden beim Speichern in den Netzplan übernommen; vorausgewählt nach den bisherigen Standort-Angaben.{% endif %}</p>
<style>.locg{display:grid;grid-template-columns:repeat(3,minmax(0,1fr));gap:12px}@media(max-width:1100px){.locg{grid-template-columns:1fr}}.locg table.netsel td{white-space:nowrap}.locg .card{overflow-x:auto}</style>
<div class="locg">
{% for l in locs %}{% set i = loop.index0 %}<div class="card" style="margin:0"><h2 style="margin-top:0;color:var(--text)">&#128205; {{ l.name }} <span class="mut small lc" data-i="{{ i }}"></span></h2>
<table class="netsel">{% for x in nets %}<tr data-net="{{ x.id }}" onclick="if(event.target.tagName!='INPUT'){var c=this.querySelector('input');c.checked=!c.checked;c.onchange()}" style="cursor:pointer">
<td style="width:30px"><input type="checkbox" name="a" value="{{ i }}|{{ x.id }}" data-net="{{ x.id }}" onchange="locSync()" {{ 'checked' if x.location == l.name }}></td><td>{{ x.name or x.cidr }}{% if x.new %} <span class="tag" title="noch nicht im Netzplan – von {{ x.new }}">neu</span>{% endif %}</td><td class="mono small">{{ x.cidr }}</td><td class="small">{{ ('VLAN ' ~ x.vlan) if x.vlan }}</td><td class="small mut">{{ x.new or x.dsrc_name or '' }}</td></tr>{% endfor %}</table>
<div class="small mut none" style="display:none">alle Netze sind anderen Standorten zugeordnet</div></div>{% endfor %}
</div>
<p><button class="acc">Zuordnung speichern</button> <span class="small mut" id="free"></span></p></form>{% endif %}
<script>
function locSync(){var taken={};document.querySelectorAll('input[name=a]:checked').forEach(function(c){taken[c.dataset.net]=c});
 document.querySelectorAll('input[name=a]').forEach(function(c){var t=taken[c.dataset.net];c.closest('tr').style.display=(t&&t!==c)?'none':''});
 document.querySelectorAll('.card table.netsel').forEach(function(t){var card=t.closest('.card'),vis=[].slice.call(t.rows).filter(function(r){return r.style.display!=='none'}).length,
  n=t.querySelectorAll('input:checked').length;card.querySelector('.none').style.display=vis?'none':'';var lc=card.querySelector('.lc');if(lc)lc.textContent=n+' Netz'+(n==1?'':'e')});
 var all=document.querySelectorAll('tr[data-net]').length/{{ locs|length }},fr=all-Object.keys(taken).length;var f=document.getElementById('free');if(f)f.textContent=fr+' Netz'+(fr==1?'':'e')+' ohne Standort'}
locSync();
</script>{% endblock %}"""

DNSSRC_T = """{% extends "base.html" %}{% block title %}DNS-Quellen{% endblock %}
{% block head %}<style>.mono{font-family:ui-monospace,Consolas,monospace;white-space:nowrap}</style>{% endblock %}{% block body %}
<h1>DNS-Quellen <span class="mut small">– woher der Netzplan DNS-Server, Domain und die DNS-Namen je IP bekommt</span></h1>
<div class="bar"><a class="btn" href="/netzplan">&#8592; Netzplan</a><a class="btn acc" href="/netzplan/dns-quellen?edit=neu">+ DNS-Quelle</a>
<form class="inl" method="post"><input type="hidden" name="csrf" value="{{csrf}}"><input type="hidden" name="act" value="sync"><button {{ 'disabled' if not srcs }}>&#8635; Jetzt abfragen</button></form>
<span class="mut small">läuft auch bei jedem Netz-Scan automatisch mit</span></div>
{% if srcs %}<table><tr><th>Name</th><th>Typ</th><th>Ziel</th><th>Letzte Abfrage</th><th></th></tr>
{% for x in srcs %}<tr{% if not x.enabled %} class="off"{% endif %}><td><b>{{ x.name }}</b><div class="small mut">für: {% if x.nets %}{{ x.nets|map('net_label')|join(', ') }}{% else %}alle Netze{% endif %}</div></td><td class="small">{{ types[x.type] }}</td>
<td class="small">{% if x.type == 'ad' %}<span class="mono">{{ x.servers }}</span>{% if x.user %}<div class="mut">Konto {{ x.user }}</div>{% else %}<div class="mut">ohne Konto – nur Domain und DNS-Server</div>{% endif %}{% else %}{{ dhcpnames.get(x.dhcp) or '– DHCP-Quelle fehlt –' }}{% endif %}</td>
<td class="small">{% set l = x.last %}{% if x.type == 'fw' %}<span class="mut">mit dem DHCP-Abgleich</span>{% set ds = dhcps|selectattr('id', 'equalto', x.dhcp)|first %}{% if ds and ds.type == 'sophos' and not ds.ssh %}<div class="st-warn" style="margin-top:4px">Die Sophos gibt die Gerätenamen nicht per DNS heraus. Für die Namen der dynamischen Geräte in der <a href="/netzplan/dhcp?edit={{ ds.id }}">DHCP-Quelle</a> „Leases per SSH lesen“ einschalten – mit eigenem SSH-Schlüssel, der nur vom Ansible-UI-Server aus erlaubt ist.</div>{% elif ds and ds.type == 'sophos' %}{% set dl = ds.last %}<div style="margin-top:4px">{% if not dl or dl.ssh_ok is not defined %}<span class="mut">SSH-Schlüssel: noch nicht geprüft – in der <a href="/netzplan/dhcp?edit={{ ds.id }}">DHCP-Quelle</a> „Speichern &amp; Verbindung testen“</span>{% elif dl.ssh_ok %}<span class="st-ok">&#10004; SSH-Schlüssel funktioniert</span> <span class="mut">({{ dl.time }}: {{ dl.msg }})</span>{% else %}<span class="st-err">&#10007; SSH-Schlüssel: {{ dl.msg.replace('SSH: ', '', 1) }}</span> <span class="mut">({{ dl.time }}, <a href="/netzplan/dhcp?edit={{ ds.id }}">DHCP-Quelle</a>)</span>{% endif %}</div>{% endif %}{% elif not l %}<span class="mut">noch nie</span>{% elif l.ok %}<span class="st-ok">&#10004; {{ l.time }}</span>{% if l.msg %}<div class="mut">{{ l.msg }}</div>{% endif %}{% else %}<span class="st-err">&#10007; {{ l.time }}: {{ l.msg }}</span>{% endif %}</td>
<td><a class="btn" href="/netzplan/dns-quellen?edit={{ x.id }}">Bearbeiten</a></td></tr>{% endfor %}</table>
{% elif not edit %}<div class="card">Noch keine DNS-Quelle. Mit <b>+ DNS-Quelle</b> das Active Directory oder die Firewall bzw. den Router angeben – dann trägt der Netzplan DNS-Server, Domain und die DNS-Namen selbst ein.</div>{% endif %}
{% if edit %}<div class="card" style="margin-top:14px"><h2 style="margin-top:0;color:var(--text)">{{ 'DNS-Quelle bearbeiten' if edit.id else 'Neue DNS-Quelle' }}</h2>
<form method="post" id="df"><input type="hidden" name="csrf" value="{{csrf}}"><input type="hidden" name="id" value="{{ edit.id or '' }}"><div class="grid">
<div><label>Typ</label><select name="type" onchange="ty()">{% for k, v in types.items() %}<option value="{{ k }}" {{ 'selected' if edit.type == k }}>{{ v }}</option>{% endfor %}</select></div>
<div><label>Name</label><input name="name" value="{{ edit.name or '' }}" placeholder="z. B. Active Directory Büro"></div>
<div class="f-ad"><label>Domänencontroller (IP-Adressen, mehrere mit Komma)</label><input name="ip" class="mono" value="{{ edit.servers or '' }}" placeholder="z. B. 192.168.0.1, 192.168.0.2, …"></div>
<div class="f-ad"><label>Konto <span class="mut">(für alle DNS-Namen je IP)</span></label><input name="ad_user" value="{{ edit.user or '' }}" placeholder="z. B. benutzer@firma.local" autocomplete="off"></div>
<div class="f-ad"><label>Passwort</label><input name="ad_password" type="password" autocomplete="new-password" placeholder="{{ 'gespeichert – leer lassen = unverändert' if edit.has_pw else '' }}"></div>
<div class="f-fw"><label>Firewall / Router</label><select name="dhcp"><option value="">– wählen –</option>{% for x in dhcps %}<option value="{{ x.id }}" {{ 'selected' if edit.dhcp == x.id }}>{{ x.name }}</option>{% endfor %}</select>
{% if not dhcps %}<div class="small mut" style="margin-top:4px">Noch keine angebunden – zuerst unter <a href="/netzplan/dhcp?edit=neu">DHCP-Quellen</a> anlegen.</div>{% endif %}</div>
</div>
<div style="display:flex;gap:18px;flex-wrap:wrap;margin-top:10px"><label class="plain"><input type="checkbox" name="enabled" value="1" {{ 'checked' if edit.enabled }}> aktiv</label></div>
{% if nets %}<div style="margin-top:12px"><label>Gilt für die Netze <span class="mut f-fw">(keins ausgewählt = alle Netze, die die Firewall kennt)</span></label>
<div style="margin-top:4px"><select class="nsf" style="width:auto" title="nur Netze dieser Quelle zeigen – ausgeblendete Haken bleiben erhalten" onchange="var v=this.value;this.parentNode.nextElementSibling.querySelectorAll('tr[data-src]').forEach(r=>r.style.display=(!v||r.dataset.src.split(\'|\').includes(v))?'':'none')"><option value="">alle Quellen</option>{% for q in nets|map(attribute="srcs")|sum(start=[])|unique|sort %}<option>{{ q }}</option>{% endfor %}{% if nets|rejectattr("srcs")|list %}<option value="-">ohne Quelle</option>{% endif %}</select></div><table class="netsel" style="margin-top:4px"><tr><th style="width:30px"><input type="checkbox" class="nall" title="alle gezeigten an/aus" onclick="this.closest('table').querySelectorAll('input[name=nets]').forEach(c=>{if(c.closest('tr').style.display!='none')c.checked=this.checked})"></th><th>Netz</th><th>Adressbereich</th><th>VLAN</th><th>Quelle</th><th>Standort</th></tr>{% for x in nets %}<tr data-src="{{ x.srcs|join('|') or '-' }}" onclick="if(event.target.tagName!='INPUT'){var c=this.querySelector('input');c.checked=!c.checked;c.onchange()}" style="cursor:pointer"><td><input type="checkbox" name="nets" value="{{ x.id }}" onchange="var t=this.closest('table'),a=t.querySelectorAll('input[name=nets]');t.querySelector('.nall').checked=[...a].every(c=>c.checked)" {{ 'checked' if x.id in (edit.nets or []) }}></td><td>{{ x.name or x.cidr }}</td><td class="mono small">{{ x.cidr }}</td><td class="small">{{ x.vlan or '–' }}</td><td class="small mut">{{ x.srcs|join(', ') or '–' }}</td><td class="small mut">{{ x.location or '–' }}</td></tr>{% endfor %}</table><script>document.currentScript.previousElementSibling.querySelector('.nall').checked=[...document.currentScript.previousElementSibling.querySelectorAll('input[name=nets]')].every(c=>c.checked)</script></div>{% else %}<div class="f-ad flash plan" style="margin-top:12px">Im Netzplan gibt es noch keine Netze – das Active Directory braucht aber die Netze, für die es gilt. Zuerst im <a href="/netzplan">Netzplan</a> Netze anlegen oder von den DHCP-Quellen übernehmen.</div>{% endif %}
<div class="hint" id="hint"></div>
<div id="adres" class="small" style="margin-top:8px"></div>
<p><button class="acc" name="act" value="save">Speichern &amp; abfragen</button> <button type="button" class="f-ad" onclick="adTest(this)">&#128268; Verbindung &amp; Konto testen</button> <a class="btn" href="/netzplan/dns-quellen">Abbrechen</a>
{% if edit.id %}<button class="danger" name="act" value="delete" formnovalidate onclick="return confirm('DNS-Quelle löschen?')">Löschen</button>{% endif %}</p></form></div>
<script>
var HINTS={{ hints|tojson }};
function ty(){var t=document.querySelector('#df select[name=type]').value;
 document.querySelectorAll('#df .f-ad').forEach(function(e){e.style.display=t==='ad'?'':'none'});
 document.querySelectorAll('#df .f-fw').forEach(function(e){e.style.display=t==='fw'?'':'none'});
 document.getElementById('hint').textContent=HINTS[t]||'';document.getElementById('adres').innerHTML=''}
ty();
function adTest(b){var f=b.form,r=document.getElementById('adres');r.innerHTML='<span class="spin">&#10227;</span> teste …';b.disabled=true;
 fetch('/netzplan/ad/test',{method:'POST',body:new FormData(f)}).then(function(x){return x.json()}).then(function(j){
  r.innerHTML=j.lines.map(function(l){var c=l[0]===true?'st-ok':l[0]===false?'st-err':'mut',i=l[0]===true?'&#10004;':l[0]===false?'&#10008;':'&#8505;';
   var d=document.createElement('div');d.className=c;d.textContent=l[1];return '<div class="'+c+'">'+i+' '+d.innerHTML+'</div>'}).join('')
 }).catch(function(){r.innerHTML='<span class="st-err">Test fehlgeschlagen.</span>'}).finally(function(){b.disabled=false})}
</script>{% endif %}{% endblock %}"""

DHCP_T = """{% extends "base.html" %}{% block title %}DHCP-Quellen{% endblock %}
{% block head %}<style>.mono{font-family:ui-monospace,Consolas,monospace;white-space:nowrap}</style>{% endblock %}{% block body %}
<h1>DHCP-Quellen <span class="mut small">– woher der Netzplan weiß, was dynamisch und was statisch ist</span></h1>
<div class="bar"><a class="btn" href="/netzplan">&#8592; Netzplan</a><a class="btn acc" href="/netzplan/dhcp?edit=neu">+ DHCP-Quelle</a>
<form class="inl" method="post"><input type="hidden" name="csrf" value="{{csrf}}"><input type="hidden" name="act" value="sync"><button {{ 'disabled' if running or not srcs }}>{% if running %}<span class="spin">&#10227;</span> Abgleich läuft …{% else %}&#8635; Jetzt abgleichen{% endif %}</button></form>
<span class="mut small">{% if dhcp_last %}letzter Abgleich {{ dhcp_last }} · {% endif %}läuft auch bei jedem Netz-Scan automatisch mit</span>
<a class="btn small" id="syncdone" href="/netzplan/dhcp" style="display:none;border-color:var(--ok);color:var(--ok)" title="Deine Eingaben unten werden nicht automatisch verworfen – erst speichern, dann neu laden">&#10004; Abgleich fertig – Ergebnis anzeigen</a></div>
{% if running %}<script>(function p(){fetch('/netzplan/dhcp/status').then(function(r){return r.json()}).then(function(s){if(s.running)return setTimeout(p,4000);
 if(document.getElementById('dsedit'))document.getElementById('syncdone').style.display='';else location.reload()}).catch(function(){setTimeout(p,8000)})})();</script>{% endif %}
<div class="card small" style="margin-bottom:12px">&#128066; <b>DHCP mithören</b> – Geräte senden bei der Adress-Anfrage ihren Namen als Rundruf ins Netz; Ansible-UI hört nur zu und trägt die Namen bei dynamischen Geräten ein (&#128066; in der Spalte Hostname).
{% if sniff.state == 'an' %}<span class="st-ok">läuft seit {{ sniff.since }}</span> · {{ sniff_n }} Geräte bekannt{% if sniff.count %} · {{ sniff.count }} Anfragen gehört, zuletzt {{ sniff.last }}{% else %}<div class="mut">Seit dem Start noch nichts gehört. Neue Namen kommen, wenn sich ein Gerät neu verbindet (WLAN, Neustart). Kommt dauerhaft nichts an: Der Container muss direkt im Netz hängen (<code>network_mode: host</code> oder macvlan) – hinter dem Docker-NAT oder unter Docker Desktop kommen keine Rundrufe an. Gehört wird nur das Netz, in dem der Container steckt.</div>{% endif %}
{% elif sniff.state == 'fehler' %}<span class="st-err">{{ sniff.error }}</span>{% else %}<span class="mut">aus</span>{% endif %}</div>
{% if srcs %}<table><tr><th>Name</th><th>Typ</th><th>Ziel</th><th>Letzter Abgleich</th><th></th></tr>
{% for x in srcs %}<tr{% if not x.enabled %} class="off"{% endif %}><td><b>{{ x.name }}</b><div class="small mut">für: {% if x.nets %}{{ x.nets|map('net_label')|join(', ') }}{% else %}alle Netze{% endif %}</div></td><td class="small">{{ types[x.type] }}</td><td class="mono small">{{ x.machine if x.type == 'machine' else x.host ~ ((':' ~ x.port) if x.port else '') }}</td>
<td class="small">{% set l = x.last %}{% if not l %}<span class="mut">noch nie</span>{% elif l.ok %}<span class="st-ok">&#10004; {{ l.time }}</span> · {{ l.pools }} Pool(s), {{ l.static }} Reservierung(en), {{ l.dynamic }} dynamisch{% if l.ssh_ok is defined %}<div>{% if l.ssh_ok %}<span class="st-ok">&#10004; {{ l.time }}</span> · <span class="mut">{{ l.msg }}</span>{% else %}<span class="st-err">&#10007; {{ l.time }} · {{ l.msg }}</span>{% if l.ssh_ok_time %} <span class="mut">(zuletzt ok: {{ l.ssh_ok_time }})</span>{% endif %}{% endif %}</div>{% elif l.msg %}<div class="mut">{{ l.msg }}</div>{% endif %}{% else %}<span class="st-err">&#10007; {{ l.time }}: {{ l.msg }}</span>{% endif %}</td>
<td><a class="btn" href="/netzplan/dhcp?edit={{ x.id }}">Bearbeiten</a></td></tr>{% endfor %}</table>
{% elif not edit %}<div class="card">Noch keine DHCP-Quelle. Mit <b>+ DHCP-Quelle</b> den DHCP-Server anbinden – dann trägt der Netzplan Pools, Reservierungen (statisch) und vergebene Adressen (dynamisch) selbst ein.</div>{% endif %}
{% if report and not running %}<div class="hint">Letzter Abgleich: {{ report|join(' · ') }}</div>{% endif %}
{% if edit %}<div class="card" id="dsedit" style="margin-top:14px"><h2 style="margin-top:0;color:var(--text)">{{ 'DHCP-Quelle bearbeiten' if edit.id else 'Neue DHCP-Quelle' }}</h2>
<form method="post" id="df"><input type="hidden" name="csrf" value="{{csrf}}"><input type="hidden" name="id" value="{{ edit.id or '' }}"><div class="grid">
<div><label>Typ</label><select name="type" onchange="ty()">{% for k, v in types.items() %}<option value="{{ k }}" {{ 'selected' if edit.type == k }}>{{ v }}</option>{% endfor %}</select></div>
<div><label>Name</label><input name="name" value="{{ edit.name or '' }}" placeholder="z. B. Sophos Büro"></div>
<div class="f-net"><label>Adresse (IP oder Name)</label><input name="host" value="{{ edit.host or '' }}" placeholder="z. B. 192.168.0.1"></div>
<div class="f-net"><label>Port <span class="mut" id="pdef"></span></label><input name="port" type="number" value="{{ edit.port or '' }}"></div>
<div class="f-net"><label id="ulab">Benutzer</label><input name="user" value="{{ edit.user or '' }}" autocomplete="off"></div>
<div class="f-net"><label id="plab">Passwort</label><input name="password" type="password" autocomplete="new-password" placeholder="{{ 'gespeichert – leer lassen = unverändert' if edit.has_pw else '' }}"></div>
<div class="f-mac"><label>Maschine mit dem DHCP-Server</label><select name="machine"><option value="">– wählen –</option>{% for h in hostlist %}<option value="{{ h.name }}" {{ 'selected' if edit.machine == h.name }}>{{ h.display or h.name }} ({{ h.group }})</option>{% endfor %}</select></div>
</div>
<div style="display:flex;gap:18px;flex-wrap:wrap;margin-top:10px"><label class="plain f-tls"><input type="checkbox" name="tls_verify" value="1" {{ 'checked' if edit.tls_verify }}> Zertifikat prüfen</label>
<label class="plain f-https"><input type="checkbox" name="https" value="1" {{ 'checked' if edit.https }}> HTTPS</label>
<label class="plain"><input type="checkbox" name="enabled" value="1" {{ 'checked' if edit.enabled }}> aktiv</label></div>
<div class="f-sophos" style="margin-top:12px;border:1px solid var(--line);border-radius:8px;padding:10px 12px">
<label class="plain"><input type="checkbox" name="ssh" value="1" {{ 'checked' if edit.ssh }} onchange="document.getElementById('sshbox').style.display=this.checked?'':'none'"> <b>Dynamische Leases mit Gerätenamen per SSH lesen</b></label>
<div class="small mut">Die Sophos-API liefert nur Pools und Reservierungen. Die gerade vergebenen Adressen mit Gerätenamen (z. B. Handys) gibt es nur per SSH – Ansible-UI liest dort nur die Lease-Datei und ändert nichts.</div>
<div id="sshbox" style="{{ '' if edit.ssh else 'display:none' }};margin-top:8px">
<div class="small">SSH auf der Sophos geht nur mit dem Konto <b>admin</b>. Darum <b>kein Passwort</b>, sondern ein eigener Schlüssel, der nur vom Ansible-UI-Server aus benutzt werden darf:</div>
<ol class="small" style="margin:6px 0 8px 18px;padding:0">
<li>Auf der Sophos unter <b>Verwaltung → Gerätezugriff</b> (Administration → Device access) „<b>Authentifizierung mit öffentlichem Schlüssel für admin</b>“ (Public key authentication for admin) aktivieren und diesen Schlüssel hinzufügen:
<div style="display:flex;gap:6px;margin:4px 0"><input class="mono" readonly value="{{ sophos_key }}" style="flex:1;font-size:12px" onclick="this.select()"><button type="button" onclick="var i=this.previousElementSibling,b=this,ok=function(){b.textContent='Kopiert ✓';setTimeout(function(){b.textContent='Kopieren'},1500)},old=function(){i.focus();i.select();try{document.execCommand('copy');ok()}catch(e){b.textContent='Strg+C drücken'}};if(navigator.clipboard&&window.isSecureContext){navigator.clipboard.writeText(i.value).then(ok,old)}else{old()}">Kopieren</button></div></li>
<li>SSH in der Tabelle der Zonen <b>nicht</b> für ganze Zonen freigeben, sondern unten unter „<b>Ausnahmeliste für lokale Dienste</b>“ (Local service ACL exception) eine Regel anlegen: Dienst SSH, Quelle = nur die IP von Ansible-UI{% if my_ip %} (<span class="mono">{{ my_ip }}</span>){% endif %}, Aktion Akzeptieren.</li>
<li>Speichern &amp; Verbindung testen.</li></ol>
<div style="max-width:160px"><label>SSH-Port</label><input name="ssh_port" type="number" value="{{ edit.ssh_port or 22 }}"></div></div></div>
{% if nets %}<div style="margin-top:12px"><label>Gilt für die Netze <span class="mut">(keins ausgewählt = alle Netze, die die Quelle kennt)</span></label>
<div style="margin-top:4px"><select class="nsf" style="width:auto" title="nur Netze dieser Quelle zeigen – ausgeblendete Haken bleiben erhalten" onchange="var v=this.value;this.parentNode.nextElementSibling.querySelectorAll('tr[data-src]').forEach(r=>r.style.display=(!v||r.dataset.src.split(\'|\').includes(v))?'':'none')"><option value="">alle Quellen</option>{% for q in nets|map(attribute="srcs")|sum(start=[])|unique|sort %}<option>{{ q }}</option>{% endfor %}{% if nets|rejectattr("srcs")|list %}<option value="-">ohne Quelle</option>{% endif %}</select></div><table class="netsel" style="margin-top:4px"><tr><th style="width:30px"><input type="checkbox" class="nall" title="alle gezeigten an/aus" onclick="this.closest('table').querySelectorAll('input[name=nets]').forEach(c=>{if(c.closest('tr').style.display!='none')c.checked=this.checked})"></th><th>Netz</th><th>Adressbereich</th><th>VLAN</th><th>Quelle</th><th>Standort</th></tr>{% for x in nets %}<tr data-src="{{ x.srcs|join('|') or '-' }}" onclick="if(event.target.tagName!='INPUT'){var c=this.querySelector('input');c.checked=!c.checked;c.onchange()}" style="cursor:pointer"><td><input type="checkbox" name="nets" value="{{ x.id }}" onchange="var t=this.closest('table'),a=t.querySelectorAll('input[name=nets]');t.querySelector('.nall').checked=[...a].every(c=>c.checked)" {{ 'checked' if x.id in (edit.nets or []) }}></td><td>{{ x.name or x.cidr }}</td><td class="mono small">{{ x.cidr }}</td><td class="small">{{ x.vlan or '–' }}</td><td class="small mut">{{ x.srcs|join(', ') or '–' }}</td><td class="small mut">{{ x.location or '–' }}</td></tr>{% endfor %}</table><script>document.currentScript.previousElementSibling.querySelector('.nall').checked=[...document.currentScript.previousElementSibling.querySelectorAll('input[name=nets]')].every(c=>c.checked)</script></div>{% endif %}
<div class="hint" id="hint"></div>
<p><button class="acc" name="act" value="save">Speichern</button> <button name="act" value="test">&#128268; Speichern &amp; Verbindung testen</button> <a class="btn" href="/netzplan/dhcp">Abbrechen</a>
{% if edit.id %}<button class="danger" name="act" value="delete" formnovalidate onclick="return confirm('DHCP-Quelle löschen?')">Löschen</button>{% endif %}</p></form>
{% if test %}{% if test.ok %}<div class="flash ok">&#10004; Verbindung klappt: {{ test.pools|length }} Pool(s), {{ test.leases|selectattr('kind', 'equalto', 'static')|list|length }} Reservierung(en), {{ test.leases|selectattr('kind', 'equalto', 'dynamic')|list|length }} dynamisch{% if test.note %} – {{ test.note }}{% endif %}. Übernommen wird beim Abgleich.</div>
{% if test.pools %}<div class="small">Pools: {% for a, b in test.pools %}<span class="mono">{{ a }} – {{ b }}</span>{{ ', ' if not loop.last }}{% endfor %}</div>{% endif %}
{% for o in test.opts or [] %}<div class="small">Netz bei {{ o.ref }}: Gateway <span class="mono">{{ o.gateway or '–' }}</span> · DNS <span class="mono">{{ (o.dns or [])|join(', ') or '–' }}</span> · Domain {{ o.domain or '–' }}</div>{% endfor %}
{% if test.leases %}<table style="margin-top:8px"><tr><th>IP</th><th>MAC</th><th>Name</th><th>Art</th></tr>{% for l in test.leases[:50] %}<tr><td class="mono">{{ l.ip }}</td><td class="mono">{{ l.mac }}</td><td>{{ l.name }}</td><td class="small">{{ {'static': 'Reservierung (statisch)', 'dynamic': 'dynamisch', 'manual': 'statisch (am Gerät)'}[l.kind] }}</td></tr>{% endfor %}</table>{% if test.leases|length > 50 %}<div class="mut small">… und {{ test.leases|length - 50 }} weitere</div>{% endif %}{% endif %}
{% else %}<div class="flash err">&#10007; {{ test.msg }}</div>{% endif %}{% endif %}</div>
<script>
var HINTS={{ hints|tojson }},PORTS={sophos:'4444',opnsense:'443',mikrotik:'443 / 80',fritzbox:'49000'},
 ULAB={opnsense:'API-Key'},PLAB={opnsense:'API-Secret'};
function ty(){var t=document.querySelector('#df select[name=type]').value,m=t==='machine';
 document.querySelectorAll('#df .f-net').forEach(function(e){e.style.display=m?'none':''});
 document.querySelectorAll('#df .f-mac').forEach(function(e){e.style.display=m?'':'none'});
 document.querySelectorAll('#df .f-tls').forEach(function(e){e.style.display=(m||t==='fritzbox')?'none':''});
 document.querySelectorAll('#df .f-https').forEach(function(e){e.style.display=t==='mikrotik'?'':'none'});
 document.querySelectorAll('#df .f-sophos').forEach(function(e){e.style.display=t==='sophos'?'':'none'});
 document.getElementById('pdef').textContent=PORTS[t]?'(leer = '+PORTS[t]+')':'';
 document.getElementById('ulab').textContent=ULAB[t]||'Benutzer';document.getElementById('plab').textContent=PLAB[t]||'Passwort';
 document.getElementById('hint').textContent=HINTS[t]||''}
ty();
</script>{% endif %}{% endblock %}"""

TFA_APPS = """<div class="hint">Authenticator-App, z. B. Microsoft Authenticator, Google Authenticator, Aegis, 2FAS oder Bitwarden.</div>"""

TFA_QR = """{% if qr %}<div style="background:#fff;padding:6px;border-radius:8px;width:fit-content;margin:10px auto">{{ qr|safe }}</div>{% endif %}
<details {{ '' if qr else 'open' }}><summary class="mut small">Code nicht scanbar? Geheimnis zum Abtippen</summary>
<pre style="user-select:all;text-align:center;letter-spacing:.1em">{{ secret }}</pre><div class="hint">Typ: zeitbasiert (TOTP), 6 Ziffern, 30 Sekunden</div></details>"""

SETUP = """{% extends "base.html" %}{% block title %}Ersteinrichtung{% endblock %}{% block body %}
<div class="card" style="max-width:460px;margin:50px auto"><h1>&#9881; Ansible-UI einrichten</h1>
<div class="mut small" style="margin-bottom:10px">Schritt {{ step }} von {{ 2 if step == 2 or tfa else 1 }}</div>
{% if step == 1 %}<p class="mut">Willkommen! Lege zuerst den Admin-Zugang fest. Der Admin sieht und darf alles; weitere Benutzer legst du später an.</p>
<form method="post"><input type="hidden" name="csrf" value="{{ session.setup_csrf }}"><input type="hidden" name="step" value="1">
<label>Admin-Benutzername</label><input name="user" value="{{ user }}" required pattern="[A-Za-z0-9][A-Za-z0-9._@-]{1,40}" autocomplete="username">
<label>Passwort (mind. 10 Zeichen)</label><input name="password" type="password" minlength="10" required autocomplete="new-password" autofocus>
<label>Passwort wiederholen</label><input name="password2" type="password" minlength="10" required autocomplete="new-password">
<label class="plain" style="display:block;margin-top:12px"><input type="checkbox" name="tfa" value="1" {{ 'checked' if tfa }}> Zwei-Faktor-Anmeldung (2FA) einrichten – empfohlen</label>
<div class="hint">Bei der Anmeldung wird dann zusätzlich ein 6-stelliger Code aus einer Authenticator-App abgefragt.</div>
<p><button class="acc">Weiter</button></p></form>
{% else %}<p>Scanne den QR-Code mit deiner Authenticator-App und gib den angezeigten Code ein.</p>""" + TFA_APPS + TFA_QR + """
<form method="post"><input type="hidden" name="csrf" value="{{ session.setup_csrf }}"><input type="hidden" name="step" value="2">
<label>6-stelliger Code</label><input name="code" inputmode="numeric" autocomplete="one-time-code" pattern="[0-9 ]{6,7}" maxlength="7" required autofocus style="font-size:20px;letter-spacing:.2em;text-align:center">
<p><button class="acc">Einrichtung abschließen</button></p></form>
<form method="post"><input type="hidden" name="csrf" value="{{ session.setup_csrf }}"><input type="hidden" name="step" value="back"><button class="small">&#8592; zurück</button></form>{% endif %}
<p class="hint">Hinweis: Bis die Einrichtung abgeschlossen ist, kann jeder, der diese Seite erreicht, den Admin anlegen.</p></div>{% endblock %}"""

LOGIN_CODE = """{% extends "base.html" %}{% block title %}Anmelden{% endblock %}{% block body %}
<div class="card" style="max-width:360px;margin:80px auto"><h1>Bestätigungscode</h1>
<p class="mut">Angemeldet als <b>{{ user }}</b>. Bitte den 6-stelligen Code aus deiner Authenticator-App eingeben.</p>
<form method="post"><input name="code" inputmode="numeric" autocomplete="one-time-code" pattern="[0-9 ]{6,7}" maxlength="7" required autofocus style="font-size:22px;letter-spacing:.25em;text-align:center">
<p><button class="acc">Anmelden</button> <a class="btn" href="/login">Abbrechen</a></p></form>
<div class="hint">Handy verloren? Ein Admin kann die 2FA für Benutzer zurücksetzen. Für den Admin selbst: siehe README („Zugang wiederherstellen“).</div></div>{% endblock %}"""

TWO_FACTOR = """{% extends "base.html" %}{% block title %}Zwei-Faktor-Anmeldung{% endblock %}{% block body %}
<div class="card" style="max-width:480px;margin:30px auto"><h1>Zwei-Faktor-Anmeldung</h1>
{% if on %}<p><span class="st-ok">&#10004; eingeschaltet</span> – bei der Anmeldung wird nach dem Passwort ein Code aus der Authenticator-App abgefragt.</p>
<form method="post"><input type="hidden" name="csrf" value="{{csrf}}"><input type="hidden" name="act" value="off">
<label>Zum Ausschalten aktuellen Code eingeben</label><input name="code" inputmode="numeric" autocomplete="one-time-code" maxlength="7" required>
<p><button class="danger">Ausschalten</button></p></form>
{% elif pend %}<p>Scanne den QR-Code mit deiner Authenticator-App und bestätige mit dem angezeigten Code.</p>""" + TFA_APPS + TFA_QR.replace("{{ secret }}", "{{ pend.secret }}") + """
<form method="post"><input type="hidden" name="csrf" value="{{csrf}}"><input type="hidden" name="act" value="confirm">
<label>6-stelliger Code</label><input name="code" inputmode="numeric" autocomplete="one-time-code" pattern="[0-9 ]{6,7}" maxlength="7" required autofocus style="font-size:20px;letter-spacing:.2em;text-align:center">
<p><button class="acc">Einschalten</button></p></form>
<form method="post"><input type="hidden" name="csrf" value="{{csrf}}"><input type="hidden" name="act" value="cancel"><button class="small">Abbrechen</button></form>
{% else %}<p><span class="st-warn">aus</span> – die Anmeldung erfolgt nur mit dem Passwort.</p>
<p class="mut">Mit 2FA wird nach dem Passwort zusätzlich ein 6-stelliger Code aus einer App auf deinem Handy abgefragt. Ein gestohlenes Passwort allein reicht dann nicht mehr.</p>
<form method="post"><input type="hidden" name="csrf" value="{{csrf}}"><input type="hidden" name="act" value="start"><button class="acc">Einrichten</button></form>{% endif %}
</div>{% endblock %}"""

NETPLAN = """{% extends "base.html" %}{% block title %}Netzplan{% endblock %}
{% block head %}<style>
.ni{display:grid;grid-template-columns:repeat(7,max-content);gap:6px 40px}dialog .ni{grid-template-columns:repeat(auto-fill,minmax(170px,1fr));gap:6px 20px}dialog .ni div{white-space:normal}@media(max-width:1750px){.ni{grid-template-columns:repeat(auto-fill,minmax(190px,1fr))}}.ni label{margin:4px 0 0;white-space:nowrap}.ni div{font-family:ui-monospace,Consolas,monospace;white-space:nowrap}
.mono{font-family:ui-monospace,Consolas,monospace;white-space:nowrap}
table.ipt td.nw{white-space:nowrap}table.ipt th[data-arr]::after{content:attr(data-arr);color:var(--acc)}table.ipt th{user-select:none}.tag.pt{margin:1px 3px 1px 0;white-space:nowrap;font-size:11px}details.fq summary{cursor:pointer;list-style:none;white-space:nowrap}details.fq summary::-webkit-details-marker{display:none}details.fq summary .tag{cursor:pointer}details.fq[open] summary .tag{background:var(--acc);color:#111}details.fq div{padding-left:2px}.warngrp{display:inline-flex;gap:8px;align-items:center;border:1px solid var(--warn);border-radius:8px;padding:4px 4px 4px 12px;background:#2a2513;font-size:13px}.okgrp{border-color:var(--ok);background:#15261b}.okgrp b{color:var(--ok)}.nogrp{border-color:var(--line);background:none}table.ipt{overflow:visible}table.ipt th:first-child{border-top-left-radius:8px}table.ipt th:last-child{border-top-right-radius:8px}table.ipt th{position:sticky;top:0;z-index:3;box-shadow:0 1px 0 var(--line)}table.ipt td{padding:3px 8px;font-size:13px;border-bottom:1px solid #222a36}table.ipt tr[onclick]{cursor:pointer}table.ipt tr:hover td{filter:brightness(1.3)}
tr.k-fest td{background:#15301e}tr.k-dhcp td{background:#123a36}tr.k-virtuell td{background:#152a47}tr.k-reserviert td,tr.k-geplant td{background:#3a3112}
tr.k-alt td{background:#3d1616;text-decoration:line-through;opacity:.7}tr.k-dynamisch td{background:#2e2340}tr.k-unklar td{background:#262d3a}
.on{color:var(--ok)}.off{color:#56606f}.ni label i{font-style:normal;font-size:11px}
.ask{margin-top:12px;border:1px solid var(--warn);border-radius:8px;padding:10px 12px;background:#2a2513}.ask .opt{background:var(--panel);border:1px solid var(--line);border-radius:6px;padding:8px 10px}.ask .opt{padding:10px 12px}.ask .opt .small{margin:4px 0 0;line-height:1.4}.ask .opt .btn{display:inline-block;margin-top:12px}.ask .opt form{margin-top:12px}tr.tgt td{background:#2c2812;font-style:italic}
tr.free.dhcp td{background:#33231b}tr.free.net td,tr.free.bc td,tr.free.gw td{background:#1f2633}
tr.conf td{box-shadow:inset 0 1px 0 var(--err),inset 0 -1px 0 var(--err)}tr.sel td{box-shadow:inset 0 2px 0 var(--acc),inset 0 -2px 0 var(--acc)}tr.sel td:first-child{box-shadow:inset 2px 2px 0 var(--acc),inset 0 -2px 0 var(--acc)}tr.sel td:last-child{box-shadow:inset -2px 2px 0 var(--acc),inset 0 -2px 0 var(--acc)}tr.flash td{animation:fl 1.6s ease-out}@keyframes fl{0%,30%{background:#7a5a12}}
.lg span{display:inline-block;padding:1px 8px;border-radius:4px;margin-right:4px;font-size:12px}.lg span[data-k]{cursor:pointer;border:1px solid transparent;user-select:none}.lg span[data-k]:hover{border-color:var(--mut)}.lg.on span[data-k]{opacity:.4}.lg.on span[data-k].act{opacity:1;border-color:var(--acc)}
.hg{display:inline-block;width:0}.hg.on{width:auto;margin-right:4px;animation:hgr 1.6s linear infinite}@keyframes hgr{0%,40%{transform:rotate(0)}50%,90%{transform:rotate(180deg)}100%{transform:rotate(180deg)}}
.lcnt{display:inline-block;min-width:18px;padding:0 5px;margin-left:3px;border-radius:9px;background:rgba(255,255,255,.12);text-align:center;font-weight:600}
.btn.acc .lcnt{background:rgba(0,0,0,.28);color:#fff}
.netbtn{display:inline-flex;flex-direction:column;line-height:1.2;cursor:grab;user-select:none;-webkit-user-drag:none;touch-action:none}
.netbtn.lift{position:fixed;z-index:1000;pointer-events:none;cursor:grabbing;transform:rotate(-2deg) scale(1.05);box-shadow:0 10px 28px rgba(0,0,0,.55),0 0 0 2px var(--acc);opacity:.95}
.netph{display:inline-block;border:2px dashed var(--acc);border-radius:8px;background:rgba(255,140,0,.08);box-sizing:border-box;transition:width .1s}
body.netdrag,body.netdrag *{cursor:grabbing!important}.netmsg{position:fixed;z-index:1001;padding:6px 12px;border-radius:6px;font-size:13px;pointer-events:none}.netbtn small{font-size:11px;opacity:.8}
/* eine feste Breite für die ganze Seite – bei jedem Netz und Standort gleich, zentriert */
body main{max-width:2400px}table.ipt{width:100%;table-layout:fixed}table.ipt tr:first-child th:nth-child(1){width:2%}table.ipt tr:first-child th:nth-child(2){width:1.2%}table.ipt tr:first-child th:nth-child(3){width:7.5%}table.ipt tr:first-child th:nth-child(4){width:9%}table.ipt tr:first-child th:nth-child(5){width:7%}table.ipt tr:first-child th:nth-child(6){width:9%}table.ipt tr:first-child th:nth-child(7){width:5.5%}table.ipt tr:first-child th:nth-child(8){width:6.5%}table.ipt tr:first-child th:nth-child(9){width:6%}table.ipt tr:first-child th:nth-child(10){width:9.5%}table.ipt tr:first-child th:nth-child(11){width:16%}table.ipt tr:first-child th:nth-child(12){width:7.5%}table.ipt tr:first-child th:nth-child(14){width:5.5%}table.ipt td:nth-child(5),table.ipt td:nth-child(9),table.ipt td:nth-child(10){white-space:nowrap;overflow:hidden;text-overflow:ellipsis}table.ipt td:nth-child(6),table.ipt td:nth-child(7),table.ipt td:nth-child(8){overflow-wrap:anywhere}table.ipt th{white-space:nowrap}table.ipt td.hn,table.ipt td.mach{white-space:nowrap;overflow:hidden;text-overflow:ellipsis}table.ipt td:last-child{overflow:hidden}td.pcell.pfold{white-space:nowrap;overflow:hidden}td.pcell.popen{white-space:normal}td.pcell .px{display:none}td.pcell.popen .px{display:inline-block}.tag.pmore{cursor:pointer;font-size:11px;margin:1px 3px 1px 0;background:var(--acc);color:#111}table.ipt td.note{white-space:nowrap;overflow:hidden;text-overflow:ellipsis}
</style>{% endblock %}{% block body %}
<h1>IP-Netzplan</h1>
{% if nlocs %}<div class="bar"><span class="mut small" style="width:70px">&#128205; Standort</span>
 <a class="btn {{ 'acc' if not loc }}" href="/netzplan?standort=">Alle <span class="small lcnt">{{ allnets|length }}</span></a>
 {% for l in nlocs %}<a class="btn {{ 'acc' if loc == l }}" href="/netzplan?standort={{ l|urlencode }}">{{ 'ohne Standort' if l == '-' else l }} <span class="small lcnt">{{ loc_counts[l] }}</span></a>{% endfor %}</div>{% endif %}
<div class="bar">{% set dupc = allnets|map(attribute='cidr')|list %}{% for x in nets %}<a class="btn netbtn {{ 'acc' if n and x.id == n.id }}" href="/netzplan?netz={{ x.id }}" draggable="false" data-id="{{ x.id }}" title="Klicken = Netz öffnen · mit gedrückter Maustaste ziehen = Reihenfolge ändern (wird sofort gespeichert)">{{ x.name or x.cidr }}<small>{{ x.cidr }} · {{ stats[x.id] }} belegt{% if x.dsrc_name and dupc.count(x.cidr) > 1 %} · {{ x.dsrc_name }}{% endif %}</small></a>{% endfor %}
{% if orphans %}<a class="btn netbtn {{ 'acc' if not n }}" href="/netzplan?netz=-">Ohne Netz<small>{{ orphans|length }} Einträge</small></a>{% endif %}
<button type="button" onclick="netDlg({})">+ Netz</button></div>
<div class="bar">{% set mdhcp = n and not scanning and ("DHCP-Pool" in missing or "Gateway" in missing) %}{% set mdns = n and not scanning and ("DNS-Server" in missing or "Domain" in missing) %}{% set zhid = (n.zones_hidden or {}) if n else {} %}{% set incomplete = n and (missing or zhid) and not scanning %}{% set mdns = mdns or (n and zhid and not scanning) %}<span class="{{ 'warngrp' if incomplete else 'warngrp okgrp' if n else 'warngrp nogrp' }}" title="{% if incomplete %}{% if not sc %}Tipp: zuerst „Netz scannen“ – dabei werden DHCP-Server und DNS-Namen abgefragt. {% endif %}{% if "DHCP-Pool" in missing %}Ohne DHCP-Pool lässt sich nicht unterscheiden, welche Adressen dynamisch und welche statisch sind. {% endif %}Von Hand: „Netz bearbeiten“.{% else %}Gateway, DNS-Server, Domain und DHCP-Pool sind bekannt.{% endif %}">{% if incomplete %}<b>&#9888; {% if missing %}{% set dm = missing|select("in", ["DNS-Server", "Domain"])|list %}{% set om = missing|reject("in", ["DNS-Server", "Domain"])|list %}{% if om %}Fehlt: {{ om|join(", ") }}{% endif %}{% if om and dm %} · {% endif %}{% if dm %}{{ dm|join(" und ") }} {{ "fehlen" if dm|length > 1 else "fehlt" }}<span style="font-weight:normal"> – {% if dns_cov %}in {{ dns_cov|join(" / ") }} ist für dieses Netz {{ "nichts" if dm|length > 1 else "keine" }} eingetragen{% else %}für dieses Netz ist keine DNS-Quelle angegeben{% endif %}</span>{% endif %}{% endif %}{% if missing and zhid %} · {% endif %}{% if zhid %}Weitere Domain gefunden, aber nicht lesbar: {{ zhid|list|join(", ") }} – Zugriffsrechte prüfen{% endif %}</b>{% elif n %}<b>&#10004; Netz vollständig angegeben</b>{% else %}<b class="mut">Quellen</b>{% endif %}<a class="btn {{ "acc" if mdhcp }}" href="/netzplan/dhcp">&#128279; DHCP-Quellen</a><a class="btn {{ "acc" if mdns }}" href="/netzplan/dns-quellen">&#127760; DNS-Quellen</a></span>
<a class="btn" href="/netzplan/standorte">&#128205; Standorte</a>
<button type="button" onclick="entDlg(null)">+ Eintrag</button>
<a class="btn" href="/netzplan/export.xlsx">Excel-Export</a>
<form class="inl" method="post" action="/netzplan/import" enctype="multipart/form-data"><input type="hidden" name="csrf" value="{{csrf}}">
<input type="file" name="file" accept=".xlsx" id="impf" hidden onchange="this.form.submit()"><button type="button" onclick="impf.click()" title="Kopfzeile mit Hostname / MAC / IP (wie im bisherigen Excel); bestehende Einträge bleiben">Excel-Import</button></form></div>
{% if empty_loc %}<div class="card">Dem Standort <b>{{ 'ohne Standort' if loc == '-' else loc }}</b> sind noch keine Netze zugeordnet – unter <a href="/netzplan/standorte">&#128205; Standorte</a> per Haken zuordnen.</div>
{% elif not nets and not orphans %}<div class="card">Noch kein Netz angelegt. Mit <b>+ Netz</b> anlegen (z. B. 192.168.0.0/24) oder das bisherige Excel über <b>Excel-Import</b> einlesen.
Maschinen aus der Maschinenliste erscheinen dann automatisch mit ihren Adressen.</div>{% endif %}
{% if newnets %}<details class="card" style="margin-bottom:12px" {{ 'open' if not nets }}><summary style="cursor:pointer"><b>&#128268; {{ newnets|length }} weitere Netze aus DHCP-Quellen</b> <span class="mut small">– noch nicht im Netzplan</span></summary>
<form method="post" action="/netzplan/netze-uebernehmen" style="margin-top:10px"><input type="hidden" name="csrf" value="{{csrf}}">
<table><tr><th><input type="checkbox" checked onclick="this.closest('table').querySelectorAll('input[name=cidr]').forEach(c=>c.checked=this.checked)"></th><th>Name</th><th>Netz</th><th>VLAN</th><th>Gateway</th><th>DNS-Server</th><th>Domain</th><th>DHCP-Pool</th><th>Quelle</th></tr>
{% for x in newnets %}<tr><td><input type="checkbox" name="cidr" value="{{ x.sid }}:{{ x.cidr }}" checked></td><td>{{ x.name or '–' }}</td><td class="mono">{{ x.cidr }}</td><td>{{ x.vlan or '–' }}</td><td class="mono">{{ x.gateway or '–' }}</td>
<td class="mono">{{ x.dns or '–' }}</td><td>{{ x.domain or '–' }}</td><td class="mono">{% for a, b in x.pools %}<div>{{ a }} – {{ b }}</div>{% else %}–{% endfor %}</td><td class="mut small">{{ x.src }}</td></tr>{% endfor %}</table>
<div style="margin-top:10px"><button class="acc">Ausgewählte Netze übernehmen</button></div></form></details>{% endif %}
{% if n %}<div class="card"><div style="display:flex;gap:10px;align-items:center"><h2 style="margin:0;color:var(--text)">{{ n.name or info.cidr }}</h2>{% if n.vlan %}<span class="tag">VLAN {{ n.vlan }}</span>{% endif %}
<span style="flex:1"></span><button type="button" onclick='netDlg({{ n|tojson }})'>Netz bearbeiten</button></div>
<div style="display:flex;align-items:flex-end;gap:24px"><div class="ni" style="flex:1"><span><label>Netzwerkadressblock</label><div>{{ info.cidr }}</div></span><span><label>Host-/Subnetzanzahl</label><div>{{ info.total }} <span class="mut small">({{ info.count }} nutzbar)</span></div></span>
<span><label>Subnetzmaske</label><div>{{ info.mask }} /{{ info.prefix }}</div></span><span><label>Subnetzanzahl</label><div>{{ subnets }}</div></span>
<span><label>Host-Adressbereich</label><div>{{ info.first }} – {{ info.last }}</div></span><span><label>Broadcast-Adresse</label><div>{{ info.broadcast }}</div></span>
<span><label>Platzhaltermaske</label><div>{{ info.wildcard }}</div></span><span><label>CIDR-Notation</label><div>{{ info.address }}/{{ info.prefix }}</div></span>
<span><label>belegt / frei</label><div>{{ stats[n.id] }} / {{ info.count - stats[n.id] }}</div></span>
<span><label>Gateway{% if n.src and n.src.gateway %} <i class="mut">· {{ n.src.gateway }}</i>{% endif %}</label><div>{{ n.gateway or '–' }}</div></span>
<span><label>DNS-Server{% if n.src and n.src.dns %} <i class="mut">· {{ n.src.dns }}</i>{% endif %}</label><div>{{ n.dns or '–' }}</div>{% if dorder|length > 1 %}<div class="small mut" title="Bei unterschiedlichen Namen gilt der Name der Haupt-Quelle – ändern unter „Netz bearbeiten“">Haupt: {{ n.dnsv[dorder[0]].name }} · 2.: {{ dorder[1:]|map('extract', n.dnsv)|map(attribute='name')|join(', ') }}</div>{% endif %}</span>
<span><label>Domain{% if n.src and n.src.domain %} <i class="mut">· {{ n.src.domain }}</i>{% endif %}</label><div>{{ n.domain or '–' }}</div>{% for z in n.zones or [] %}{% set hz = (n.zones_hidden or {}).get(z) %}{% if z != (n.domain or '')|lower or hz %}<div title="{{ 'Weitere Domain gefunden, aber das AD-Konto darf ' ~ hz ~ ' Einträge nicht lesen – Zugriffsrechte auf die Zone prüfen' if hz else 'weitere DNS-Zone auf dem DNS-Server' }}">{{ z if z != (n.domain or '')|lower else '' }}{% if hz %} <span class="st-warn small">&#9888; {{ hz }} Einträge nicht lesbar</span>{% elif z != (n.domain or '')|lower %} <span class="mut small">· weitere Zone</span>{% endif %}</div>{% endif %}{% endfor %}</span>
<span><label>DHCP-Pool{% if n.pools %} <i class="mut">· DHCP-Server</i>{% endif %}</label><div>{% if n.dhcp_from %}{{ n.dhcp_from }} – {{ n.dhcp_to }}{% endif %}{% for a, b in n.pools or [] %}{% if not (n.dhcp_from == a and n.dhcp_to == b) %}<div>{{ a }} – {{ b }}</div>{% endif %}{% endfor %}{% if not n.dhcp_from and not n.pools %}–{% endif %}</div></span></div><div style="display:flex;flex-direction:column;align-items:flex-end;gap:6px;max-width:280px;margin-left:auto"><span class="small" id="nsc" style="text-align:right">{% if scanning %}<span class="spin">&#10227;</span> <span id="nsp">Scan läuft …</span>{% elif sc %}{% if sc.error %}<span class="st-err">Scan fehlgeschlagen: {{ sc.error }}</span>{% else %}<span class="mut">Letzter Scan {{ sc.time }}: <b>{{ sc.ips|length }}</b> Geräte online · {% if sc.added_list %}<a href="#" onclick="scd.showModal();scd.querySelector('#sc-n').scrollIntoView();return false">{{ sc.added }} neu eingetragen</a>{% else %}{{ sc.added }} neu eingetragen{% endif %} · {% if sc.upd_list %}<a href="#" onclick="scd.showModal();scd.querySelector('#sc-u').scrollIntoView();return false">{{ sc.updated }} ergänzt</a>{% else %}{{ sc.updated }} ergänzt{% endif %}{% if sc.removed %} · {% if sc.gone_list %}<a href="#" onclick="scd.showModal();scd.querySelector('#sc-g').scrollIntoView();return false">{{ sc.removed }} dynamische entfernt</a>{% else %}{{ sc.removed }} dynamische entfernt{% endif %}{% endif %}{% if sc.hint %}<br><span class="st-warn">{{ sc.hint }}</span>{% endif %}</span>{% endif %}{% else %}<span class="mut">Noch nicht gescannt – der Scan trägt Namen (DNS/NetBIOS), MAC und Dienste ein.</span>{% endif %}</span><form class="inl" method="post" action="/netzplan/scan"><input type="hidden" name="csrf" value="{{csrf}}"><input type="hidden" name="netz" value="{{ n.id }}"><button class="acc" {{ 'disabled' if scanning }}>&#128269; Netz / Port scannen</button></form></div></div>{% if n.note %}<div class="hint">{{ n.note }}</div>{% endif %}


</div>{% endif %}
<div class="bar"><input id="q" placeholder="Suchen (Name, IP, MAC, Funktion …) – * und ? als Platzhalter" title="Suche mit Platzhaltern: * = beliebig viele Zeichen, ? = genau ein Zeichen – auch mehrfach, z. B. *5*. Beispiele: *.1 = nur Adressen, die auf .1 enden (nicht .15); 192.168.*.250; sophos* = Wörter, die mit sophos beginnen; *5* = alles mit einer 5. Ohne * wird der Text irgendwo im Eintrag gesucht. Groß/klein ist egal." style="max-width:320px" oninput="flt()"><span class="mut" style="cursor:help;margin:0 4px 0 -2px;font-size:15px" title="Suche mit Platzhaltern: * = beliebig viele Zeichen, ? = genau ein Zeichen – auch mehrfach, z. B. *5*. Beispiele: *.1 = nur Adressen, die auf .1 enden (nicht .15); 192.168.*.250; sophos* = Wörter, die mit sophos beginnen; *5* = alles mit einer 5. Ohne * wird der Text irgendwo im Eintrag gesucht. Groß/klein ist egal.">&#9432;</span>
<select id="fm" style="width:auto" onchange="flt()"><option value="alle">alle Adressen</option><option value="belegt">nur belegte</option><option value="frei">nur freie</option><option value="warn">nur Konflikte / Platzhalter / geplant / unklar</option></select>
<span class="lg small" title="anklicken = nur diese Art zeigen (mehrere möglich), nochmal = aus"><span data-k="k-virtuell" style="background:#152a47">virtuell</span><span data-k="k-reserviert k-geplant" style="background:#3a3112">Platzhalter / geplant</span><span data-k="k-alt" style="background:#3d1616;text-decoration:line-through">außer Betrieb</span><span data-k="conf mdup" style="background:#4a1c1c">mehrfach (IP / MAC)</span><span data-k="k-fest k-unklar" style="background:#15301e" title="IP fest am Gerät eingetragen (außerhalb des DHCP-Pools)">Statisch</span><span data-k="k-dhcp" style="background:#123a36" title="feste Zuordnung (Reservierung) im DHCP-Server">DHCP-Statisch</span><span data-k="k-dynamisch" style="background:#2e2340" title="vom DHCP-Server aus dem Pool vergeben">DHCP-Dynamisch</span><span data-k="dhcp" data-free="1" style="background:#33231b">DHCP-Pool (frei)</span>
{% if sc %}<span class="on">&#9679;</span> online beim letzten Scan{% endif %}</span></div>
{% macro portcell(ip) %}{% set ps = ((sc or {}).get("ports") or {}).get(ip) or [] %}{% if sc and (ip in (sc.ping or []) or (sc.ping is not defined and ip in (sc.ips or []) and not ps)) %}<span class="tag pt" title="antwortet auf Ping (ICMP) beim letzten Scan">ICMP</span>{% endif %}{% set sv = ((sc or {}).get("svc") or {}).get(ip) or {} %}{% for pn in ps|sort %}<span class="tag pt" title="Port {{ pn }} offen beim letzten Scan">{{ ports.get(pn) or sv.get(pn|string) or '' }} <span class="mut">{{ pn }}</span></span>{% endfor %}{% endmacro %}<table class="ipt"><tr><th>#</th><th style="width:14px;padding:0"></th><th>IP</th><th>Hostname</th><th>MAC</th><th>DNS-Name</th><th>Domain</th><th>Funktion</th><th>Typ</th><th>Betriebssystem</th><th>Ports &amp; Dienste</th><th>Maschine</th><th>Notiz</th><th></th></tr>
{% for t in table %}{% for e in t.entries %}<tr {% if loop.first %}id="ip-{{ t.ip }}"{% endif %} class="k-{{ e.kind }}{{ ' conf' if e.conflict }}{{ ' mdup' if e.macdup }}{{ ' tgt' if e.src == 'ziel' }}{{ ' sel' if t.ip == sel_ip }}" data-e='{{ e|tojson }}' onclick="entDlg(this)">
<td class="mut small nw"><span class="hg"></span>{{ t.n }}</td><td style="padding:3px 0">{% if t.online is not none %}<span class="{{ 'on' if t.online else 'off' }}" title="{{ 'online' if t.online else 'nicht erreicht' }} beim letzten Scan">&#9679;</span>{% endif %}</td><td class="mono">{{ t.ip }}{% if t.label %} <span class="small mut">{{ t.label }}</span>{% endif %}</td>
<td class="hn" title="{{ e.name }}">{% if e.src == 'ziel' %}<span class="mut">&#8594; geplant:</span> {% endif %}{% if e.name_dhcp %}<span title="vom Gerät selbst bei der DHCP-Anfrage gesendet (mitgehört, zuletzt {{ e.name_dhcp }}) – zum dauerhaften Übernehmen den Eintrag öffnen und speichern">{{ e.name }} <span class="mut small">&#128066;</span></span>{% else %}{{ e.name }}{% endif %}{% if e.conflict %} <span class="tag sec" title="Diese IP ist mehrfach vergeben">Konflikt</span>{% endif %}</td>
<td class="mono">{{ e.mac }}{% if e.mac_fake %} <span class="tag" title="fiktive / zufällige MAC">fiktiv</span>{% elif e.mac_auto %} <span class="tag" title="aus Info Device">auto</span>{% endif %}{% if e.macdup %} <a class="tag sec" href="/netzplan?ip={{ e.macdup[0].ip }}" onclick="event.stopPropagation();return dupGo('{{ e.macdup[0].ip }}')" title="Diese MAC steht im selben Netz auch bei:&#10;{% for o in e.macdup %}{{ o.ip }} {{ o.name }} ({{ o.net }})&#10;{% endfor %}Anklicken = dorthin springen. Einen der Einträge korrigieren. (Dieselbe MAC in verschiedenen Netzen, z. B. USB-LAN-Adapter an mehreren Standorten, gilt nicht als mehrfach.)">mehrfach: {{ e.macdup[0].ip }}{% if e.macdup|length > 1 %} +{{ e.macdup|length - 1 }}{% endif %}</a>{% endif %}</td>
<td>{% if e.fqdns %}<details class="fq" onclick="event.stopPropagation()"><summary title="{{ e.fqdns|length + 1 }} DNS-Namen – klicken zum Aufklappen">{{ e.dns }} <span class="tag">+{{ e.fqdns|length }}</span></summary>{% for x in e.fqdns %}<div>{{ x }}</div>{% endfor %}</details>{% else %}{{ e.dns }}{% endif %}</td><td>{% set doms = ([e.domain] if e.domain else []) + ((([e.dns] if e.dns else []) + (e.fqdns or []))|map('domain_of')|reject('equalto', '')|list) %}{% if doms %}{% for x in doms|unique %}<div>{{ x }}</div>{% endfor %}{% elif n and n.domain %}<span class="mut">{{ n.domain }}</span>{% endif %}</td><td>{{ e.func }}</td>
<td class="small nw" title="{{ kinds[e.kind] }}{% if e.src == 'maschine' %} · aus der Maschinenliste{% elif e.auto == 'dhcp' %} · vom DHCP-Server{% elif e.auto %} · per Scan{% endif %}">{{ kshort[e.kind] }}{% if e.src == 'ziel' %} (jetzt {{ e.from_ip }}){% elif e.kind == 'geplant' and e.new_ip %} &#8594; {{ e.new_ip }}{% endif %}</td><td class="small nw">{% set ho = hostos.get(e.host) if e.host %}{% if ho %}<span title="aus den Device-Infos der Maschine">{{ ho }}</span>{% elif e.dhcp_os %}<span title="aus der Hersteller-Kennung der DHCP-Anfrage (mitgehört)">{{ e.dhcp_os }}</span>{% elif loop.first %}<span class="mut osg" data-ip="{{ t.ip }}" title="geschätzt beim letzten Scan (offene Ports, TTL der Ping-Antwort)">{{ ((sc or {}).get("os") or {}).get(t.ip, "") }}</span>{% endif %}</td><td class="pcell"{% if loop.first %} data-ip="{{ t.ip }}"{% endif %}>{{ portcell(t.ip) if loop.first }}</td>
<td class="mach" title="{{ (([e.hdisp] if e.host else []) + ((e.vh or [])|map(attribute='disp')|list))|join(', ') }}">{% if e.host %}<a href="/maschine/{{ e.host }}" onclick="event.stopPropagation()">{{ e.hdisp }}</a>{% endif %}{% for v in e.vh or [] %}<div class="nw"><a href="/maschine/{{ v.name }}" onclick="event.stopPropagation()" title="teilt sich diese virtuelle IP">{{ v.disp }}</a></div>{% endfor %}{% if not e.host and not e.vh and e.src != 'ziel' and e.kind not in ('alt', 'geplant', 'reserviert') %}{% if scanhid.get(t.ip) %}<a class="small mut addm" href="/scan?ip={{ t.ip }}" onclick="event.stopPropagation()" title="Unter „Maschinen hinzufügen“ ausgeblendet (seit {{ scanhid[t.ip].time[:16] }}) – wird daher nicht als Maschine angeboten. Klicken, um es dort anzuzeigen und bei Bedarf wieder einzublenden.">&#128065; ausgeblendet</a>{% else %}<a class="small addm" href="/scan?ip={{ t.ip }}" onclick="event.stopPropagation()" title="als Maschine in Ansible-UI aufnehmen (Gruppe, Zugangsprofil wählen, Verbindung testen)">+ als Maschine</a>{% endif %}{% endif %}</td><td class="small note" title="{{ e.note }}">{{ e.note }}</td>
<td class="nw">{% if loop.first and e.src != 'ziel' %}<button type="button" class="small pscan" onclick="event.stopPropagation();portScan('{{ t.ip }}',this)" title="Ports dieses Geräts scannen (1000 häufigste)">Ports scannen</button> {% endif %}{% if e.kind == 'geplant' and e.new_ip and e.src != 'ziel' %}<form class="inl" method="post" action="/netzplan/uebernehmen" onclick="event.stopPropagation()" onsubmit="return confirm('{{ e.name }}: {{ e.ip }} → {{ e.new_ip }} jetzt übernehmen?{{ ' Die Adresse der Maschine wird mit geändert.' if e.host }}')"><input type="hidden" name="csrf" value="{{csrf}}"><input type="hidden" name="id" value="{{ e.id }}"><button class="small">Übernehmen</button></form>{% endif %}</td></tr>
{% else %}<tr {% if t.ip %}id="ip-{{ t.ip }}"{% endif %} class="free {{ t.cls }}{{ ' sel' if t.ip == sel_ip }}" data-ip="{{ t.ip }}" onclick="entDlg(this)"><td class="mut small">{{ t.n }}</td><td style="padding:3px 0">{% if t.online %}<span class="on" title="online beim letzten Scan">&#9679;</span>{% endif %}</td><td class="mono">{{ t.ip }}</td><td colspan="6" class="mut small">{{ t.label or 'frei' }}{% if t.online %} <span class="st-warn">– antwortet, aber kein Eintrag</span>{% endif %}</td><td class="small nw mut">{{ ((sc or {}).get("os") or {}).get(t.ip, "") if t.online }}</td><td>{{ portcell(t.ip) }}</td><td colspan="3"></td></tr>{% endfor %}
{% endfor %}</table>

<dialog id="ed"><form method="post" action="/netzplan/eintrag"><input type="hidden" name="csrf" value="{{csrf}}"><input type="hidden" name="id"><input type="hidden" name="nid" value="{{ n.id if n }}"><input type="hidden" name="orig_ip">
<h2 style="margin-top:0;color:var(--text)" id="edt">Eintrag</h2><div class="grid">
<div><label>IP-Adresse</label><input name="ip" required class="mono" placeholder="z. B. 192.168.0.15"></div>
<div><label>Hostname</label><input name="name" placeholder="z. B. drucker-buero"></div>
<div><label>Weitere Namen</label><input name="aliases" placeholder="z. B. printserver, scan-buero" title="mehrere mit Komma"></div>
<div><label>Typ</label><select name="kind" onchange="kindChg()">{% for k, v in kinds.items() if k != 'unklar' %}<option value="{{ k }}">{{ v }}</option>{% endfor %}</select></div>
<div id="nipw"><label>Neue IP (geplant)</label><input name="new_ip" class="mono" placeholder="Ziel-Adresse der Änderung"></div>
<div><label>MAC-Adresse</label><div style="display:flex;gap:6px"><input name="mac" class="mono" placeholder="AA:BB:CC:DD:EE:FF"><button type="button" onclick="rndMac()" title="zufällige, lokal verwaltete MAC (02:…) erzeugen">zufällig</button></div>
<label class="plain" style="font-size:12px"><input type="checkbox" name="mac_fake" value="1"> fiktive MAC (Platzhalter / Zufalls-MAC)</label></div>
<div><label>DNS-Name <span class="mut">(Hauptname, z. B. drucker.firma.local)</span></label><input name="dns"></div>
<div style="grid-column:span 2"><label>Weitere DNS-Namen <span class="mut">(einer pro Zeile)</span></label><textarea name="fqdns" rows="3" class="mono" style="width:100%"></textarea></div>
<div><label>Domain</label><input name="domain" placeholder="{{ n.domain if n else '' }}"></div>
<div><label>Funktion</label><input name="func" placeholder="z. B. Drucker Büro"></div>
<div id="hcell" style="grid-column:1 / -1"><div id="hsw"><label>Maschine (Verknüpfung) <span class="mut" style="cursor:help" title="Verbindet diese IP mit einer Maschine aus der Maschinenliste (die Ansible-UI verwaltet und patcht).">&#9432;</span></label><select name="host"><option value="">– keine –</option>{% for h in hostlist %}{% if loop.changed(h.net) %}{% if not loop.first %}</optgroup>{% endif %}<optgroup label="{{ h.net }}">{% endif %}<option value="{{ h.name }}">{{ h.disp }}{% if h.ip %} · {{ h.ip }}{% endif %}</option>{% if loop.last %}</optgroup>{% endif %}{% endfor %}</select>
<div class="small mut" style="margin-top:4px">Gehört diese IP zu einer Maschine aus der <a href="/">Maschinenliste</a> (die Ansible-UI patcht), hier auswählen: Dann kommt das Betriebssystem aus deren Device-Infos, die IP erscheint auf der Seite der Maschine, und eine IP-Änderung hier (Typ Statisch oder DHCP-Statisch) wird ins Adressfeld der Maschine übernommen. Für Drucker, Handys usw. „– keine –“ lassen. Teilen sich mehrere Maschinen diese IP: Typ „virtuell“ wählen, dann lassen sich mehrere anhaken.</div></div>
<div id="vhw" style="display:none"><label>Maschinen, die sich diese IP teilen</label><div style="max-height:260px;overflow:auto;border:1px solid var(--line);border-radius:6px;padding:4px 8px;display:grid;grid-template-columns:repeat(auto-fill,minmax(330px,1fr));gap:0 16px">{% for h in hostlist %}<label class="plain" style="display:block;margin:2px 0;white-space:nowrap;overflow:hidden;text-overflow:ellipsis" title="{{ h.disp }} · {{ h.ip }} · {{ h.net }}"><input type="checkbox" name="vhosts" value="{{ h.name }}"> {{ h.disp }} <span class="mut small">{{ h.ip }} · {{ h.net }}</span></label>{% else %}<span class="mut small">keine Maschinen</span>{% endfor %}</div>
<div class="small mut" style="margin-top:4px">Virtuelle IP (z. B. Cluster-IP, Keepalived/VRRP, Load-Balancer), die zwischen den angehakten Maschinen wandert. Sie wird <b>nicht</b> in die Adressen der Maschinen eingetragen, erscheint aber auf deren Seiten.</div></div></div>
</div><label>Notiz</label><input name="note">
<div class="hint" id="edh">Mit verknüpfter Maschine und Typ „fest“ / „DHCP-Reservierung“ wird eine neue oder geänderte IP auch in die Adressen der Maschine eingetragen.</div>
<p><button class="acc">Speichern</button> <button type="button" onclick="ed.close()">Abbrechen</button>
<button name="delete" value="1" class="danger" id="eddel" formnovalidate onclick="return confirm('Eintrag löschen?')">Löschen</button></p></form></dialog>

{% if sc and (sc.added_list or sc.upd_list or sc.gone_list) %}<dialog id="scd" style="width:min(1000px,94vw)"><h2 style="margin-top:0;color:var(--text)">Letzter Scan {{ sc.time }}</h2>
<h3 id="sc-n">Neu eingetragen ({{ (sc.added_list or [])|length }})</h3>{% if sc.added_list %}<table><tr><th>IP</th><th>Hostname</th><th>MAC</th><th>DNS-Name</th><th>Typ</th></tr>{% for x in sc.added_list %}<tr><td class="mono"><a href="/netzplan?ip={{ x.ip }}">{{ x.ip }}</a></td><td>{{ x.name or '–' }}</td><td class="mono">{{ x.mac or '–' }}</td><td>{{ x.dns or '–' }}</td><td class="small">{{ kshort[x.kind] }}</td></tr>{% endfor %}</table>{% else %}<p class="mut">keine</p>{% endif %}
<h3 id="sc-u">Ergänzt ({{ (sc.upd_list or [])|length }})</h3>{% if sc.upd_list %}<table><tr><th>IP</th><th>Name</th><th>Feld</th><th>vorher</th><th>jetzt</th></tr>{% for x in sc.upd_list %}{% for c in x.ch %}<tr><td class="mono">{% if loop.first %}<a href="/netzplan?ip={{ x.ip }}">{{ x.ip }}</a>{% endif %}</td><td>{{ x.name if loop.first }}</td><td class="small">{{ c.f }}</td><td class="small mut">{{ (c.a|join(', ') if c.a is not string else c.a) or '–' }}</td><td class="small">{{ (c.b|join(', ') if c.b is not string else c.b) or '–' }}</td></tr>{% endfor %}{% endfor %}</table>{% else %}<p class="mut">keine</p>{% endif %}
{% if sc.gone_list %}<h3 id="sc-g">Dynamische entfernt ({{ sc.gone_list|length }})</h3><p class="small mut">DHCP-Adressen, die nicht mehr geantwortet haben – wieder frei.</p><table><tr><th>IP</th><th>Name</th></tr>{% for x in sc.gone_list %}<tr><td class="mono">{{ x.ip }}</td><td>{{ x.name or '–' }}</td></tr>{% endfor %}</table>{% endif %}
<p><button type="button" onclick="scd.close()">Schließen</button></p></dialog>{% endif %}
<dialog id="nd"><form method="post" action="/netzplan/netz"><input type="hidden" name="csrf" value="{{csrf}}"><input type="hidden" name="id">
<h2 style="margin-top:0;color:var(--text)" id="ndt">Netz</h2><div class="grid">
<div><label>Name</label><input name="name" placeholder="z. B. firma.local"></div>
<div><label>Netz (CIDR)</label><input name="cidr" required class="mono" placeholder="z. B. 192.168.0.0/24" oninput="calc(this.value)"></div>
<div><label>Domain</label><input name="domain" placeholder="z. B. firma.local"></div>
<div><label>Gateway <span class="mut">(leer = automatisch)</span></label><input name="gateway" class="mono"></div>
<div><label>DNS-Server <span class="mut">(leer = automatisch)</span></label><input name="dns" class="mono" placeholder="z. B. 192.168.0.1"></div>
<div class="pman"><label>DHCP-Pool von <span class="mut">(nur ohne DHCP-Quelle)</span></label><input name="dhcp_from" class="mono"></div>
<div class="pman"><label>DHCP-Pool bis</label><input name="dhcp_to" class="mono"></div>
<div class="pauto" style="grid-column:span 2"><label>DHCP-Pool <span class="mut">· kommt von der DHCP-Quelle</span></label><div id="ndpool" class="mono" style="padding:8px 0"></div></div>
<div><label>VLAN <span class="mut">(optional, nur zur Info)</span></label><input name="vlan" placeholder="z. B. 20"></div>
<div id="ndmain"><label>Haupt-DNS-Quelle <span class="mut">(ihr Name gilt bei Abweichungen)</span></label><select name="dns_main"></select></div>
<div><label>Standort</label><select name="location" onchange="var i=this.form.elements.location_new;i.style.display=this.value=='__neu'?'':'none';if(this.value=='__neu')i.focus()"><option value="">– kein Standort –</option>{% for l in lnames %}<option>{{ l }}</option>{% endfor %}<option value="__neu">+ neuer Standort …</option></select><input name="location_new" maxlength="40" placeholder="Name des neuen Standorts, z. B. Büro Wien" style="display:none;margin-top:6px" title="wird beim Speichern angelegt – Netz-Präfixe usw. kannst du später unter Standorte ergänzen"><div class="small mut" id="ndloc"></div></div></div>
<div id="ncalc" class="ni small" style="margin-top:10px"></div><label>Notiz</label><input name="note">
<label class="plain" style="display:block;margin-top:8px"><input type="checkbox" name="scan" value="1" id="ndscan"> nach dem Speichern das Netz scannen (Namen, MAC, dynamisch/statisch eintragen)</label>
<div class="hint">Dynamisch = Adresse im DHCP-Pool, statisch = außerhalb. Den Pool findest du im Router bzw. DHCP-Server.</div>
<p><button class="acc">Speichern</button> <button type="button" onclick="nd.close()">Abbrechen</button>
<button name="delete" value="1" class="danger" id="nddel" formnovalidate onclick="return confirm('Netz löschen? Die Einträge bleiben erhalten.')">Netz löschen</button></p></form></dialog>
<script>
var EF=document.querySelector('#ed form'),NF=document.querySelector('#nd form');
function entDlg(tr){var e=tr&&tr.dataset.e?JSON.parse(tr.dataset.e):{ip:tr?tr.dataset.ip:'',kind:'fest'};
 if(e.src=='ziel')e=Object.assign({},e,{ip:e.from_ip});
 ['id','ip','name','mac','dns','domain','func','new_ip','host','note'].forEach(function(k){EF.elements[k].value=e[k]||''});EF.elements.aliases.value=(e.aliases||[]).join(', ');EF.elements.fqdns.value=(e.fqdns||[]).join(String.fromCharCode(10));
 EF.elements.kind.value=(e.kind&&e.kind!=='unklar')?e.kind:'fest';EF.querySelectorAll('input[name=vhosts]').forEach(function(c){c.checked=(e.vhosts||[]).indexOf(c.value)>=0||(e.kind=='virtuell'&&c.value==e.host&&!(e.vhosts||[]).length)});EF.elements.orig_ip.value=e.ip||'';EF.elements.mac_fake.checked=!!e.mac_fake;
 document.getElementById('eddel').style.display=e.id?'':'none';
 document.getElementById('edt').textContent=e.id?'Eintrag bearbeiten':(e.host?'Adresse von '+(e.hdisp||e.host)+' (aus der Maschine)':'Neuer Eintrag');
 kindChg();ed.showModal()}
function kindChg(){var k=EF.elements.kind.value;document.getElementById('nipw').style.display=k=='geplant'?'':'none';
 document.getElementById('hsw').style.display=k=='virtuell'?'none':'';document.getElementById('vhw').style.display=k=='virtuell'?'':'none'}
function rndMac(){var b=crypto.getRandomValues(new Uint8Array(6));b[0]=(b[0]&0xfc)|2;
 EF.elements.mac.value=Array.from(b).map(function(x){return x.toString(16).padStart(2,'0')}).join(':').toUpperCase();EF.elements.mac_fake.checked=true}
function calc(v){var el=document.getElementById('ncalc');if(!/^\\d+\\.\\d+\\.\\d+\\.\\d+\\/\\d+$/.test(v.trim())){el.innerHTML='';return}
 fetch('/netzplan/rechner?cidr='+encodeURIComponent(v.trim())).then(function(r){return r.json()}).then(function(x){if(!x.ok){el.innerHTML='<span class="st-err">kein gültiges Netz</span>';return}
  var f=[['Netzwerkadressblock',x.cidr],['Host-/Subnetzanzahl',x.total+' ('+x.count+' nutzbar)'],['Subnetzmaske',x.mask],['Subnetzanzahl','1'],['Host-Adressbereich',x.range],['Broadcast-Adresse',x.broadcast],['Platzhaltermaske',x.wildcard],['CIDR-Notation',x.cidr]];
  el.replaceChildren.apply(el,f.map(function(p){var s=document.createElement('span'),l=document.createElement('label'),d=document.createElement('div');l.textContent=p[0];d.textContent=p[1];s.append(l,d);return s}));
  if(x.big){var w=document.createElement('div');w.className='st-warn';w.textContent='Größer als 4096 Adressen – wird nicht gescannt.';el.append(w)}})}
function netDlg(n){var sm=NF.elements.dns_main,dv=n.dnsv||{},ks=Object.keys(dv);sm.innerHTML='<option value="">– automatisch (Active Directory vor Firewall) –</option>';
 ks.forEach(function(k){var o=document.createElement('option');o.value=k;o.textContent=dv[k].name+(dv[k].type=='ad'?' (Active Directory)':' (Firewall / Router)');sm.appendChild(o)});
 document.getElementById('ndmain').style.display=ks.length>1?'':'none';['id','name','cidr','domain','gateway','dns','dhcp_from','dhcp_to','vlan','note','location','dns_main'].forEach(function(k){NF.elements[k].value=n[k]||''});calc(n.cidr||'');
 if(!n.id&&NPLOC&&NPLOC!='-')NF.elements.location.value=NPLOC;
 if(!n.id&&!NPLOC)NF.elements.location.value='';NF.elements.location_new.value='';NF.elements.location_new.style.display='none';document.getElementById('ndloc').textContent='';
 var auto=(n.pools||[]).length>0&&!n.dhcp_from;NF.querySelectorAll('.pman').forEach(function(x){x.style.display=auto?'none':''});NF.querySelectorAll('.pauto').forEach(function(x){x.style.display=auto?'':'none'});
 document.getElementById('ndpool').textContent=(n.pools||[]).map(function(p){return p[0]+' – '+p[1]}).join(', ');
 document.getElementById('nddel').style.display=n.id?'':'none';document.getElementById('ndscan').checked=!n.id;document.getElementById('ndt').textContent=n.id?'Netz bearbeiten':'Neues Netz';nd.showModal()}
document.querySelectorAll('.lg span[data-k]').forEach(function(x){x.onclick=function(){x.classList.toggle('act');
 x.parentNode.classList.toggle('on',!!x.parentNode.querySelector('.act'));flt()}});
var NPLOC={{ loc|tojson }};
function pfold(c){var t=[].slice.call(c.querySelectorAll('.tag.pt')),m=c.querySelector('.pmore');if(m)m.remove();c.classList.remove('popen');
 // eingeklappt: nur so viele, wie mit „+n“ in eine Zeile passen (geschaetzte Breite, auch fuer ausgeblendete Zeilen), hoechstens 5
 var w=t.map(function(x){return x.textContent.replace(/\\s+/g,' ').trim().length*6.3+17}),W=362,n=Math.min(5,t.length),fit=function(){var s=0;for(var i=0;i<n;i++)s+=w[i];return s+(n<t.length?34:0)<=W};
 var th=document.querySelector('table.ipt tr:first-child th:nth-child(11)');if(th&&th.clientWidth)W=th.clientWidth-20;
 while(n>1&&!fit())n--;t.forEach(function(x,i){x.classList.toggle('px',i>=n)});c.classList.add('pfold');if(n>=t.length)return;
 var r=t.length-n,b=document.createElement('span');b.className='tag pmore';b.textContent='+'+r;b.title='weitere '+r+' Ports anzeigen';
 b.onclick=function(ev){ev.stopPropagation();var o=c.classList.toggle('popen');b.textContent=o?'weniger':'+'+r;b.title=o?'wieder einklappen':'weitere '+r+' Ports anzeigen'};c.appendChild(b)}
document.addEventListener('DOMContentLoaded',function(){document.querySelectorAll('table.ipt td.pcell').forEach(pfold)});
function unsel(){document.querySelectorAll('table.ipt tr.sel').forEach(function(x){x.classList.remove('sel')});
 if(location.search.indexOf('ip=')>=0){var u=new URL(location.href);u.searchParams.delete('ip');history.replaceState(null,'',u)}}
document.addEventListener('click',function(ev){if(!ev.target.closest('a.tag.sec'))unsel()},true);
['q','fm'].forEach(function(i){var x=document.getElementById(i);if(x)x.addEventListener('input',unsel)});
document.querySelectorAll('.lg span[data-k]').forEach(function(x){x.addEventListener('click',unsel,true)});
function wm(p,ts){p=(p||'').toLowerCase().trim();if(!p)return true;ts=ts.map(function(t){return (t||'').toLowerCase().replace(/\\s+/g,' ').trim()});
 if(!/[*?]/.test(p))return ts.join(' ').indexOf(p)>=0;
 var r=new RegExp('^'+p.replace(/[.+^${}()|[\\]\\\\]/g,'\\\\$&').replace(/\\*/g,'.*').replace(/\\?/g,'.')+'$');
 return ts.some(function(t){return r.test(t)||t.split(/[\\s(),;\\[\\]]+/).some(function(w){return w&&r.test(w)})})}
function tx(el){var a=[];(function w(n){n.childNodes.forEach(function(c){if(c.nodeType===3)a.push(c.nodeValue);else if(c.nodeType===1)w(c)})})(el);return a.join(' ')}
function flt(){var q=document.getElementById('q').value,m=document.getElementById('fm').value,lgs=[].slice.call(document.querySelectorAll('.lg span.act'));
 document.querySelectorAll('table.ipt tr[onclick]').forEach(function(tr){var free=tr.classList.contains('free'),
  warn=tr.classList.contains('conf')||tr.classList.contains('mdup')||tr.classList.contains('k-reserviert')||tr.classList.contains('k-geplant')||tr.classList.contains('tgt')||tr.classList.contains('k-unklar');
  var ok=wm(q,[].map.call(tr.cells,tx))&&(m=='alle'||(m=='frei'&&free)||(m=='belegt'&&!free)||(m=='warn'&&warn))&&
   (!lgs.length||lgs.some(function(x){return (x.dataset.free?free:!free)&&x.dataset.k.split(' ').some(function(c){return tr.classList.contains(c)})}));
  tr.style.display=ok?'':'none'});
 var sel=document.querySelector('table.ipt tr.sel');if(sel)sel.style.display='';
 try{sessionStorage.setItem('npflt',JSON.stringify({q:document.getElementById('q').value,m:m,k:lgs.map(function(x){return x.dataset.k})}))}catch(e){}}
function dupGo(ip){var r=document.getElementById('ip-'+ip);if(!r)return true;
 document.querySelectorAll('table.ipt tr.sel').forEach(function(x){x.classList.remove('sel')});r.classList.add('sel');r.style.display='';
 r.classList.remove('flash');void r.offsetWidth;r.classList.add('flash');r.scrollIntoView({block:'center',behavior:'smooth'});return false}
(function(){try{var f=JSON.parse(sessionStorage.getItem('npflt')||'null');if(!f)return;
 document.getElementById('q').value=f.q||'';if(f.m)document.getElementById('fm').value=f.m;
 document.querySelectorAll('.lg span[data-k]').forEach(function(x){if((f.k||[]).indexOf(x.dataset.k)>=0){x.classList.add('act');x.parentNode.classList.add('on')}});flt()}catch(e){}})();
var s=document.querySelector('tr.sel');if(s)s.scrollIntoView({block:'center'});
(function(){var t=document.querySelector('table.ipt');if(!t)return;
 var head=t.rows[0],body=head.parentNode,orig=[].slice.call(t.rows,1),cur=-1,dir=1;
 function ipn(x){var p=(x||'').trim().split(' ').pop().split('.');if(p.length!=4)return null;return ((+p[0]*256+ +p[1])*256+ +p[2])*256+ +p[3]}
 function cell(tr,col){var c=0;for(var i=0;i<tr.cells.length;i++){var td=tr.cells[i];if(c==col)return td;c+=td.colSpan;if(c>col)return null}return null}
 function key(tr,col){var td=cell(tr,col);if(!td)return '';
  if(col==2){var ip=tr.dataset.ip;if(!ip&&tr.dataset.e)try{ip=JSON.parse(tr.dataset.e).ip}catch(e){};return ipn(ip)}
  if(col==0)return td.textContent.trim()===''?'':+td.textContent;
  return td.textContent.replace(/\\s+/g,' ').trim().toLowerCase()}
 function sortBy(col,d){cur=col;dir=d;
  [].forEach.call(head.cells,function(th,i){th.dataset.arr=i==col?(d>0?' \u25B2':' \u25BC'):''});
  var rows=orig.slice();
  if(col>=0){var ks=new Map(rows.map(function(r){return [r,key(r,col)]}));
   rows.sort(function(a,b){var x=ks.get(a),y=ks.get(b),ex=x===''||x===null,ey=y===''||y===null;
    if(ex||ey)return ex&&ey?orig.indexOf(a)-orig.indexOf(b):(ex?1:-1);
    var r=typeof x=='number'&&typeof y=='number'?x-y:String(x).localeCompare(String(y),'de',{numeric:true});
    return r?r*d:orig.indexOf(a)-orig.indexOf(b)})}
  rows.forEach(function(r){body.appendChild(r)});
  try{localStorage.setItem('ipsort2',JSON.stringify([col,d]))}catch(e){}}
 [].forEach.call(head.cells,function(th,i){if(!th.textContent.trim())return;th.style.cursor='pointer';th.title='Klicken zum Sortieren (nochmal: umgekehrt, dritter Klick: Ausgangsreihenfolge)';
  th.onclick=function(){if(cur!=i)sortBy(i,1);else if(dir>0)sortBy(i,-1);else sortBy(-1,1)}});
 try{var sv=JSON.parse(localStorage.getItem('ipsort2')||'null');if(sv&&sv[0]>=0&&head.cells[sv[0]])sortBy(sv[0],sv[1])}catch(e){}})();
(function(){var cur=null,ph=null,sx=0,sy=0,ox=0,oy=0,moved=false,justDragged=false;
 function btns(){return [].slice.call(document.querySelectorAll('a.netbtn[data-id]:not(.lift)'))}
 function toast(t,ok){var m=document.createElement('div');m.className='netmsg';m.textContent=t;m.style.background=ok?'var(--ok)':'var(--err)';m.style.color='#000';
  var r=cur?null:document.querySelector('a.netbtn[data-id]').getBoundingClientRect();m.style.left=(r?r.left:20)+'px';m.style.top=(r?r.top-34:20)+'px';document.body.appendChild(m);setTimeout(function(){m.remove()},1600)}
 function save(){var f=new FormData();f.append('csrf',{{ csrf|tojson }});btns().forEach(function(x){f.append('id',x.dataset.id)});
  fetch('/netzplan/reihenfolge',{method:'POST',body:f}).then(function(r){toast(r.ok?'\u2714 Reihenfolge gespeichert':'Reihenfolge konnte nicht gespeichert werden',r.ok)}).catch(function(){toast('Reihenfolge konnte nicht gespeichert werden',false)})}
 document.addEventListener('pointerdown',function(e){var b=e.target.closest&&e.target.closest('a.netbtn[data-id]');if(!b||e.button!==0)return;
  cur=b;moved=false;sx=e.clientX;sy=e.clientY;var r=b.getBoundingClientRect();ox=sx-r.left;oy=sy-r.top});
 document.addEventListener('pointermove',function(e){if(!cur)return;
  if(!moved){if(Math.abs(e.clientX-sx)+Math.abs(e.clientY-sy)<6)return;moved=true;var r=cur.getBoundingClientRect();
   ph=document.createElement('span');ph.className='netph';ph.style.width=r.width+'px';ph.style.height=r.height+'px';cur.parentNode.insertBefore(ph,cur);
   cur.style.width=r.width+'px';cur.classList.add('lift');document.body.classList.add('netdrag')}
  e.preventDefault();cur.style.left=(e.clientX-ox)+'px';cur.style.top=(e.clientY-oy)+'px';
  var best=null,bd=1e9;btns().forEach(function(x){var r=x.getBoundingClientRect(),cx=r.left+r.width/2,cy=r.top+r.height/2,d=Math.abs(e.clientX-cx)+3*Math.abs(e.clientY-cy);if(d<bd){bd=d;best=x}});
  if(best){var r=best.getBoundingClientRect(),after=e.clientX>r.left+r.width/2;if(after){if(best.nextSibling!==ph)best.parentNode.insertBefore(ph,best.nextSibling)}else if(best.previousSibling!==ph)best.parentNode.insertBefore(ph,best)}});
 function end(){if(!cur)return;var b=cur;cur=null;document.body.classList.remove('netdrag');if(!moved)return;
  b.classList.remove('lift');b.style.left=b.style.top=b.style.width='';ph.parentNode.insertBefore(b,ph);ph.remove();ph=null;justDragged=true;setTimeout(function(){justDragged=false},50);
  b.style.transition='box-shadow .5s';b.style.boxShadow='0 0 0 2px var(--ok)';setTimeout(function(){b.style.boxShadow=''},1200);save()}
 document.addEventListener('pointerup',end);document.addEventListener('pointercancel',end);
 document.addEventListener('click',function(e){if(justDragged&&e.target.closest&&e.target.closest('a.netbtn')){e.preventDefault();e.stopPropagation()}},true);
 document.addEventListener('dragstart',function(e){if(e.target.closest&&e.target.closest('a.netbtn'))e.preventDefault()})})();
var POLL_ON=false;function portScan(ip,b){var f=new FormData();f.append('csrf',{{ csrf|tojson }});f.append('ip',ip);b.disabled=true;
 fetch('/netzplan/portscan',{method:'POST',body:f}).then(function(r){return r.json()}).then(function(j){if(j.error){alert(j.error);b.disabled=false;return}
  var r=document.getElementById('ip-'+ip),c=r&&r.querySelector('.hg');if(c){c.textContent='\\u231B';c.classList.add('on')}if(!POLL_ON)startPoll()})}
function startPoll(){POLL_ON=true;var seen=0,mine={{ ((sc or {}).get("time") or "")|tojson }};
 function esc(t){var d=document.createElement('div');d.textContent=t;return d.innerHTML}
 (function poll(){fetch('/netzplan/scan/status?seit='+seen).then(function(r){return r.json()}).then(function(x){
 if(!x.running){if(!document.querySelector('dialog[open]'))location.reload();else setTimeout(poll,3000);return}
 if(x.stamp&&x.stamp!==mine&&x.n!==undefined){if(!document.querySelector('dialog[open]')){location.reload();return}}
 else if(x.devs){Object.keys(x.devs).forEach(function(ip){var v=x.devs[ip],c=document.querySelector('td.pcell[data-ip="'+ip+'"]');
  if(c){var ic=c.querySelector('.tag.pt');ic=ic&&ic.textContent==='ICMP'?ic.outerHTML:'';
   c.innerHTML=ic+v.ports.map(function(p){return '<span class="tag pt" title="Port '+p[0]+' offen">'+esc(p[1])+' <span class="mut">'+p[0]+'</span></span>'}).join('');
   pfold(c);c.style.transition='background .6s';c.style.background='#2d4a2d';setTimeout(function(){c.style.background=''},1200)}
  var o=document.querySelector('.osg[data-ip="'+ip+'"]');if(o&&v.os)o.textContent=v.os});seen=x.n}
 document.querySelectorAll('.hg.on').forEach(function(h){h.classList.remove('on');h.textContent=''});
 (x.active||[]).forEach(function(ip){var r=document.getElementById('ip-'+ip);var h=r&&r.querySelector('.hg');if(h){h.textContent='\\u231B';h.classList.add('on')}});
 var sp=document.getElementById('nsp');if(sp)sp.textContent='Scan läuft: '+x.phase+' '+x.done+' / '+x.total;setTimeout(poll,1500)}).catch(function(){setTimeout(poll,3000)})})()}
{% if scanning %}startPoll();{% endif %}
</script>{% endblock %}"""


def de_date(v):
    """ISO-Datum/Zeitstempel ("2026-11-18" / "2026-11-18 04:00:12") -> deutsch "18.11.2026" / "18.11.2026 04:00"."""
    m = re.match(r"^(\d{4})-(\d{2})-(\d{2})(?:[ T](\d{2}:\d{2}))?", str(v or ""))
    return f"{m[3]}.{m[2]}.{m[1]}" + (f" {m[4]}" if m[4] else "") if m else (v or "")


app.jinja_env.filters["de_date"] = de_date
app.jinja_env.filters["extract"] = lambda key, container: container.get(key, key) if hasattr(container, "get") else key
app.jinja_loader = DictLoader({"perms.html": PERMS, "acts.html": ACTS, "groups.html": GROUPS_T, "group.html": GROUP_T, "directory.html": DIRECTORY, "ad_add.html": AD_ADD, "invite.html": INVITE, "users.html": USERS, "user.html": USER, "password.html": PASSWORD, "forbidden.html": FORBIDDEN, "base.html": BASE, "login.html": LOGIN, "index.html": INDEX, "machine.html": MACHINE,
                               "playbooks.html": PLAYBOOKS, "runs.html": RUNS, "run.html": RUN, "settings.html": SETTINGS,
                               "profile.html": PROFILE, "netplan.html": NETPLAN, "setup.html": SETUP, "login_code.html": LOGIN_CODE,
                               "two_factor.html": TWO_FACTOR, "scan.html": SCAN_T, "dhcp.html": DHCP_T, "dnssrc.html": DNSSRC_T, "netloc.html": NETLOC_T, "dnswrite.html": DNSWRITE_T})

os.makedirs(p("runs"), exist_ok=True)
os.makedirs(p("facts"), exist_ok=True)
SERVER = "gunicorn" in os.path.basename(sys.argv[0] if sys.argv else "")
if SERVER:
    # Beim Start des Webservers: Laeufe, die beim letzten Beenden noch liefen, als abgebrochen markieren
    # (nicht bei "import app" aus Hilfsskripten - das hat laufende Laeufe faelschlich abgebrochen gemeldet)
    with LOCK:
        _r = load("runs/index.json", [])
        for _x in _r:
            if _x["status"] == "laeuft":
                _x["status"], _x["end"] = "abgebrochen", now()
                try:
                    _lp = p("runs", _x["id"] + ".log")
                    _last = datetime.datetime.fromtimestamp(os.path.getmtime(_lp)).strftime("%H:%M:%S") \
                        if os.path.exists(_lp) else "?"
                    with open(_lp, "a") as _log:
                        _log.write(f"\n✗ ABGEBROCHEN: ansible-ui wurde neu gestartet ({_x['end']}), während dieser Lauf noch lief."
                                   f"\n  Letzte Ausgabe im Protokoll um {_last}. Alles danach ist nicht bekannt."
                                   "\n  Mögliche Ursachen: Container/Docker-Host neu gestartet, ansible-ui aktualisiert oder abgestürzt."
                                   + ("\n  Bei einem Neustart-Lauf: Ist eine der neu gestarteten Maschinen der Docker-Host von ansible-ui?"
                                      "\n  Dann beendet der Neustart ansible-ui selbst. Diese Maschine besser einzeln/manuell neu starten."
                                      "\n  Ob der Neustart ausgeführt wurde, ist nicht sicher – Status der Maschine prüfen."
                                      if _x.get("kind") == "reboot" else "") + "\n")
                except OSError:
                    pass
        save("runs/index.json", _r)

# naechtliche Update-Pruefung nur im Webserver-Prozess starten (nicht bei "import app" in Hilfsskripten)
def migrate_unklar():
    """Alte Eintraege „gefunden (statisch/dynamisch?)“ einstufen: im DHCP-Pool = dynamisch, sonst statisch."""
    with LOCK:
        d = load("ipplan.json", {})
        nets, ch = d.get("nets", []), False
        for e in d.get("entries", []):
            if e.get("kind") == "unklar":
                n = entry_net(e, nets)
                e["kind"] = scan_kind(n, e["ip"]) if n else "fest"
                ch = True
        if ch:
            save("ipplan.json", d)


if SERVER:
    try:
        migrate_unklar()
    except Exception as _ex:  # noqa: BLE001
        print("migrate_unklar:", _ex, file=sys.stderr)
    threading.Thread(target=nightly_loop, daemon=True).start()
    threading.Thread(target=schedule_loop, daemon=True).start()
    threading.Thread(target=dhcp_sniff_loop, daemon=True).start()


if __name__ == "__main__":
    # Zugang wiederherstellen (im Container): docker exec ansible-ui python /app/app.py reset-2fa | reset-admin
    cmd = sys.argv[1] if len(sys.argv) > 1 else ""
    if cmd == "reset-2fa":
        acct_set("", "admin", totp=None, totp_last=None)
        print("Zwei-Faktor-Anmeldung des Admins ausgeschaltet. Anmeldung jetzt nur mit Passwort.")
    elif cmd == "reset-admin":
        try:
            os.unlink(p("auth.json"))
        except FileNotFoundError:
            pass
        print("Admin-Zugang gelöscht." + (" Es gilt wieder ADMIN_PASSWORD." if ADMIN_PASSWORD else
                                          " Beim nächsten Aufruf startet die Ersteinrichtung."))
    else:
        print("Verwendung: python app.py reset-2fa | reset-admin")
