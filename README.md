# Ansible-UI

Kleine deutschsprachige Weboberfläche für [Ansible](https://www.ansible.com/) mit Maschinenliste –
gedacht für Heimnetz und kleine Umgebungen mit Linux- und Windows-Rechnern.

## Funktionen

- Maschinenliste mit Standorten, Gruppen (Linux/Windows), Status-, Update- und Standortfiltern
- Mehrere Adressen pro Maschine (z. B. LAN und WLAN) – die erste erreichbare wird verwendet
- Zugangsprofile (SSH-Schlüssel oder Passwort, `sudo`/`su`, WinRM für Windows)
- **Ping** und **Info Device** (Ansible-Fakten: Betriebssystem, CPU, RAM, Laufzeit, IPs)
- Update-Prüfung (apt, dnf/yum, zypper, Windows Update), optional jede Nacht automatisch
- Updates installieren: einzeln, für alle bzw. eine Auswahl – im Dialog abwählbar, sofort oder **geplant**
  (Datum/Uhrzeit)
- Neustart: einzeln oder im Dialog in Stufen – gleiche Nummer = gleichzeitig, die nächste Stufe erst, wenn alle der
  vorigen vollständig laufen (sonst Abbruch); optional Pause zwischen den Stufen, sofort oder geplant
- Distributions-Upgrade (Debian/Ubuntu)
- Playbook-Editor und Läufe mit vollständigem Log
- Benutzer und Benutzergruppen: der Admin gibt Standorte frei – ganz oder nur ausgewählte Maschinen – und legt die
  Rechte einzeln fest (Ping, Info Device, Updates prüfen und Update Check, Updates installieren, Planen, Neustart); ein Benutzer darf
  alles, was die eigenen Gruppen und Einstellungen zusammen erlauben. Maschinen, Playbooks, Einstellungen und
  Upgrades bleiben beim Admin. Rechte pro Standort auch als „alle Linux“ / „alle Windows“
- Benutzer per E-Mail einladen (Link zum Passwort-Festlegen, 72 h), Passwort erzeugen oder zurücksetzen
  (Benutzer muss es beim nächsten Login ändern)
- Active Directory: AD-Benutzer suchen und übernehmen, Anmeldung mit dem Domänen-Passwort (LDAPS oder StartTLS,
  mehrere DCs, optionaler Gruppenfilter)
- **Ersteinrichtung** beim ersten Start: Admin-Benutzer und -Passwort festlegen, optional gleich mit 2FA
- **Zwei-Faktor-Anmeldung (2FA)** per Authenticator-App (TOTP) für Admin und Benutzer; der Admin kann sie für
  Benutzer zurücksetzen; Sperre nach wiederholten Fehlversuchen
- **Netzwerkscan**: Netz durchsuchen (SSH, WinRM, RDP, SMB, Web, Ping), gefundene Geräte auswählen, Gruppe,
  Zugangsprofil und Standort einstellen, die **Verbindung testen** und als Maschinen übernehmen – auf Wunsch gleich
  mit Info Device und Update-Prüfung
- **IP-Netzplan**: alle Adressen eines Netzes mit Hostname, MAC, DNS-Name, Funktion; Maschinen erscheinen
  automatisch (MAC aus Info Device), IP-Änderungen werden mit den Maschinen abgeglichen; virtuelle IPs, fiktive MACs,
  Platzhalter und geplante Änderungen (mit „Übernehmen“); Konflikte werden markiert; Excel-Import und -Export
- **DHCP-Quellen** für den Netzplan: DHCP-Pools, Reservierungen (statisch) und vergebene Adressen (dynamisch) direkt
  vom DHCP-Server – Sophos Firewall (XML-API), OPNsense (API), MikroTik (REST), FRITZ!Box (TR-064) sowie per SSH/WinRM
  jeder Linux-/BSD-Server bzw. jede Firewall mit ISC dhcpd, dnsmasq oder Kea (z. B. Sophos UTM, pfSense, OpenWrt,
  Pi-hole) und Windows-DHCP-Server. Die Sophos-Firewall-API liefert keine aktuell vergebenen dynamischen Leases –
  die findet der Netzscan, eingestuft über den Pool.
- Läufe mit Fehlerübersicht („Was ist schiefgelaufen?“) und farbigem Protokoll

## Screenshots

*Alle Bilder mit erfundenen Demo-Daten.*

**Maschinenliste** – Standorte, Filter, Update-Status, Update-Aktionen und geplante Läufe

![Maschinenliste](docs/screenshots/startseite.png)

<table><tr>
<td width="50%"><b>Updates installieren</b> – Maschinen abwählen, sofort oder geplant<br><img src="docs/screenshots/update-dialog.png" alt="Update-Dialog"></td>
<td width="50%"><b>Neustart in Stufen</b> – gleiche Nummer = gleichzeitig, die nächste Stufe erst, wenn alle vorigen wieder laufen<br><img src="docs/screenshots/neustart-dialog.png" alt="Neustart-Dialog"></td>
</tr></table>

**Detailseite einer Maschine** – System, Updates mit Paketliste, Playbook ausführen

![Detailseite](docs/screenshots/maschine.png)

**Benutzer** – lokal oder aus dem Active Directory, Rechte einzeln oder über Gruppen

![Benutzer](docs/screenshots/benutzer.png)

![Benutzer bearbeiten](docs/screenshots/benutzer-bearbeiten.png)

**Benutzergruppen**

![Benutzergruppen](docs/screenshots/gruppen.png)

## Starten

Fertiges Image (amd64 und arm64) aus den GitHub-Releases:

```sh
docker run -d --name ansible-ui -p 3000:3000 \
  -e SECRET_KEY="$(openssl rand -hex 32)" \
  -e ANSIBLE_UI_UPDATE_REPO=Snaker-L/ansible-ui \
  -v ansible_ui_data:/data \
  ghcr.io/snaker-l/ansible-ui:latest
```

Update: `docker pull ghcr.io/snaker-l/ansible-ui:latest` und den Container neu erstellen (in Portainer:
Container › *Recreate* mit *Re-pull image*). Die Daten bleiben im Volume `/data`.
Selbst bauen geht weiterhin mit `docker build -t ansible-ui:local .`.

Neue Version veröffentlichen: `__version__` in `app.py` erhöhen, committen und den Tag `v<version>` pushen.
GitHub Actions baut dann das Image und legt das Release an.

Danach `http://<host>:3000` öffnen. Beim ersten Aufruf startet die **Ersteinrichtung**: Admin-Benutzername und
Passwort festlegen und – empfohlen – die Zwei-Faktor-Anmeldung einrichten (QR-Code mit einer Authenticator-App wie
Microsoft/Google Authenticator, Aegis, 2FAS oder Bitwarden scannen). Passwort und 2FA lassen sich später unter
*Einstellungen* ändern; das Passwort wird nur als Hash gespeichert.

> Bis die Einrichtung abgeschlossen ist, kann jeder, der die Seite erreicht, den Admin anlegen – die Einrichtung also
> gleich nach dem Start erledigen.

Ohne Ersteinrichtung (z. B. automatisiert) geht es weiterhin mit `-e ADMIN_PASSWORD='…'`; dann gilt dieses
Start-Passwort, bis es in der Oberfläche geändert wird.

### Zugang wiederherstellen

Handy mit der Authenticator-App verloren oder Admin-Passwort vergessen – im Container ausführen:

```sh
docker exec ansible-ui python /app/app.py reset-2fa     # 2FA des Admins ausschalten (Passwort bleibt)
docker exec ansible-ui python /app/app.py reset-admin   # Admin-Zugang löschen -> Ersteinrichtung startet erneut
```

Für Benutzer setzt der Admin die 2FA unter *Benutzer → Bearbeiten* zurück.

### Netzwerkscan

*Maschinen → Netzwerk scannen*. Der Scan läuft aus dem Container heraus. Im normalen Docker-Netz (Bridge) werden

**DHCP mithören:** Geräte senden bei der Adress-Anfrage ihren Namen (DHCP-Option 12) als Rundruf ins Netz.
Ansible-UI hört auf UDP-Port 67 nur zu (sendet nichts) und trägt die Namen bei Geräten ohne Namen im Netzplan ein
(Kennzeichen 👂), Android/Windows auch als Betriebssystem. Das klappt nur mit `--network host` (oder macvlan) und nur
für das Netz, in dem der Container steckt. Status unter *Netzplan → DHCP-Quellen*. Verbindet sich ein Gerät neu, trägt
Ansible-UI es sofort in den Netzplan ein und prüft seine Ports und das Betriebssystem (je Gerät höchstens alle 6 Stunden).

**Sophos: dynamische Leases per SSH** (optional, in der DHCP-Quelle): Ansible-UI erzeugt dafür einen eigenen Schlüssel
(nur für die Sophos). SSH geht dort nur mit dem Konto admin – darum den Schlüssel unter *Verwaltung → Gerätezugriff*
eintragen und SSH nur per Ausnahmeliste für die IP von Ansible-UI erlauben. Gelesen wird nur die Lease-Datei.

**Betriebssystem-Erkennung** ohne Anmeldung: Windows-Version über die NTLM-Antwort (SMB/WinRM), Linux-Distribution über
das SSH-Banner, VMware ESXi/vCenter über die Web-Service-Schnittstelle.
Geräte über offene Ports und Ping gefunden; MAC-Adressen sieht der Container nur mit `--network host`.

Im Netzplan (*Netz / Port scannen*) werden zuerst die erreichbaren Geräte gesucht (Ping, typische Ports), danach
prüft nmap je Gerät die 1000 häufigsten TCP-Ports. Jedes fertige Gerät erscheint sofort in der Liste (⌛ = wird
gerade geprüft); einzelne Geräte lassen sich mit *Ports scannen* in ihrer Zeile neu prüfen.

### Umgebungsvariablen

| Variable         | Bedeutung                                          | Standard |
|------------------|----------------------------------------------------|----------|
| `ADMIN_USER`     | Admin-Benutzername, nur zusammen mit `ADMIN_PASSWORD` (sonst in der Ersteinrichtung festgelegt) | `admin`  |
| `ADMIN_PASSWORD` | Start-Passwort statt Ersteinrichtung (gilt, bis es in der UI geändert wird) | –     |
| `SECRET_KEY`     | Schlüssel für Sitzungs-Cookies                      | zufällig bei jedem Start |
| `ANSIBLE_UI_UPDATE_REPO` | GitHub-Repo für den Update-Hinweis oben rechts (z. B. `Snaker-L/ansible-ui`) | – (keine Prüfung) |
| `ANSIBLE_UI_UPDATE_TOKEN` | nur bei privatem Repo: Token mit Leserecht | – |
| `DATA_DIR`       | Datenverzeichnis                                   | `/data`  |

### Daten (`/data`)

`hosts.json` (Maschinen), `status.json`, `facts/`, `secrets.json` (Zugangsprofile, 0600),
`ssh/id_ed25519` (wird beim ersten Start erzeugt – öffentlicher Schlüssel unter *Einstellungen*),
`auth.json` (Admin-Zugang: Name, Passwort-Hash, 2FA-Geheimnis, 0600), `ipplan.json` (Netzplan), `dhcp.json` (DHCP-Quellen mit Zugangsdaten, 0600), `scan.json` (letzter Netzwerkscan),
`playbooks/`, `runs/`, `schedule.json` (geplante Update-Läufe), `users.json` (Benutzer, Passwörter nur als Hash, 0600), `groups.json` (Benutzergruppen), `directory.json` (SMTP und AD, 0600), `locations.json`, `settings.json`.

Den öffentlichen SSH-Schlüssel musst du selbst auf den Zielmaschinen hinterlegen.

## Hinweise

- Die Oberfläche ist für das interne Netz gedacht – nicht ungeschützt ins Internet stellen.
- Läuft die Ansible-UI selbst auf einem der verwalteten Docker-Hosts, diesen mit „Nicht bei Update alle“
  markieren: ein Docker-Update startet sonst den Container neu und bricht laufende Läufe ab.
