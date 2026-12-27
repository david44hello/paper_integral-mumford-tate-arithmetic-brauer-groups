# Cryptographic Timestamp Proof — paper_integral-mumford-tate-arithmetic-brauer-groups (v3)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_integral-mumford-tate-arithmetic-brauer-groups (v3)`
- **Proof Package Generated:** `2026-12-27 09:25:29 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `82e499762a0376c2199495d1a8ac113024f82575532f3e8c35ef62a668ab36bb`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-27 09:25:23 UTC** (signed by DigiCert, serial `0x4B48801F669ACC6A000852812269C8D9`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-27 09:25 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `integral_mumford_tate_arithmetic_brauer_groups_v3.pdf` | 750,539 | `1101915962de013615ec14514780b7b73c4a376b1cf8555f85fbae8eb05427d4` |
| `integral_mumford_tate_arithmetic_brauer_groups_v3.tex` | 170,792 | `fa17d0a0b7de275cb2e580e3324e513d1a004cd13970dbe891be6ed242276642` |
| `integral_mumford_tate_arithmetic_brauer_groups_v3_source.zip` | 131,489 | `1325484038f65aeb7887657684252a6f7eb174fc7df9e0775d5ff53af601ac77` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `82e499762a0376c2199495d1a8ac113024f82575532f3e8c35ef62a668ab36bb`) at **`2026-12-27 09:25:23 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `integral_mumford_tate_arithmetic_brauer_groups_v3.pdf.tsr` certifies `integral_mumford_tate_arithmetic_brauer_groups_v3.pdf` (SHA-256 `1101915962de013615ec14514780b7b73c4a376b1cf8555f85fbae8eb05427d4`) at **`2026-12-27 09:25:23 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `82e499762a0376c2199495d1a8ac113024f82575532f3e8c35ef62a668ab36bb`) — **Pending Bitcoin confirmation — submitted 2026-12-27 09:25 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `integral_mumford_tate_arithmetic_brauer_groups_v3.pdf.ots` certifies `integral_mumford_tate_arithmetic_brauer_groups_v3.pdf` (SHA-256 `1101915962de013615ec14514780b7b73c4a376b1cf8555f85fbae8eb05427d4`) — **Pending Bitcoin confirmation — submitted 2026-12-27 09:25 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25680277
- **GitHub:** https://github.com/david44hello/paper_integral-mumford-tate-arithmetic-brauer-groups/tree/v3
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25680277`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_integral-mumford-tate-arithmetic-brauer-groups/tree/v3`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_integral-mumford-tate-arithmetic-brauer-groups`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `integral_mumford_tate_arithmetic_brauer_groups_v3.pdf` and `integral_mumford_tate_arithmetic_brauer_groups_v3.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
