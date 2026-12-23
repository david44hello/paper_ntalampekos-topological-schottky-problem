# Cryptographic Timestamp Proof — paper_ntalampekos-topological-schottky-problem (v3)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_ntalampekos-topological-schottky-problem (v3)`
- **Proof Package Generated:** `2026-12-23 04:13:44 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `67782a71d81f5f7721f114c370ba207d61a1f4bb4b473ff73f4d7cd2e5ead2ff`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 04:13:38 UTC** (signed by DigiCert, serial `0x6B453B90D63EF03C4C5732987CB55AC2`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 04:13 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `Goel_Ntalampekos_topological_Schottky_problem_v3_frozen.pdf` | 847,675 | `16422aacb9357c4a43a08e0a30a391be4feb4558ddc6e1458aaae784485a35e8` |
| `Goel_Ntalampekos_topological_Schottky_problem_v3.tex` | 208,398 | `421f0c9a357a862427d2f8d99338c8d829389a88476aabf0f620fca6270199a2` |
| `Goel_Ntalampekos_topological_Schottky_problem_v3_source.zip` | 56,523 | `df78e30f882ea97363322965fe2a0d4d6646fcde2cb018d19898672f113e970d` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `67782a71d81f5f7721f114c370ba207d61a1f4bb4b473ff73f4d7cd2e5ead2ff`) at **`2026-12-23 04:13:38 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `Goel_Ntalampekos_topological_Schottky_problem_v3_frozen.pdf.tsr` certifies `Goel_Ntalampekos_topological_Schottky_problem_v3_frozen.pdf` (SHA-256 `16422aacb9357c4a43a08e0a30a391be4feb4558ddc6e1458aaae784485a35e8`) at **`2026-12-23 04:13:38 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `67782a71d81f5f7721f114c370ba207d61a1f4bb4b473ff73f4d7cd2e5ead2ff`) — **Pending Bitcoin confirmation — submitted 2026-12-23 04:13 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `Goel_Ntalampekos_topological_Schottky_problem_v3_frozen.pdf.ots` certifies `Goel_Ntalampekos_topological_Schottky_problem_v3_frozen.pdf` (SHA-256 `16422aacb9357c4a43a08e0a30a391be4feb4558ddc6e1458aaae784485a35e8`) — **Pending Bitcoin confirmation — submitted 2026-12-23 04:13 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25551212
- **GitHub:** https://github.com/david44hello/paper_ntalampekos-topological-schottky-problem/tree/v3
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25551212`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_ntalampekos-topological-schottky-problem/tree/v3`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_ntalampekos-topological-schottky-problem`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `Goel_Ntalampekos_topological_Schottky_problem_v3_frozen.pdf` and `Goel_Ntalampekos_topological_Schottky_problem_v3_frozen.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
