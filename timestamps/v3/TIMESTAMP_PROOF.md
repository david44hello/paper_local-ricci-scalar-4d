# Cryptographic Timestamp Proof — paper_local-ricci-scalar-4d (v3)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_local-ricci-scalar-4d (v3)`
- **Proof Package Generated:** `2026-12-23 02:14:46 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `af338e24b9f1f6bc17b476f35db60e459c88c649485bae7a004cec2739f31523`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 02:14:40 UTC** (signed by DigiCert, serial `0x17997927E8C6F8AD05DE73563EA79D4D`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 02:14 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `local_ricci_scalar_4d_v3_frozen.pdf` | 739,945 | `dc88a8571e583b13a400cdd2f919557a5a7039dd573b51a0d8c1e9d7d5026d21` |
| `local_ricci_scalar_4d_v3.tex` | 155,414 | `5d11cef0205870cafb4bcd655030a3ea5c004569e689805519153056cbfd516a` |
| `local_ricci_scalar_4d_v3_source.zip` | 93,729 | `9cda3a32f9a92b8671edc5167116e595322a86c81d6e5698671b81f052f1bd75` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `af338e24b9f1f6bc17b476f35db60e459c88c649485bae7a004cec2739f31523`) at **`2026-12-23 02:14:40 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `local_ricci_scalar_4d_v3_frozen.pdf.tsr` certifies `local_ricci_scalar_4d_v3_frozen.pdf` (SHA-256 `dc88a8571e583b13a400cdd2f919557a5a7039dd573b51a0d8c1e9d7d5026d21`) at **`2026-12-23 02:14:40 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `af338e24b9f1f6bc17b476f35db60e459c88c649485bae7a004cec2739f31523`) — **Pending Bitcoin confirmation — submitted 2026-12-23 02:14 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `local_ricci_scalar_4d_v3_frozen.pdf.ots` certifies `local_ricci_scalar_4d_v3_frozen.pdf` (SHA-256 `dc88a8571e583b13a400cdd2f919557a5a7039dd573b51a0d8c1e9d7d5026d21`) — **Pending Bitcoin confirmation — submitted 2026-12-23 02:14 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25549160
- **GitHub:** https://github.com/david44hello/paper_local-ricci-scalar-4d/tree/v3
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25549160`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_local-ricci-scalar-4d/tree/v3`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_local-ricci-scalar-4d`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `local_ricci_scalar_4d_v3_frozen.pdf` and `local_ricci_scalar_4d_v3_frozen.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
