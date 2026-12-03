# PutnamBench solutions

This directory contains all **672 Lean files** from
[`humanfia-lab/putnam`, `Putnam-bench-verified/`](https://huggingface.co/datasets/humanfia-lab/putnam/tree/9d1ab43046b7f0671e3590b7451527d374bdf6ef/Putnam-bench-verified)
at revision `9d1ab43046b7f0671e3590b7451527d374bdf6ef`.
Files retain their original contents and year directories, covering 1962–2025;
for example, `1962/Putnam1962A1.lean`. No `*.log` files are included.

## Reproduce the download

From the repository root, install the Hugging Face client and authenticate with
an account that can read the dataset:

```bash
python -m pip install huggingface_hub
hf auth login
```

Download only the requested folder at the pinned revision and copy its contents
into `putnambench/` (this overwrites local solution edits):

```bash
python - <<'PY'
from pathlib import Path
from shutil import copytree
from tempfile import TemporaryDirectory
from huggingface_hub import snapshot_download

with TemporaryDirectory() as staging:
    snapshot_download(
        repo_id="humanfia-lab/putnam",
        repo_type="dataset",
        revision="9d1ab43046b7f0671e3590b7451527d374bdf6ef",
        allow_patterns=["Putnam-bench-verified/**"],
        local_dir=staging,
    )
    copytree(
        Path(staging) / "Putnam-bench-verified",
        "putnambench",
        dirs_exist_ok=True,
    )
PY
```

Check the downloaded solution bytes against the included SHA-256 manifest:

```bash
cd putnambench
sha256sum --check SHA256SUMS
```

All 672 imported files were also checked against the upstream Git blob hashes
when this directory was populated. `SHA256SUMS` covers the solution files only.

## Reproduce Lean checking

Install [Elan](https://github.com/leanprover/elan#installation) and ensure `lake`
is on your `PATH`. The included `lean-toolchain` selects Lean `v4.27.0`.
`lakefile.lean` and `lake-manifest.json` pin Mathlib `v4.27.0` at
`a3a10db0e9d66acbebf76c5e6a135066525ac900` and its transitive dependencies.
These versions and dependency pins come from the same dataset revision's
[`reproduction-code/inputs/math-flow-bench/`](https://huggingface.co/datasets/humanfia-lab/putnam/tree/9d1ab43046b7f0671e3590b7451527d374bdf6ef/reproduction-code/inputs/math-flow-bench)
project; the local Lake package is adapted to check the year-based files directly.

Run from this directory:

```bash
lake exe cache get
lake env lean 1962/Putnam1962A1.lean
```

To check every solution in its own Lean process, using Bash:

```bash
failed=0
checked=0
while IFS= read -r solution; do
    checked=$((checked + 1))
    printf 'Checking %s\n' "$solution"
    if ! lake env lean "$solution"; then
        failed=$((failed + 1))
    fi
done < <(find . -mindepth 2 -maxdepth 2 -type f -name 'Putnam*.lean' | LC_ALL=C sort)
printf 'Checked %d files; %d failed.\n' "$checked" "$failed"
test "$checked" -eq 672 && test "$failed" -eq 0
```

Use these explicit checks: `lake build` alone does not check the year directories.
The commands stream diagnostics to the terminal without creating log files.

## Verification caveats

The upstream folder is named `Putnam-bench-verified`, but two files contain
unfinished proofs using `sorry`:

- [`1974/Putnam1974B1.lean`](1974/Putnam1974B1.lean)
- [`2013/Putnam2013A5.lean`](2013/Putnam2013A5.lean)

Lean normally accepts `sorry` with a warning, so a successful compilation alone
does not establish a complete proof. Some files also use `native_decide`.
The imported solutions are preserved as supplied; no claim of a fresh full Lean
or independent kernel verification is made here. Lean/Lake were unavailable in
the import environment, so the commands above have not been executed there.
