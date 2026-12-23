#!/bin/sh
# Replay the supplied theorem without fetching Mathlib.
set -eu
cd "$(dirname "$0")"
prefix=$(lean --print-prefix)
work=$(mktemp -d "${TMPDIR:-/tmp}/meyniel-replay.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
gzip -dc ../output/lean/meyniel-logarithmic.ndjson.gz > "$work/theorem.ndjson"
cp nanoda.json "$work/"
cd "$work"
"$prefix/bin/leanchecker" --from-export theorem.ndjson
if [ "${1-}" = --nanoda ]; then
  "${NANODA:-$prefix/bin/nanoda_bin}" nanoda.json
fi
