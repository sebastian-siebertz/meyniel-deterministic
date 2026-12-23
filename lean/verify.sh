#!/bin/sh
# Usage: ./verify.sh [--nanoda]
set -eu
cd "$(dirname "$0")"
case "${1-}" in
  ""|--nanoda) ;;
  *) echo "usage: ./verify.sh [--nanoda]" >&2; exit 2 ;;
esac
# With an existing Mathlib package directory, keep the test build separate.
if [ -n "${MEYNIEL_PACKAGES-}" ]; then
  packages=$(cd "$MEYNIEL_PACKAGES" && pwd -P)
  scratch=$(mktemp -d "${TMPDIR:-/tmp}/meyniel-check.XXXXXXXX")
  trap 'rm -rf "$scratch"' EXIT
  mkdir "$scratch/.lake"
  ln -s "$packages" "$scratch/.lake/packages"
  cp -R lean-toolchain lakefile.toml lake-manifest.json MeynielLog MeynielLog.lean Check.lean nanoda.json "$scratch/"
  cd "$scratch"
fi
lean --version
lake build MeynielLog
lake env lean Check.lean
lake env leanchecker -v MeynielLog
mkdir -p .lake/audit
lake env leanexport MeynielLog -- Pursuit.meyniel_logarithmic > .lake/audit/theorem.ndjson
lake env leanchecker --from-export .lake/audit/theorem.ndjson
if [ "${1-}" = --nanoda ]; then
  checker=${NANODA:-"$(lean --print-prefix)/bin/nanoda_bin"}
  cp nanoda.json .lake/audit/
  (cd .lake/audit && "$checker" nanoda.json)
fi
echo 'Verification passed.'
