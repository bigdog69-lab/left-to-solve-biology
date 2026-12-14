#!/usr/bin/env bash
# Demonstration of interval reproduction. This is separate from the note-only PR.
set -euo pipefail
bio=$(realpath "${1:?Supply path to biology checkout}")
id=planar-mass-action-hilbert-number
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cp certificates/verify9.py "$work/run.py"
echo "    print('{\"interval\": [\"3\", \"3\"]}')" >> "$work/run.py"
cp certificates/verify9.md "$work/README.md"
echo '{"interval":["3","3"]}' > "$work/claim.json"
sha256sum "$work/run.py"
bash "$bio/tools/biology_run.sh" "$work" "$bio/problems/$id.json"
