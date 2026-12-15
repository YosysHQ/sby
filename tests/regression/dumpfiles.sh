#!/bin/bash
set -euo pipefail

actual=$(python3 "$SBY_MAIN" --dumpfiles "$SBY_FILE" | LC_ALL=C sort)
diff -u <(printf '%s\n' first.v second.v) <(printf '%s\n' "$actual")
