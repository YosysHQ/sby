#!/bin/bash
set -e
python3 taskinfo.py
python3 "$SBY_MAIN" -f "$SBY_FILE" "$TASK"
