#!/bin/bash
set -e
python3 $SBY_MAIN -f $SBY_FILE $TASK
grep -q "WARNING: mode $TASK does not check liveness properties (1 found" $WORKDIR/logfile.txt
