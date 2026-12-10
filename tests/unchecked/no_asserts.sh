#!/bin/bash
set -e
python3 $SBY_MAIN -f $SBY_FILE $TASK
case $TASK in
  prove) grep -q "WARNING: mode prove checks ASSERT properties, but the design contains none." $WORKDIR/logfile.txt ;;
  cover) grep -q "WARNING: mode cover checks COVER properties, but the design contains none." $WORKDIR/logfile.txt ;;
esac
