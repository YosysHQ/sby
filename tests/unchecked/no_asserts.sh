#!/bin/bash
set -e
python3 $SBY_MAIN -f $SBY_FILE $TASK
case $TASK in
  prove) grep -q "WARNING: the design contains no ASSERT property, which is what mode prove checks." $WORKDIR/logfile.txt ;;
  cover) grep -q "WARNING: the design contains no COVER property, which is what mode cover checks." $WORKDIR/logfile.txt ;;
esac
