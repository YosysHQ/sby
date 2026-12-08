"""Exercise CLI export with deterministic initial-step and elapsed times."""
import csv
import json
from pathlib import Path
import sqlite3
import subprocess
import sys
from tempfile import TemporaryDirectory

sby = Path(sys.argv[1]).resolve()
sys.path.insert(0, str(sby.parent))
from sby_status import SQLSCRIPT

with TemporaryDirectory() as workdir:
    with sqlite3.connect(Path(workdir) / "status.sqlite") as db:
        db.executescript(SQLSCRIPT)
        db.execute("INSERT INTO task VALUES (1, ?, 'bmc', 'bmc', 100.0)", (workdir,))
        db.executemany(
            "INSERT INTO task_property VALUES (?, 1, 'top.v:2', '[]', ?, 'ASSERT', 100.0)",
            [(1, "initial"), (2, "later"), (3, "unknown")],
        )
        db.executemany(
            "INSERT INTO task_property_status VALUES (?, ?, NULL, ?, ?, ?)",
            [(1, 1, "FAIL", '{"step":0}', 100.001),
             (2, 2, "PASS", '{"step":3}', 101.25),
             (3, 3, "UNKNOWN", '{}', 101.5)],
        )
    def report(fmt):
        return subprocess.check_output(
            [sys.executable, str(sby), "--statusfmt", fmt, workdir],
            text=True,
        )
    csv_rows = {row["name"]: row for row in csv.DictReader(report("csv").splitlines())}
    assert csv_rows["initial"]["depth"] == "0", csv_rows
    assert csv_rows["initial"]["time"] == "0.0", csv_rows
    rows = {row["name"]: row for row in map(json.loads, report("jsonl").splitlines())}
    assert rows["initial"]["depth"] == 0, rows
    assert rows["initial"]["time"] == 0.0, rows
    assert rows["later"]["depth"] == 3 and rows["later"]["time"] == 1.25, rows
    assert "depth" not in rows["unknown"] and "trace" not in rows["initial"], rows
print("CSV retains zeros; JSONL retains numeric zero and omits unavailable data.")
