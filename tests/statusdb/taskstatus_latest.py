import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

sby_main = Path(sys.argv[1]).resolve()
sys.path.insert(0, str(sby_main.parent))
from sby_status import SbyStatusDb


with TemporaryDirectory() as workdir:
    db = SbyStatusDb(Path(workdir) / "status.sqlite", task=None)
    for run, (name, status) in enumerate([
        ("failed", "PASS"),
        ("pending", "PASS"),
        ("independent", "PASS"),
        ("failed", "FAIL"),
        ("pending", None),
    ]):
        db.task_id = db.create_task(
            workdir=f"job_{name}", name=name, mode="bmc", now=run,
        )
        if status is not None:
            db.set_task_status(status)
    db.con.close()

    command = [sys.executable, str(sby_main), workdir, "--taskstatus"]
    history = subprocess.check_output(command, text=True).splitlines()
    assert history == ["failed FAIL,PASS", "independent PASS", "pending PASS"], history

    latest = subprocess.check_output([*command, "--latest"], text=True).splitlines()
    assert latest == ["failed FAIL", "independent PASS", "pending UNKNOWN"], latest
