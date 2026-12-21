import json
import os
import subprocess
import sys


command = [sys.executable, os.environ["SBY_MAIN"], "--dumptaskinfo"]
config = os.environ.get("SBY_FILE", "taskinfo.sby")


def check_tasks(arguments, expected):
    result = subprocess.run(
        command + arguments, capture_output=True, text=True, check=True
    )
    info = json.loads(result.stdout)
    assert {name: task["mode"] for name, task in info.items()} == expected, info


check_tasks([config], {"default_bmc": "bmc"})
check_tasks([config, "selected_cover"], {"selected_cover": "cover"})
check_tasks(["-T", "selected_cover", config], {"selected_cover": "cover"})
check_tasks(
    ["-T", "selected_cover", "-T", "default_bmc", config],
    {"selected_cover": "cover", "default_bmc": "bmc"},
)
check_tasks(
    ["-T", "runtime_7", config, "selected_cover"],
    {"selected_cover": "cover", "runtime_7": "cover"},
)
result = subprocess.run(
    command + [config, "missing_task"], capture_output=True, text=True
)
assert result.returncode != 0, result.stdout
assert "didn't match any lines in [tasks]" in result.stderr, result.stderr
