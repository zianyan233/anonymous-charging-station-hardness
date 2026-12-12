"""Rebuild every local module, check each named axiom report, replay exact tests."""
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
MODULES = {
    "RWires": [
        "Recharge.Layout.si_inj",
        "Recharge.Layout.ti_inj",
        "Recharge.Layout.pin_inj",
        "Recharge.Layout.pout_inj",
        "Recharge.Layout.early"
    ],
    "RCuts": [
        "Recharge.Layout.gap",
        "Recharge.Layout.keep",
        "Recharge.Layout.keep_walk",
        "Recharge.Layout.one_step"
    ],
    "RNeighbors": [
        "Recharge.Layout.preserve_walk",
        "Recharge.Layout.must_hub",
        "Recharge.Layout.near_bound",
        "Recharge.Layout.bound"
    ],
    "RSaturation": [
        "Recharge.Layout.gain_bound",
        "Recharge.Layout.no_start",
        "Recharge.Layout.saturated"
    ],
    "RTrace": [
        "Recharge.Layout.isolated",
        "Recharge.Layout.filled",
        "Recharge.Layout.necessity"
    ],
    "RShift": [
        "Recharge.Layout.local_exists",
        "Recharge.Layout.local_wire",
        "Recharge.Layout.local_avoids",
        "Recharge.Layout.increasing",
        "Recharge.Layout.local_inj"
    ],
    "RComplete": [
        "Recharge.Layout.unique_start",
        "Recharge.Layout.assigned_route",
        "Recharge.Layout.sufficiency"
    ],
    "RGrid": [
        "Recharge.Grid.balanced",
        "Recharge.Grid.next_label",
        "Recharge.Grid.origin_label"
    ],
    "REncode": [
        "Recharge.Grid.pick_size",
        "Recharge.Grid.initial",
        "Recharge.Grid.advance",
        "Recharge.Grid.leave_inj",
        "Recharge.Grid.ready"
    ],
    "RDecode": [
        "Recharge.Grid.run_line",
        "Recharge.Grid.all_cells",
        "Recharge.Grid.one_choice",
        "Recharge.Grid.readback",
        "Recharge.Grid.decode"
    ],
    "RDegree": [
        "Recharge.Layout.bichrome",
        "Recharge.Layout.two_colors",
        "Recharge.Layout.code_inj",
        "Recharge.Layout.degree"
    ],
    "RPath": [
        "Recharge.Layout.reach_regular",
        "Recharge.Layout.reach_S",
        "Recharge.Layout.reach_T",
        "Recharge.Layout.link_in",
        "Recharge.Layout.link_out"
    ],
    "RReach": [
        "Recharge.Grid.available",
        "Recharge.Grid.retreat",
        "Recharge.Grid.touched",
        "Recharge.Grid.bridge",
        "Recharge.Grid.connected"
    ],
    "RExact": [
        "Recharge.Layout.physical_size",
        "Recharge.Grid.place_works",
        "Recharge.Grid.all_placements",
        "Recharge.Grid.place_inj",
        "Recharge.Grid.number",
        "Recharge.Grid.iff_clique",
        "Recharge.Grid.hard_instance"
    ]
}
CASES = ["physical", "enumeration"]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def main():
    version = subprocess.check_output(["lean", "--version"], text=True).strip()
    print(version, flush=True)
    require("version 4.33.1," in version, "expected Lean 4.33.1")
    require({f.stem for f in (ROOT / "lean").glob("*.lean")} == set(MODULES),
            "unexpected Lean source list")
    done = 0
    with tempfile.TemporaryDirectory() as tmp:
        env = dict(os.environ, LEAN_NUM_THREADS="2")
        extra = [str(Path(x).resolve()) for x in env.get("LEAN_PATH", "").split(os.pathsep) if x]
        extra = [p for p in extra if not any((Path(p) / (name + ".olean")).is_file()
                                              for name in MODULES)]
        env["LEAN_PATH"] = os.pathsep.join([tmp] + extra)
        for module, expected in MODULES.items():
            src = ROOT / "lean" / (module + ".lean")
            data = src.read_text()
            forbidden = (r"\b(sorry|sorryAx|admit|axiom|unsafe|native_decide|implemented_by|partial|"
                         r"extern|run_tac|elab|macro)\b")
            require(not re.search(forbidden, data), module + ": prohibited syntax")
            (Path(tmp) / src.name).write_text(data)
            proc = subprocess.run(["lean", "-DwarningAsError=true", "-o", module + ".olean", src.name],
                                  cwd=tmp, env=env, capture_output=True, text=True)
            log = (proc.stdout + proc.stderr).strip()
            print(log, flush=True)
            require(proc.returncode == 0 and not re.search(r"warning:|error:|sorryAx", log),
                    module + ": compilation")
            reports = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", log)
            require(len(reports) == data.count("#print axioms") and [n for n, _ in reports] == expected,
                    module + ": unexpected axiom report")
            for name, axioms in reports:
                require(set(axioms.split(", ")) <= ALLOWED, name + ": nonstandard dependency")
                done += 1
    print(f"PASS {len(MODULES)} source modules; {done} named axiom checks", flush=True)
    for name in CASES:
        path = ROOT / "verification" / (name + ".py")
        got = subprocess.check_output([sys.executable, "-B", str(path)])
        require(got == path.with_suffix(".json").read_bytes(), name + ": output mismatch")
        print(f"PASS {name}.py: exact output matches", flush=True)


if __name__ == "__main__":
    main()

