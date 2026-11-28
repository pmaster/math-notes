"""Check the three Lean modules in a Lake environment that provides Mathlib."""
from pathlib import Path
import argparse
import os
import subprocess
import tempfile


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("project", type=Path, help="Path to the Lake project that provides Mathlib")
    parser.add_argument("--lake", default="lake", help="Lake executable")
    args = parser.parse_args()
    source = Path(__file__).resolve().parent
    project = args.project.resolve(strict=True)
    with tempfile.TemporaryDirectory() as build_dir:
        env = os.environ.copy()
        prep = subprocess.run(
            [args.lake, "env", "lean", "--print-prefix"],
            cwd=project, text=True, capture_output=True, check=True
        )
        lean_root = Path(prep.stdout.strip().splitlines()[-1])
        # Ask Lake for its exact package search path, keeping relative entries
        # relative to the project, which is also the working directory below.
        path = subprocess.run(
            [args.lake, "env", os.sys.executable, "-c", "import os; print(os.environ.get('LEAN_PATH',''))"],
            cwd=project, text=True, capture_output=True, check=True
        ).stdout.strip().splitlines()[-1]
        env["LEAN_PATH"] = os.pathsep.join([build_dir, path])
        lean = lean_root / "bin" / ("lean.exe" if os.name == "nt" else "lean")
        for name in ["CosetPath", "IntegerBalance", "FairCounts"]:
            output = Path(build_dir) / f"{name}.olean"
            # The module root for -o must contain the input .lean file.
            subprocess.run(
                [str(lean), "--root", str(source), "-o", str(output), str(source / f"{name}.lean")],
                cwd=project, env=env, check=True
            )


if __name__ == "__main__":
    main()
