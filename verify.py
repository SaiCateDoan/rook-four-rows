"""Recheck the four-row result, including the published three-row lower bound."""
import argparse
import os
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory


def main():
    project = Path(__file__).resolve().parent
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--three-rows", type=Path, default=project.parent / "rook-three-rows",
                        help="directory containing the three-row proof source")
    args = parser.parse_args()
    earlier = args.three_rows.resolve()
    if not (earlier / "WordTheorem.lean").is_file():
        parser.error("supply --three-rows pointing to a checkout of SaiCateDoan/rook-three-rows")
    lean = shutil.which("lean")
    if not lean:
        executable = "lean.exe" if os.name == "nt" else "lean"
        lean = str(Path.home() / ".elan" / "bin" / executable)
    with TemporaryDirectory(prefix="four-row-lean-") as folder:
        build = Path(folder)
        env = {**os.environ, "LEAN_PATH": str(build)}
        subprocess.run([lean, "--version"], cwd=project, env=env, check=True)
        groups = [
            (project, ["Words", "Layout", "Normalize", "WordLayout", "FiveColumnCertificate",
                       "FiveConstruction", "Threshold", "Uniformity"]),
            (earlier, ["Rook", "Certificate", "WordTheorem"]),
            (project, ["Exact"]),
        ]
        for source, modules in groups:
            for module in modules:
                print(f"Checking {source.name}/{module}.lean", flush=True)
                subprocess.run(
                    [lean, "-j", "3", "-o", str(build / f"{module}.olean"), f"{module}.lean"],
                    cwd=source, env=env, check=True,
                )


if __name__ == "__main__":
    main()
