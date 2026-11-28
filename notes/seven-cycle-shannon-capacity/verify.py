"""Replay the unmodified published construction checker and compare both 680-dimensional certificates."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys

PIN = "b5d6c2c2c981f89f5c62f3db9d26dab045464f81"
HERE = Path(__file__).resolve().parent


def sha(path):
    return hashlib.sha256(path.read_bytes().replace(b"\r\n", b"\n")).hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("tang", type=Path, help="Directory of Leo Tang's certificate at commit " + PIN)
    args = parser.parse_args()
    tang = args.tang.resolve()
    for relative, expected in [("check_c9.py", "9591b7f2c53faef015a1043003ce3b48a270bea6d0bec2f42db57d60167349fb"),
                               ("certificate.json", "8d55f7465bdedf6b1ea9c4ad3504c1b68c93705500590ff11b6fca66cb9d1f2a"),
                               ("vendor_tan.sha256", "1075a446af99d8db5c072e25b41b62fad1f3efc1863e8ca6a92d423ab84b7eb5")]:
        if sha(tang / relative) != expected:
            raise ValueError("Pinned file differs: " + relative)
    for entry in (tang / "vendor_tan.sha256").read_text().splitlines():
        digest, relative = entry.split(maxsplit=1)
        if sha(tang / "vendor_tan" / relative.lstrip("*")) != digest:
            raise ValueError("Pinned input differs: " + relative)
    new = json.loads((HERE / "certificate.json").read_text())
    old = json.loads((tang / "certificate.json").read_text())
    dimension = new["dimension"]
    count, previous = int(new["M"]), int(old["M"])
    if dimension != 680 or old["dimension"] != dimension or count <= previous:
        raise ValueError("The claimed same-dimension comparison fails")
    lower = 325883902501314513
    scaled = count * (10 ** 17) ** dimension
    if not lower ** dimension < scaled < (lower + 1) ** dimension:
        raise ValueError("The decimal interval fails")
    subprocess.run([sys.executable, "-I", "-B", str(tang / "check_c9.py"), str(HERE / "certificate.json")],
                   check=True, cwd=tang)
    print("Both certificates have dimension 680. The new construction has more words.")
    print("3.25883902501314513 < M^(1/680) < 3.25883902501314514")


if __name__ == "__main__":
    main()
