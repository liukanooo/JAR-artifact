"""Build the JAR development, check it with Coq, and reproduce Table 1."""
import argparse
import os
from pathlib import Path
import shutil
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
TABLE = [
    ("Trace framework", 5497, ("tracelib/**/*.v",)),
    ("DFS", 3289, ("algorithms/DFS/*.v",)),
    ("BFS", 1133, ("algorithms/BFS/*.v",)),
    ("Dijkstra", 3100, ("algorithms/Dijkstra/*.v", "algorithms/DijkstraSupport/*.v")),
    ("Algorithm utilities", 34, ("algorithms/*.v",)),
]


def count_table():
    selected = set()
    total = 0
    correct = True
    print("Table 1                         Files    Lines")
    for label, expected, patterns in TABLE:
        files = {p for pattern in patterns for p in Path(".").glob(pattern)}
        if files & selected:
            raise ValueError("Overlapping Table 1 source groups")
        selected |= files
        lines = sum(len(p.read_bytes().splitlines()) for p in files)
        print(f"{label:32} {len(files):4} {lines:8,}")
        if lines != expected:
            print(f"  Paper reports {expected:,} lines for {label}.")
            correct = False
        total += lines
    print(f"{'Total':32} {len(selected):4} {total:8,}", flush=True)
    if not correct or total != 13053:
        raise ValueError("Source counts differ from Table 1")
    return sorted(p.as_posix() for p in selected)


def verify(bin_dir, targets):
    def tool(name):
        path = shutil.which(name, path=bin_dir)
        if not path:
            raise ValueError(f"Cannot find {name}. Set PATH or pass --coq-bin DIR.")
        return str(Path(path).resolve())

    coqc, coqdep, coqchk = map(tool, ("coqc", "coqdep", "coqchk"))
    subprocess.run([coqc, "--version"], check=True)
    mappings = []
    prefixes = {}
    for line in Path("_CoqProject").read_text(encoding="utf-8").splitlines():
        fields = line.partition("#")[0].split()
        if not fields:
            continue
        if len(fields) != 3 or fields[0] not in ("-R", "-Q"):
            raise ValueError(f"Unsupported _CoqProject entry: {line}")
        mappings.extend(fields)
        prefixes[fields[1]] = fields[2]

    # Only compile dependencies shipped in the artifact. A leftover .vo in the
    # source tree must never stand in for a missing source file.
    result = subprocess.run([coqdep, "-sort", *mappings, *targets], check=True,
                            capture_output=True, text=True)
    if result.stderr.strip():
        raise ValueError(result.stderr.strip())
    order = [Path(item).as_posix() for item in result.stdout.split()]
    supplied = {p.as_posix() for parent in prefixes for p in Path(parent).rglob("*.v")}
    if set(order) != supplied or len(order) != len(supplied):
        raise ValueError(f"Check the dependency list: {sorted(set(order) ^ supplied)}")
    build = Path(".build")
    build.mkdir(exist_ok=True)
    (build / "sources.txt").write_text("\n".join(order) + "\n", encoding="utf-8")
    for i, source in enumerate(order, 1):
        print(f"[{i}/{len(order)}] coqc {source}", flush=True)
        subprocess.run([coqc, *mappings, source], check=True)

    modules = []
    for source in targets:
        directory, path = source.split("/", 1)
        modules.append(prefixes[directory] + "." + path[:-2].replace("/", "."))
    print(f"coqchk: checking {len(modules)} modules and their dependencies", flush=True)
    subprocess.run([coqchk, "-silent", *mappings, *modules], check=True)
    with (build / "assumptions.txt").open("wb") as log:
        subprocess.run([coqc, *mappings, "Review.v"], stdout=log, check=True)
    print("Verification passed. Theorem types and assumptions: .build/assumptions.txt")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--count-only", action="store_true", help="only reproduce Table 1")
    parser.add_argument("--coq-bin", "-CoqBin", help="directory containing Coq executables")
    parser.add_argument("-Check", action="store_true", help=argparse.SUPPRESS)
    args = parser.parse_args()
    os.chdir(ROOT)
    targets = count_table()
    if not args.count_only:
        verify(args.coq_bin, targets)


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError, subprocess.CalledProcessError) as error:
        sys.exit(f"Verification failed: {error}")
