"""Check the self-contained Palomar statements against the proof-side declarations."""

import json
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def read(path):
    return (ROOT / path).read_text(encoding="utf-8")


def main():
    config = json.loads(read("comparator.json"))
    challenge = read("Challenge.lean")
    definitions, marker, targets = challenge.partition("/-! ## Palomar statements -/")
    if not marker or definitions + "end Challenge\n" != read("Statements.lean"):
        raise SystemExit("Statements.lean must match the definitions in Challenge.lean.")

    # Both modules declare the same closed propositions in namespace Challenge.
    pattern = r"^theorem (\w+) : (\w+) :="
    declarations = re.findall(pattern, targets, re.MULTILINE)
    names = ["Challenge." + name for name, _ in declarations]
    if len(names) != 2 or names != config["theorem_names"]:
        raise SystemExit("The Challenge declarations must match comparator.json in order.")
    solution = read("Solution.lean")
    if re.search(r"^(?:public )?import Challenge\b", solution, re.MULTILINE):
        raise SystemExit("Solution.lean cannot import the Challenge placeholders.")
    proved = re.findall(pattern, solution, re.MULTILINE)
    for name, proposition in declarations:
        if (name, proposition) not in proved:
            raise SystemExit(f"Missing Solution declaration for {name} : {proposition}")
        print(f"Challenge.{name} : Challenge.{proposition}")


if __name__ == "__main__":
    main()
