"""Verify distributed file bytes and the named Lean dependency reports."""
import argparse
import json
import hashlib
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
REPORT_COUNT = 33


def require(ok, message):
    if not ok:
        raise ValueError(message)


def check_template(citation, template):
    """Require the deposit label to identify the same source edition as CFF."""
    for key, field in (("version", "version"), ("date-released", "publication_date"),
                       ("title", "title")):
        lines = re.findall(r'^' + re.escape(key) + r': "([^"\n]+)"[ \t]*$', citation, re.M)
        require(len(lines) == 1 and lines[0] == template.get(field), f"Metadata drift in {key}")


def check_metadata():
    citation = (ROOT / "CITATION.cff").read_text(encoding="utf-8")
    template = json.loads((ROOT / ".zenodo.json").read_text(encoding="utf-8"))
    check_template(citation, template)
    for key in ("title", "version", "publication_date"):
        try:
            check_template(citation, {**template, key: None})
        except ValueError:
            continue
        raise RuntimeError(f"Accepted missing metadata for {key}")
    print("Verified title, edition and issue date with three negative controls.")


def inventory(tracked):
    """Use the Git path list in CI. Archives can check the listed files alone."""
    manifest = ROOT / "MANIFEST.sha256"
    expected = {}
    for line in manifest.read_text(encoding="utf-8").splitlines():
        match = re.fullmatch(r"([a-f0-9]{64})  (.+)", line)
        require(match, f"Invalid inventory row {line!r}")
        digest, name = match.groups()
        require(name not in expected and name != manifest.name, f"Repeated or circular path {name}")
        path = ROOT / name
        require(not path.is_symlink() and ROOT in path.resolve().parents, f"Invalid path {name}")
        expected[name] = digest
    require(expected, "Empty inventory")
    if tracked is not None:
        paths = tracked.read_bytes().decode("utf-8").split("\0")
        require(paths.pop() == "" and len(paths) == len(set(paths)), "Invalid Git path list")
        difference = (set(expected) | {manifest.name}) ^ set(paths)
        require(not difference, f"Inventory differs from Git at {sorted(difference)}")
    for name, digest in expected.items():
        actual = hashlib.sha256((ROOT / name).read_bytes()).hexdigest()
        require(digest == actual, f"SHA-256 mismatch in {name}")
    print(f"Verified {len(expected)} distributed files")


def check_regimes():
    """Tie the two finite counts to the actual certified parameter triples."""
    import json
    from math import comb

    witness = ROOT / "witness_beal_order3_jets.json"
    rows = json.loads(witness.read_text(encoding="utf-8"))["vandermonde_matroid_cuts"]
    regimes = sorted((t["p"], t["k"], t["D"] + 1) for t in rows)
    module = ROOT / "lean" / "BealOrder3" / "UniformMatroidCutRank.lean"
    body = module.read_text(encoding="utf-8").split(
        "theorem concrete_vandermonde_mds_minors_certified :", 1
    )[1].split(":=", 1)[0]
    triples = re.findall(r"checkAllVandermondeMinors (\d+) (\d+) (\d+) = true", body)
    certified = sorted(tuple(map(int, triple)) for triple in triples)
    require(regimes == certified and len(set(regimes)) == len(regimes) == 9,
            "The nine witness and Lean regimes must agree")
    require(all(t["cuts_verified"] == 2 ** t["k"] for t in rows), "Per-regime cut count")
    cuts = sum(2 ** k for _, k, _ in regimes)
    minors = sum(comb(k, r) for _, k, r in regimes)
    require((cuts, minors) == (1024, 252), f"Unexpected totals {cuts}, {minors}")
    print(f"Nine regimes cover {cuts} cuts and {minors} maximal minors")



def reports(actual):
    source = (ROOT / "lean" / "VerifyAxioms.lean").read_text(encoding="utf-8")
    names = re.findall(r"(?m)^[ \t]*#print axioms[ \t]+(\S+)[ \t]*$", source)
    require(len(names) == len(set(names)) == REPORT_COUNT, "Unexpected declaration list")
    # Lean wraps long dependency lists after commas. Preserve report boundaries.
    lines = re.sub(r",\n[ \t]+", ", ", actual.read_text(encoding="utf-8")).splitlines()
    require(len(lines) == len(names), "Unexpected number of Lean reports")
    for name, line in zip(names, lines):
        prefix = f"'{name}' "
        require(line.startswith(prefix), f"Expected the report for {name}")
        text = line[len(prefix):]
        if text == "does not depend on any axioms":
            continue
        result = re.fullmatch(r"depends on axioms: \[([^\]]+)\]", text)
        require(result, f"Malformed report for {name}")
        deps = result.group(1).split(", ")
        require(len(deps) == len(set(deps)) and set(deps) <= ALLOWED,
                f"Unexpected dependencies for {name}: {deps}")
    saved = (ROOT / "lean" / "ExpectedAxioms.txt").read_text(encoding="utf-8").splitlines()
    require(lines == saved, "Fresh dependencies differ from the published reports")
    print(f"Verified {len(names)} named reports under Lean 4.35.0")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--tracked", type=Path, help="Output of git ls-files -z")
    parser.add_argument("--axioms", type=Path, help="Fresh Lean output for VerifyAxioms.lean")
    args = parser.parse_args()
    check_metadata()
    inventory(args.tracked)
    check_regimes()
    if args.axioms is not None:
        reports(args.axioms)
