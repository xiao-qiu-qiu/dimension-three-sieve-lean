"""Verify the exported statements and proof links using the expression DAG."""
from array import array
import json
import mmap
from pathlib import Path
import re
import sys


BALANCED = "ThreeSieve.lower_sieve_6390"
ONE_SIDED = "ThreeSieve.one_sided_lower_sieve_6390"
INTEGER = "ThreeSieve.three_class_cover_6390"
CUBIC = "ThreeSieve.cubic_ideal_cover_6390"
TARGETS = {BALANCED, ONE_SIDED, INTEGER, CUBIC}


def index(stream):
    names = [""]
    offsets = array("Q")
    targets = {}
    expr_id = re.compile(rb'[\{,]"ie":(\d+)[,}]')
    while True:
        start = stream.tell()
        line = stream.readline()
        if not line:
            break
        if line.startswith(b'{"in":'):
            record = json.loads(line)
            assert record["in"] == len(names)
            part = record.get("str", record.get("num"))
            prefix = names[part["pre"]]
            suffix = str(part.get("str", part.get("i")))
            names.append(f"{prefix}.{suffix}" if prefix else suffix)
        elif line.startswith(b'{"thm":'):
            entry = json.loads(line)["thm"]
            name = names[entry["name"]]
            if name in TARGETS:
                assert name not in targets
                targets[name] = entry
        elif b'"ie":' in line:
            match = expr_id.search(line)
            assert match and int(match[1]) == len(offsets)
            offsets.append(start)
    assert set(targets) == TARGETS
    return names, offsets, targets


def read_expression(stream, offsets, root):
    todo = [root]
    nodes = {}
    while todo:
        node = todo.pop()
        if node in nodes:
            continue
        stream.seek(offsets[node])
        record = json.loads(stream.readline())
        assert record.pop("ie") == node
        (kind, value), = record.items()
        nodes[node] = kind, value
        if kind == "app":
            todo.extend([value["fn"], value["arg"]])
        elif kind in {"lam", "forallE", "letE"}:
            todo.extend([value["body"], value["type"]])
            if kind == "letE":
                todo.append(value["value"])
        elif kind == "proj":
            todo.append(value["struct"])
        elif kind not in {"const", "natVal", "bvar", "sort", "strVal"}:
            raise ValueError(kind)
    return nodes


def references(names, nodes):
    constants = {names[value["name"]] for kind, value in nodes.values() if kind == "const"}
    return {name for name in constants if name.startswith("ThreeSieve.")}


def check_fractions(names, nodes, name):
    def application(index):
        arguments = []
        kind, expr = nodes[index]
        while kind == "app":
            arguments.append(expr["arg"])
            kind, expr = nodes[expr["fn"]]
        head = names[expr["name"]] if kind == "const" else None
        return head, arguments[::-1]

    def numeral(index):
        head, args = application(index)
        if head != "OfNat.ofNat" or application(args[0]) != ("Real", []):
            return None
        kind, digits = nodes[args[1]]
        assert kind == "natVal"
        return int(digits)

    fractions = {}
    exponents = []
    for index in nodes:
        head, args = application(index)
        if len(args) != 6:
            continue
        if head == "HDiv.hDiv":
            fractions[index] = numeral(args[4]), numeral(args[5])
        elif head == "HPow.hPow":
            exponents.append(args[5])
    ratios = {p for p in fractions.values() if None not in p}
    if name in {INTEGER, CUBIC}:
        assert [fractions[i] for i in exponents] == [(639, 100)]
        assert ratios == {(639, 100)}
    else:
        assert ratios == {(639, 100), (1, 10000)}
        assert any(nodes[i][0] == "bvar" for i in exponents)
        assert any(application(i)[0] == "LT.lt" and len(application(i)[1]) == 4
                   and fractions.get(application(i)[1][-1]) == (639, 100)
                   and nodes[application(i)[1][-2]][0] == "bvar" for i in nodes)
    return sorted(ratios)


def main(path):
    with path.open("rb") as file, mmap.mmap(file.fileno(), 0, access=mmap.ACCESS_READ) as stream:
        names, offsets, targets = index(stream)
        for name, entry in targets.items():
            statement = read_expression(stream, offsets, entry["type"])
            constants = references(names, statement)
            proof = references(names, read_expression(stream, offsets, entry["value"]))
            fractions = check_fractions(names, statement, name)
            print(name, "fractions", fractions, "type", sorted(constants), "proof", sorted(proof))
            if name in {BALANCED, ONE_SIDED}:
                assert "ThreeSieve.strict_cloud" in proof
                assert "ThreeSieve.remainder" in constants
                assert ("ThreeSieve.Balanced" in constants) == (name == BALANCED)
                assert "ThreeSieve.OneSided" not in constants
                assert ("ThreeSieve.lower_of_cloud" if name == BALANCED
                        else "ThreeSieve.one_sided_of_cloud") in proof
            else:
                assert not constants
                assert (BALANCED if name == INTEGER else INTEGER) in proof


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run the checker without -O")
    main(Path(sys.argv[1]))
