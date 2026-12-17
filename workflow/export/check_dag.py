"""Round-trip test of the flat term form: the same milestone exported normally and with EXPORT_DAG_ALL=1 must hold the same terms.
usage: check_dag.py NORMAL/statements.jsonl FLAT/statements.jsonl"""
import io, json, os, sys
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))
import terms
n = flat = 0
for a, b in zip(io.open(sys.argv[1], encoding="utf-8"), io.open(sys.argv[2], encoding="utf-8"), strict=True):
    x, y = json.loads(a), json.loads(b)
    assert (x["thy"], x["name"], x["kind"]) == (y["thy"], y["name"], y["kind"])
    assert x.get("constants") == y.get("constants") and x["type_vars" if "type_vars" in x else "kind"] == y["type_vars" if "type_vars" in y else "kind"], x["name"]
    if "concl" in x:
        assert terms.canonical(x) == terms.canonical(y), (x["thy"], x["name"])
        n += 1
        flat += "nodes" in y
print("statements equal:", n, "flat:", flat)
