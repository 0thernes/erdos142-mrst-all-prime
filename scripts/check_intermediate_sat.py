# SPDX-License-Identifier: Apache-2.0
"""Recompute every prime instance and compare stable fields. No proof trace is read."""
import json
import sys
from importlib.metadata import version
from pathlib import Path

if not __debug__:
    raise SystemExit("Run with Python assertions enabled")
if version("python-sat") != "1.9.dev25":
    raise SystemExit("Install python-sat==1.9.dev25 to reproduce the CNF digests")

from intermediate_sat import check

records = json.loads((Path(__file__).resolve().parents[1] /
                      "audit_artifacts/intermediate_sat.json").read_text("utf-8"))
if [rec["p"] for rec in records] != [11, 13, 17, 19, 23]:
    raise SystemExit("Missing or misordered prime record")
for row in records:
    p = row["p"]
    result = check(p)
    required = {"p", "N", "aps", "choices", "variables", "clauses", "sha256",
                "solver", "unsat", "without_endpoint_sat"}
    if set(row) != required or row["N"] != p * (p - 1) + 3 or row["choices"] != p + 1:
        raise SystemExit(f"Invalid reference fields for p={p}")
    if result["unsat"] is not True or result["without_endpoint_sat"] is not True:
        raise SystemExit(f"Unexpected solver result for p={p}")
    if {key: result[key] for key in required} != row:
        raise SystemExit(f"Changed CNF or decision for p={p}")
    print(f"p={p}  N={row['N']}  {row['aps']} progressions  UNSAT  endpoint SAT  SHA-256 matched")
