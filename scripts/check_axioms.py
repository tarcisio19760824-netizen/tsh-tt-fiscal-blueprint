#!/usr/bin/env python3
"""Validador fail-closed para TSHTT/Audit.lean (whitelist de axiomas + cobertura exata)."""
import os
import re
import sys
from pathlib import Path

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
MIN_DECLS = 26


def main() -> int:
    if len(sys.argv) != 3:
        print("Uso: check_axioms.py <TSHTT/Audit.lean> <audit_log.txt>", file=sys.stderr)
        return 2

    audit_lean = Path(sys.argv[1]).read_text(encoding="utf-8")
    audit_log = Path(sys.argv[2]).read_text(encoding="utf-8")

    expected = re.findall(r"^\s*#print\s+axioms\s+([A-Za-z0-9_.']+)", audit_lean, flags=re.MULTILINE)
    if len(expected) < MIN_DECLS:
        print(f"ERRO: apenas {len(expected)} diretivas #print axioms encontradas (minimo: {MIN_DECLS}).", file=sys.stderr)
        return 1

    found: dict[str, set[str]] = {}
    for m in re.finditer(r"'([^']+)'\s+depends on axioms:\s*\[([^\]]*)\]", audit_log, flags=re.DOTALL):
        axioms = {a.strip() for a in m.group(2).split(",") if a.strip()}
        found[m.group(1)] = axioms
    for m in re.finditer(r"'([^']+)'\s+does not depend on any axioms", audit_log):
        found[m.group(1)] = set()

    missing = [d for d in expected if d not in found]
    forbidden = {
        d: sorted(found[d] - ALLOWED_AXIOMS)
        for d in expected
        if d in found and (found[d] - ALLOWED_AXIOMS)
    }
    has_sorry_warn = bool(re.search(r"declaration uses 'sorry'", audit_log))
    warning_count = len(re.findall(r"\bwarning:", audit_log))

    summary_lines = [
        "## Auditoria de Axiomas (`TSHTT/Audit.lean`)",
        "",
        "| Metrica | Valor |",
        "| :--- | :--- |",
        f"| Declaracoes esperadas (`#print axioms`) | `{len(expected)}` |",
        f"| Declaracoes auditadas | `{len(expected) - len(missing)}/{len(expected)}` |",
        f"| Axiomas permitidos | `{', '.join(sorted(ALLOWED_AXIOMS))}` |",
        f"| Axiomas fora da whitelist | `{len(forbidden)}` |",
        f"| Avisos `declaration uses 'sorry'` | `{'SIM' if has_sorry_warn else 'NAO'}` |",
        f"| Total de warnings no log | `{warning_count}` |",
    ]
    summary = "\n".join(summary_lines) + "\n"
    print(summary)

    gh_summary = os.environ.get("GITHUB_STEP_SUMMARY")
    if gh_summary:
        with open(gh_summary, "a", encoding="utf-8") as f:
            f.write(summary)

    if missing:
        print("ERRO: declaracoes ausentes no log:", ", ".join(missing), file=sys.stderr)
        return 1
    if forbidden:
        for decl, bad in forbidden.items():
            print(f"ERRO: {decl} usa axiomas nao permitidos: {bad}", file=sys.stderr)
        return 1
    if has_sorry_warn:
        print("ERRO: detectado aviso de uso de 'sorry' no log.", file=sys.stderr)
        return 1

    print(f"OK: {len(expected)}/{len(expected)} declaracoes verificadas apenas com axiomas padrao.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
