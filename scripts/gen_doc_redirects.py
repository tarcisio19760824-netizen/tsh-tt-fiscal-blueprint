#!/usr/bin/env python3
"Gera blueprint/web/docs/find/index.html redirecionando #doc/<decl> para a linha exata no GitHub."
import html
import json
import re
import sys
from pathlib import Path
from typing import Dict, List, Tuple

REPO_URL = "https://github.com/tarcisio19760824-netizen/tsh-tt-fiscal-blueprint"
DECL_RE = re.compile(
    r"^\s*(?:private\s+|protected\s+)?(?:noncomputable\s+)?"
    r"(?:def|abbrev|theorem|lemma|structure|inductive|class)\s+([A-Za-z0-9_.']+)"
)
NS_RE = re.compile(r"^\s*namespace\s+([A-Za-z0-9_.']+)")
SEC_RE = re.compile(r"^\s*(?:noncomputable\s+)?section(?:\s+([A-Za-z0-9_.']+))?\s*$")
END_RE = re.compile(r"^\s*end(?:\s+([A-Za-z0-9_.']+))?\s*$")


def index_lean_files(root: Path, git_ref: str) -> Dict[str, str]:
    mapping = {}  # type: Dict[str, str]
    for path in sorted((root / "TSHTT").glob("*.lean")):
        if path.name == "Audit.lean":
            continue
        rel = path.relative_to(root).as_posix()
        scopes = []  # type: List[Tuple[str, str]]
        for lineno, line in enumerate(path.read_text(encoding="utf-8").splitlines(), 1):
            m = NS_RE.match(line)
            if m:
                scopes.append(("ns", m.group(1)))
                continue
            m = SEC_RE.match(line)
            if m:
                scopes.append(("sec", m.group(1) or ""))
                continue
            m = END_RE.match(line)
            if m:
                target = m.group(1) or ""
                if scopes and (not target or scopes[-1][1] == target):
                    scopes.pop()
                continue
            m = DECL_RE.match(line)
            if m:
                prefix = ".".join(name for kind, name in scopes if kind == "ns")
                full = "{}.{}".format(prefix, m.group(1)) if prefix else m.group(1)
                mapping[full] = "{}/blob/{}/{}#L{}".format(REPO_URL, git_ref, rel, lineno)
    return mapping


def main() -> int:
    if len(sys.argv) != 4:
        print("Uso: gen_doc_redirects.py <git_ref> <blueprint/lean_decls> <saida/index.html>", file=sys.stderr)
        return 2

    git_ref = sys.argv[1]
    decls_file = Path(sys.argv[2])
    out_file = Path(sys.argv[3])

    required = list(dict.fromkeys(
        ln.strip() for ln in decls_file.read_text(encoding="utf-8").splitlines() if ln.strip()
    ))
    mapping = index_lean_files(Path("."), git_ref)
    missing = [d for d in required if d not in mapping]
    if missing:
        print("ERRO: declaracoes sem linha localizada em TSHTT/*.lean:", ", ".join(missing), file=sys.stderr)
        return 1

    filtered = {d: mapping[d] for d in required}
    rows = "\n".join(
        '<li><a href="{}"><code>{}</code></a></li>'.format(html.escape(url), html.escape(decl))
        for decl, url in sorted(filtered.items())
    )
    page = (
        "<!doctype html>\n"
        '<html lang="pt-BR">\n'
        "<head>\n"
        '  <meta charset="utf-8">\n'
        "  <title>TSHTT Lean 4 Source Index</title>\n"
        "  <script>\n"
        "    const MAP = " + json.dumps(filtered, ensure_ascii=False) + ";\n"
        '    const hash = window.location.hash || "";\n'
        '    if (hash.startsWith("#doc/")) {\n'
        "      const decl = decodeURIComponent(hash.slice(5));\n"
        "      if (MAP[decl]) { window.location.replace(MAP[decl]); }\n"
        "    }\n"
        "  </script>\n"
        "</head>\n"
        "<body>\n"
        "  <h1>TSHTT Lean 4 - Indice de Declaracoes (" + str(len(filtered)) + ")</h1>\n"
        "  <p>Commit: <code>" + html.escape(git_ref) + "</code></p>\n"
        "  <ul>\n"
        "    " + rows + "\n"
        "  </ul>\n"
        "</body>\n"
        "</html>\n"
    )
    out_file.parent.mkdir(parents=True, exist_ok=True)
    out_file.write_bytes(page.encode("utf-8"))
    print("OK: {}/{} links gerados em {}".format(len(filtered), len(required), out_file))
    return 0


if __name__ == "__main__":
    sys.exit(main())
