"""Fail if a Lean block quoted in docs/ is no longer in the Lean files. Blocks marked data-example are not quotes."""
import html
import pathlib
import re
import sys

root = pathlib.Path(__file__).resolve().parent.parent
sources = [p.read_text() for p in [*sorted((root / "VrpLean").glob("*.lean")), root / "VrpLeanTest.lean"]]
count = 0
missing = []
for page in sorted((root / "docs").rglob("*.html")):
    for attrs, body in re.findall(r"<pre([^>]*)><code[^>]*>(.*?)</code></pre>", page.read_text(), re.S):
        if "data-example" in attrs:
            continue
        count += 1
        text = html.unescape(re.sub(r"<[^>]+>", "", body)).strip("\n")
        if not any(text in source for source in sources):
            missing.append(f"{page.relative_to(root)}: {text.splitlines()[0]}")
if not count:
    missing.append("no quoted block found in docs/")
print("\n".join(missing) if missing else f"{count} quoted blocks match")
sys.exit(bool(missing))
