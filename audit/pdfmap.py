"""Complete missing PDF Unicode maps without changing the printed formulas.

Use only the embedded CFF encodings. FandolSong's six CIDs are checked
against the credit line in the bundled font. Neither the page content
streams nor any font program are rewritten.
"""
from io import BytesIO
import re
import unicodedata

import pymupdf
from fontTools.agl import toUnicode
from fontTools.cffLib import CFFFontSet


# Computer Modern uses a separate vertical stroke followed by a right arrow
# for the mapsto sign. Extended delimiters are stored in parts.
SPECIAL = {
    "similarequal": "≃", "Rfractur": "ℜ", "I": "ℐ", "O": "𝒪",
    "openbullet": "∘", "negationslash": "\u0338", "mapsto": "|",
    "angbracketleft": "⟨", "angbracketright": "⟩", "bardbl": "∥",
    "floorleft": "⌊", "floorright": "⌋", "ceilingleft": "⌈", "ceilingright": "⌉",
    "parenlefttp": "⎛", "parenleftex": "⎜", "parenleftbt": "⎝",
    "parenrighttp": "⎞", "parenrightex": "⎟", "parenrightbt": "⎠",
    "bracelefttp": "⎧", "braceleftmid": "⎨", "braceleftbt": "⎩",
    "bracerighttp": "⎫", "bracerightmid": "⎬", "bracerightbt": "⎭",
    "braceex": "⎪", "tildewide": "\u0303", "tildewider": "\u0303",
    "tildewidest": "\u0303", "summation": "∑", "product": "∏",
    "integral": "∫", "uniondisplay": "⋃", "uniontext": "⋃",
    "logicalanddisplay": "⋀", "logicalandtext": "⋀",
}
FANDOL = {4270: "由", 4304: "与", 4162: "一", 3087: "起", 3739: "完", 1262: "成"}


def valid(c):
    return len(c) == 1 and unicodedata.category(c) not in ("Co", "Cc", "Cn") and c != "�"


def glyph(name):
    short = re.sub(r"(?:[Bb]igg?|text|display)$", "", name)
    c = SPECIAL.get(name, SPECIAL.get(short, toUnicode(short)))
    if not valid(c):
        raise ValueError(f"Check glyph {name}")
    return c


def encoding(doc, i):
    full, _, kind, data = doc.extract_font(i)
    name = full.split("+")[-1]
    fonts = CFFFontSet()
    fonts.decompile(BytesIO(data), None)
    top = fonts[fonts.fontNames[0]]
    if kind == "Type0" and name == "FandolSong-Regular-Identity-H":
        slots = {int(s[3:]) for s in top.charset if s.startswith("cid")}
        assert slots == set(FANDOL)
        assert doc.xref_get_key(i, "Encoding")[1] == "/Identity-H"
        return 4, FANDOL
    assert kind == "Type1" and name.startswith(("CMSY", "CMEX")), name
    assert isinstance(top.Encoding, list)
    assert doc.xref_get_key(i, "Encoding")[0] == "null"
    return 2, {k: glyph(s) for k, s in enumerate(top.Encoding) if s != ".notdef"}


def cmap(i, width, mapping):
    assert 0 < len(mapping) <= 100
    entries = "\n".join(f"<{k:0{width}X}> <{c.encode('utf-16-be').hex().upper()}>"
                        for k, c in sorted(mapping.items()))
    return f"""/CIDInit /ProcSet findresource begin
12 dict begin
begincmap
/CMapName /SquareMap{i} def
/CMapType 2 def
/CIDSystemInfo << /Registry (Adobe) /Ordering (UCS) /Supplement 0 >> def
1 begincodespacerange
<{'0'*width}> <{'F'*width}>
endcodespacerange
{len(mapping)} beginbfchar
{entries}
endbfchar
endcmap
CMapName currentdict /CMap defineresource pop
end
end
""".encode("ascii")


def add_maps(source, target):
    if source.resolve() == target.resolve():
        raise ValueError("Choose a separate PDF for the mapped result")
    with pymupdf.open(source) as doc:
        fonts = sorted({f[0] for page in doc for f in page.get_fonts()})
        before = [page.read_contents() for page in doc]
        count = 0
        for i in fonts:
            if doc.xref_get_key(i, "ToUnicode")[0] != "null":
                continue
            data = cmap(i, *encoding(doc, i))
            key = doc.get_new_xref()
            doc.update_object(key, "<<>>")
            doc.update_stream(key, data, compress=True)
            doc.xref_set_key(i, "ToUnicode", f"{key} 0 R")
            count += 1
        doc.save(target, no_new_id=True)
    with pymupdf.open(target) as result:
        assert before == [page.read_contents() for page in result]
        for i in fonts:
            assert result.xref_get_key(i, "ToUnicode")[0] == "xref"
    print(f"Completed {count} Unicode maps. All printed page streams unchanged.")


if __name__ == "__main__":
    from argparse import ArgumentParser
    from pathlib import Path
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    parser.add_argument("target", type=Path)
    args = parser.parse_args()
    if not __debug__:
        raise SystemExit("Assertions must be enabled")
    add_maps(args.source, args.target)
