"""Check theorem copies, module reachability, release hygiene and the PDF.

--typeset also does a fresh Tectonic build and compares its extracted text
with the distributed copy. This file never changes the source or the PDF.
"""
from argparse import ArgumentParser
from os import environ
from pathlib import Path
from shutil import copyfile
from subprocess import run
from tempfile import TemporaryDirectory
from unicodedata import normalize
import json
import re
import pymupdf
import pypdf
from hashlib import sha256
from pdfmap import add_maps

ROOT=Path(__file__).resolve().parent.parent
PAPER=ROOT/"paper"
CREDIT="由 **Gemini 4 Neon** 与 **GPT-6.3 Astra** 一起完成"


def read(p):
    return p.read_text(encoding="utf8")


def norm(s):
    # Hyphenation may introduce a hyphen at a line break. Never erase signs.
    s = re.sub(r"(?<=[a-zA-Z])-\s*\n(?=[a-zA-Z])", "", s)
    return re.sub(r"\s", "", normalize("NFKC",s).replace("−","-"))


def flatten(s):
    s=s.replace(r"\ge","≥").replace(r"\chi","χ").replace(r"\mathbb{Q}","Q").replace(r"\cdot","·")
    return norm(re.sub(r"[{}$_^]", "", s))


def public(s):
    assert not re.search(r"(?i)(?:(?<![a-z:\[{$])[a-z]:[\\/](?:[^\s\\/{}\]$]+[\\/]|(?:Users|Windows)\b)|\bfile:[/]|[/](?:home|Users)/[^\s/]+/)",s)
    assert not re.search(r"(?i)[\w.+-]+@[\w.-]+\.[a-z]{2,}",s)


def statements():
    md=read(ROOT/"README.md")
    assert md.splitlines().count(CREDIT)==1
    lean=read(ROOT/"D19.lean")
    tex=read(PAPER/"claims.tex")
    main=read(PAPER/"main.tex")
    assert main.count(r"\input{claims}")==1
    assert "Abstract and main theorems" in main
    claims=re.findall(r"^\\claim\{([1-3])\}\{(.+)\}$",tex,re.M)
    assert [i for i,_ in claims]==list("123")
    for i,s in claims:
        assert md.splitlines().count(f"**Theorem {i}.** {s}")==1, i
        assert lean.count("/-- "+s+" -/\ntheorem theorem"+i+" ")==1, i
    print("Three statement texts agree in the source, Lean documentation and README.")
    return claims


def markdown():
    md=read(ROOT/"README.md")
    for url in re.findall(r"\]\(([^)]+)\)",md):
        if not url.startswith("https://"):
            assert (ROOT/url).is_file(), url
    s=re.sub(r"\x60\x60\x60.*?\x60\x60\x60|\x60[^\x60]*\x60","",md,flags=re.S)
    groups=re.findall(r"^\$\$\n(.+?)\n\$\$$",s,re.M|re.S)
    assert len(groups)>=4
    s=re.sub(r"^\$\$\n.+?\n\$\$$","",s,flags=re.M|re.S)
    assert all(line.count("$")%2==0 for line in s.splitlines())
    inline=re.findall(r"\$([^\n$]+)\$",s)
    assert len(inline)*2==s.count("$")
    for f in groups+inline:
        assert f.count("{")==f.count("}") and f.strip()==f and f
    print(f"Local links checked. Math delimiters in {len(groups)} displays and {len(inline)} inline formulas checked.")


def sources():
    modules=[ROOT/"D19.lean",*sorted((ROOT/"D19").glob("*.lean"))]
    paths={".".join(p.relative_to(ROOT).with_suffix("").parts):p for p in modules}
    seen=set()
    todo=["D19"]
    while todo:
        name=todo.pop()
        if name in seen:
            continue
        seen.add(name)
        s=read(paths[name])
        todo.extend(re.findall(r"^import (D19[.\w]*)",s,re.M))
    assert set(paths)==seen, set(paths)-seen
    for p in [*modules,ROOT/"audit"/"Kernel.lean"]:
        assert not re.search(r"\b(?:sorry|admit|axiom|native_decide|sorryAx|unsafe)\b",read(p)),p.name
    pkg=json.loads(read(ROOT/"lake-manifest.json"))["packages"]
    assert all(x["type"]=="git" and re.fullmatch("[a-f0-9]{40}",x["rev"]) for x in pkg)
    for p in [*ROOT.iterdir(),*modules,*PAPER.glob("*.tex"),*(ROOT/"audit").glob("*")]:
        if p.is_file() and (p.suffix in {"",".lean",".tex",".md",".py",".json",".toml",".txt"}):
            public(read(p))
    print(f"All {len(modules)} local modules reachable. No declaration placeholders or custom axioms.")


def check_cover(s,claims):
    baseline = norm(s)
    assert norm(CREDIT.replace("**","")) in baseline
    for i,t in claims:
        # A lexical hyphen can also occur at the end of a line.
        full = flatten(f"Theorem {i}. "+t)
        soft = lambda x: re.sub(r"(?<=[a-zA-Z])-(?=[a-zA-Z])", "", x)
        assert soft(full) in soft(baseline), i


def formal_links(external):
    root="https://github.com/MewBeyond/unit-square-rational-distance/blob/main/"
    tex=read(PAPER/"verification.tex")
    rows=re.findall(r"\\formal\{(D19(?:/\w+)?)\}\{([0-9]+)\}\{([^{}]+)\}",tex)
    assert len(rows)>=30 and len(rows)==tex.count(r"\formal{")
    seen=set()
    for module,number,name in rows:
        path=module+".lean"
        code=read(ROOT/path).splitlines()
        line=int(number)-1
        stack=[]
        for t in code[:line]:
            if m:=re.match(r"^namespace (\S+)",t):
                stack.append(m[1])
            elif m:=re.match(r"^end (\S+)",t):
                if stack and stack[-1]==m[1]:
                    stack.pop()
        namespace=".".join(stack)
        item=re.match(r"^theorem (\S+)",code[line])
        assert item and namespace+"."+item[1]=="D19."+name.replace(r"\_","_"),(path,number,name)
        seen.add(root+path+"#L"+number)
    assert seen=={url for url in external if url.startswith(root)}
    print(f"All {len(seen)} proof links match the named declaration and source line.")


def document(path,claims):
    with pymupdf.open(path) as doc:
        assert not doc.is_repaired and not doc.needs_pass and not doc.metadata["author"]
        assert len(doc.get_toc())>20
        public(str(doc.metadata))
        pages=[]
        views=[]
        other=pypdf.PdfReader(path,strict=True)
        assert len(other.pages)==len(doc)
        check_cover(other.pages[0].extract_text(),claims)
        fonts=set()
        external=set()
        for page in doc:
            s=page.get_text()
            public(s)
            independent=other.pages[page.number].extract_text()
            public(independent)
            assert not re.search(r"[\x00-\x08\x0b\x0c\x0e-\x1f\ue000-\uf8ff\ufffd]",independent)
            assert all(c>=32 and c!=65533 and not 0xe000<=c<=0xf8ff
                       for t in page.get_texttrace() for c,*_ in t["chars"]),page.number+1
            assert "�" not in s and "??" not in s and len(s.strip())>200, page.number+1
            assert all(20<=x0<x1<=page.rect.width-20 and 0<=y0<y1<=page.rect.height
                       for x0,y0,x1,y1,*_ in page.get_text("blocks")),page.number+1
            for link in page.get_links():
                if "uri" in link:
                    assert link["uri"].startswith("https://")
                    external.add(link["uri"])
                else:
                    assert 0<=link["page"]<len(doc)
            fonts.update(f[0] for f in page.get_fonts())
            pages.append(s)
            pix=page.get_pixmap(matrix=pymupdf.Matrix(.65,.65),colorspace=pymupdf.csGRAY)
            assert min(pix.samples)<120
            views.append(sha256(pix.samples).digest())
        assert all(doc.extract_font(n)[-1] for n in fonts)
        assert all(doc.xref_get_key(n,"ToUnicode")[0]=="xref" for n in fonts)
        assert len(external)>=10
        formal_links(external)
        check_cover(pages[0],claims)
        print(f"PDF checked on {len(doc)} pages. {len(fonts)} embedded fonts with Unicode maps, {len(external)} external references.")
        return [norm(s) for s in pages],views


def typeset(claims,distributed):
    with TemporaryDirectory() as tmp:
        tmp=Path(tmp)
        for p in PAPER.glob("*.tex"):
            copyfile(p,tmp/p.name)
        env=dict(environ,SOURCE_DATE_EPOCH="946684800")
        result=run(["tectonic","--keep-logs","--color","never","main.tex"],
                   cwd=tmp,env=env,text=True,capture_output=True,encoding="utf8",errors="replace")
        logpath=tmp/"main.log"
        log=(logpath.read_text(encoding="utf8",errors="replace") if logpath.exists() else "")
        out=result.stdout+result.stderr
        bad=re.findall(r"^.*(?:warning:|error:| warning\b| error\b|Overfull|Underfull|Missing character|^!|Rerun to get).*$",
                       out+"\n"+log,re.M|re.I)
        if result.returncode or bad:
            raise SystemExit(out+"\n"+"\n".join(bad))
        add_maps(tmp/"main.pdf",tmp/"mapped.pdf")
        fresh=document(tmp/"mapped.pdf",claims)
        assert fresh[0]==distributed[0], "PDF text differs from the fresh build"
        assert fresh[1]==distributed[1], "PDF rendering differs from the fresh build"
        print("Fresh Tectonic build clean. Page texts and renderings agree.")


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Assertions must be enabled")
    p=ArgumentParser(description=__doc__)
    p.add_argument("--typeset",action="store_true")
    args=p.parse_args()
    claims=statements()
    markdown()
    sources()
    distributed=document(PAPER/"square.pdf",claims)
    if args.typeset:
        typeset(claims,distributed)
