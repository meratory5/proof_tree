"""証明木の字（Latin Modern）を、使う字だけに減らして css/fonts.css に埋め込む。

    python tools/make_fonts.py

元の字は TeX Live 2024 のもの（GUST Font License。fonts/GUST-FONT-LICENSE.TXT）。
css に base64 で埋め込むのは、index.html を file:// で開いたとき、Chrome が別ファイルの
字を読み込まないことがあるため（CORS）。
"""
import base64
import io
import pathlib
import sys

from fontTools import subset
from fontTools.ttLib import TTFont

TL = pathlib.Path(r"C:\texlive\2024\texmf-dist\fonts\opentype\public")
SRC = {
    "regular": TL / "lm" / "lmroman10-regular.otf",
    "italic": TL / "lm" / "lmroman10-italic.otf",
    "math": TL / "lm-math" / "latinmodern-math.otf",
}
ROOT = pathlib.Path(__file__).resolve().parent.parent
OUT = ROOT / "css" / "fonts.css"

ASCII = "".join(chr(c) for c in range(0x20, 0x7F))
MATH = "∧∨→¬⊥⊢↔⋮ΓΔ[](),′'0123456789 "


def subset_b64(path, text):
    font = TTFont(str(path))
    opts = subset.Options()
    opts.layout_features = ["*"]
    opts.name_IDs = ["*"]
    opts.notdef_outline = True
    s = subset.Subsetter(opts)
    s.populate(text=text)
    s.subset(font)
    buf = io.BytesIO()
    font.save(buf)
    return base64.b64encode(buf.getvalue()).decode("ascii"), len(buf.getvalue())


def main():
    rules = []
    for name, style, text in [("regular", "normal", ASCII + "ΓΔ"), ("italic", "italic", ASCII)]:
        b64, n = subset_b64(SRC[name], text)
        rules.append(
            "@font-face { font-family: 'LM Roman'; font-style: %s; "
            "src: url(data:font/otf;base64,%s) format('opentype'); }" % (style, b64))
        print(name, n, "bytes")
    b64, n = subset_b64(SRC["math"], MATH)
    rules.append(
        "@font-face { font-family: 'LM Math'; "
        "src: url(data:font/otf;base64,%s) format('opentype'); }" % b64)
    print("math", n, "bytes")
    OUT.parent.mkdir(exist_ok=True)
    OUT.write_text("/* tools/make_fonts.py が作る。手で直さない */\n" + "\n".join(rules) + "\n", encoding="utf-8")
    print("wrote", OUT, OUT.stat().st_size, "bytes")


if __name__ == "__main__":
    sys.exit(main())
