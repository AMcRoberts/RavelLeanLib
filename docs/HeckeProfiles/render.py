from pathlib import Path
import typst
p=Path(__file__).parent.parent/'HeckeProfiles.typ'
try:
    typst.compile(str(p),output=str(p.with_suffix('.pdf')))
except typst.TypstError as e:
    print(e.diagnostic)
    raise SystemExit(1)
