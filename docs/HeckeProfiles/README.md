# GLₙ Hecke Eigenfunctions Realize Arbitrary Unramified Euler Data

[Paper](../HeckeProfiles.pdf) · [LaTeX PDF](../HeckeProfiles-LaTeX.pdf) · [TeX](../HeckeProfiles.tex) · [Typst](../HeckeProfiles.typ) · [BibTeX](../HeckeProfiles.bib) · [Verifier](verify.py)

The 35-page second edition uses the unchanged [v0.5.0 monolith](https://github.com/AMcRoberts/RavelLeanLib/releases/download/v0.5.0/LanglandsMonolith.lean). Pages 6–9 explain residue descent. Pages 10–18 derive the marked-frame construction and compare the two normalizations. Pages 23–25 derive the short generators and uniform coincidence threshold. Pages 27–31 specify the central representative, level, operator labels and rank criterion.

[Sections.tsv](Sections.tsv) indexes 738 embedded sections. [Declarations.tsv](Declarations.tsv) locates 711 selected declarations. [Axioms.txt](Axioms.txt) records the twelve closing queries from the targeted replay with cached dependencies. The [release record](https://github.com/AMcRoberts/RavelLeanLib/releases/tag/v0.5.0) documents the full verification.

Run the source and example checks from the repository root with the downloaded monolith.

```sh
python3 docs/HeckeProfiles/verify.py /path/to/LanglandsMonolith.lean
```

This regenerates both indexes and checks the fingerprint, transcript and worked examples. It does not invoke Lean. To build either PDF, run pdfLaTeX twice on [the TeX file](../HeckeProfiles.tex) or compile [the Typst source](../HeckeProfiles.typ) with Typst 0.15.2. Use separate output directories since both builds default to the same filename.

## Independent comparator

Page 32 derives the normalization shared with [constantterm/gln](https://math.mit.edu/~drew/gln/). For the optional statement check, pass the [downloaded challenge](https://math.mit.edu/~drew/gln/challenge/Challenge.lean) as the second file argument to the verifier. This checks the statement fingerprint and declaration anchors only.
