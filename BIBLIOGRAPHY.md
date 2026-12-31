# Bibliography

This reading guide follows [*GLₙ Hecke Eigenfunctions Realize Arbitrary Unramified Euler Data*](docs/HeckeProfiles.pdf). The numbers match the paper. Literature credits record mathematical provenance. The sole Lean reference for the Ravel proofs is the [v0.5.0 standalone monolith](https://github.com/AMcRoberts/RavelLeanLib/releases/download/v0.5.0/LanglandsMonolith.lean). See the [BibTeX selection](docs/HeckeProfiles.bib) for machine-readable citations.

## Ravel sources

- Ravel Project, various models. [*RavelLeanLib v0.5.0*](https://github.com/AMcRoberts/RavelLeanLib/tree/v0.5.0). The finite-adelic GLₙ statement starts at monolith line 197917 and the geometric GL₄ construction at line 198226.
- Ravel Project, various models. [*Common-matrix S-adic tilings beyond the unit case*](docs/AdelicSadic.pdf). The [adelic extension](Foundations/Substitutions/AdelicSadic.lean) addresses Rust’s question. See also the [common-matrix formalization](Foundations/Substitutions/Dynamics/SAdicCommonMatrix.lean).

## Automorphic forms, Satake parameters and local geometry

- **[1]** Robert P. Langlands. [*Problems in the theory of automorphic forms*](https://publications.ias.edu/sites/default/files/problems-in-the-theory-of-automorphic-forms_rpl_8.pdf). Lectures in Modern Analysis and Applications III, Lecture Notes in Mathematics 170 (1970), 18–61.
- **[2]** James W. Cogdell. [*Lectures on integral representations of L-functions*](https://www.math.columbia.edu/~urban/lect-notes/cogdell.pdf). Lecture notes.
- **[3]** Ichiro Satake. [*Theory of spherical functions on reductive algebraic groups over p-adic fields*](https://doi.org/10.1007/BF02684781). Publications Mathématiques de l'IHÉS 18 (1963), 5–69.
- **[4]** William Casselman. [*The unramified principal series of p-adic groups. I. The spherical function*](https://www.numdam.org/item/CM_1980__40_3_387_0/). Compositio Mathematica 40 (1980), 387–406.
- **[5]** Michel Brion. [*Lectures on the geometry of flag varieties*](https://arxiv.org/abs/math/0410240). arXiv:math/0410240 (2004).

## Abelian surfaces, arithmetic and finite survival

**Boyang Hu** supplied the Galois and Faltings framework that motivated Ravel’s question about reconstructing simultaneous arithmetic readings. The two manuscripts below have different attribution records.

- **[6]** Boyang Hu’s project. [*Modularity of abelian surfaces over ℚ*](https://github.com/Rogerhu12/math-preprints/tree/3499dfb5e19eae8af91900e5fe8e4328da9d177f/abelian-surfaces). 11 December draft (2026). Sections 2 and 5. This edition leaves the byline blank and discloses AI generation. [Hu’s author note](https://hexagonmath.org/users/user_a2cd355a-fb8a-430e-9b60-6fa5c3014a91) identifies the earlier manuscript.
- **[7]** Boyang Hu. [*Abelian surfaces over ℚ and the Clifford–Sen differential*](https://hexagonmath.org/pdf/2612.04892v1). Hexagon 2612.04892v1 (2026).
- **[8]** Gerd Faltings. [*Endlichkeitssätze für abelsche Varietäten über Zahlkörpern*](https://geodesic.mathdoc.fr/item/IM_1983__73_143051/). Inventiones Mathematicae 73 (1983), 349–366. Section 5, Sätze 3 and 4 and Korollar 2.
- **[9]** George Boxer, Frank Calegari, Toby Gee, Vincent Pilloni. [*Abelian surfaces over totally real fields are potentially modular*](https://arxiv.org/abs/1812.09269). arXiv:1812.09269 (2021). Armand Brumer, Kenneth Kramer. [*Paramodular abelian varieties of odd conductor*](https://arxiv.org/abs/1004.4699). arXiv:1004.4699 (2018).
- **[10]** The Stacks Project Authors. [*The Stacks Project*](https://stacks.math.columbia.edu/). Tags [0597](https://stacks.math.columbia.edu/tag/0597), [01ZB](https://stacks.math.columbia.edu/tag/01ZB) and [0C0C](https://stacks.math.columbia.edu/tag/0C0C).
- **[11]** James S. Milne. [*Abelian varieties*](https://jmilne.org/math/articles/1986b.pdf). Arithmetic Geometry (1986), 103–150.
- **[12]** David Gale, Frank M. Stewart. [*Infinite games with perfect information*](https://doi.org/10.1515/9781400881970-014). Contributions to the Theory of Games II (1953), 245–266.

## Arithmetic tensor geometry

Ravel credits OpenAI’s independent work on arithmetic tensor geometry. The project consulted the December preprints for comparison. Its exact identity-minor and integer-pivot proofs use no external ATG theorem. This statement concerns independence of the derivations and makes no priority claim.

- **[13]** OpenAI. [*Arithmetic tensor geometry*](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/README.md). 11 December edition (2026).
- **[14]** OpenAI. [*Simultaneous adelic comparison and arithmetic tensor geometry*](https://github.com/openai/math/tree/main/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026). 14 December edition (2026). Theorem 1.3.

## Pisot theory and the common-matrix extension

**Andrew Best and Yuval Peres** supplied the stationary transposition and lattice-path cancellation argument. **Dan Rust** supplied the common-matrix directive-sequence construction and the subset argument. Ravel extends the latter using integral offsets and matrix completion.

- **[15]** Andrew Best, Yuval Peres. [*The Pisot substitution conjecture via edit exponents*](https://hexagonmath.org/pdf/2612.00557v1). Hexagon 2612.00557v1 (2026). Theorems 1 and 2.
- **[16]** Marcy Barge, Sonja Štimac, R. F. Williams. [*Pure discrete spectrum in substitution tiling spaces*](https://doi.org/10.3934/dcds.2013.33.579). Discrete and Continuous Dynamical Systems 33 (2013), 579–597. Theorem 3.1.
- **[17]** Claude Opus 5.5, directed by **Dan Rust**. *Pure discrete spectrum for every directive sequence of substitutions with a common Pisot matrix*. Unpublished manuscript, 2026. Rust supplied the common-matrix and subset arguments and posed the non-unimodular extension question.

## Formal foundations and the dynamics community

The Lean developers and Mathlib community supply the formal infrastructure. Ravel credits **Marcy Barge**, **Lorenzo Sadun** and their collaborators for formative insights on geometric realization, cohomology and return structure that guided the adelic construction. Minervino and Thuswaldner develop the explicit non-unit adelic representation space.

- **[18]** The mathlib Community. [*The Lean Mathematical Library*](https://doi.org/10.1145/3372885.3373824). Proceedings of the 9th ACM SIGPLAN International Conference on Certified Programs and Proofs (2020), 367–381.
- **[19]** Boris Solomyak. [*Dynamics of self-similar tilings*](https://doi.org/10.1017/S0143385797084988). Ergodic Theory and Dynamical Systems 17 (1997), 695–738. See the [corrections](https://doi.org/10.1017/S014338579917161X).
- **[20]** Shigeki Akiyama, Jeong-Yup Lee. [*Algorithm for determining pure pointedness of self-affine tilings*](https://doi.org/10.1016/j.aim.2010.07.019). Advances in Mathematics 226 (2011), 2855–2883.
- **[21]** Marcy Barge, Jarosław Kwapisz. [*Geometric theory of unimodular Pisot substitutions*](https://doi.org/10.1353/ajm.2006.0037). American Journal of Mathematics 128 (2006), 1219–1282.
- **[22]** Veronica Baker, Marcy Barge, Jarosław Kwapisz. [*Geometric realization and coincidence for reducible non-unimodular Pisot tiling spaces with an application to beta-shifts*](https://doi.org/10.5802/aif.2238). Annales de l'Institut Fourier 56 (2006), 2213–2248.
- **[23]** Marcy Barge, Beverly Diamond, John Hunton, Lorenzo Sadun. [*Cohomology of substitution tiling spaces*](https://doi.org/10.1017/S0143385709000777). Ergodic Theory and Dynamical Systems 30 (2010), 1607–1627.
- **[24]** Marcy Barge, Henk Bruin, Leslie Jones, Lorenzo Sadun. [*Homological Pisot substitutions and exact regularity*](https://doi.org/10.1007/s11856-011-0123-4). Israel Journal of Mathematics 188 (2012), 281–300.
- **[25]** Alex Clark, Lorenzo Sadun. [*When size matters: subshifts and their related tiling spaces*](https://doi.org/10.1017/S0143385702001633). Ergodic Theory and Dynamical Systems 23 (2003), 1043–1057.
- **[26]** Abigail Perryman, Lorenzo Sadun. [*How big is a tiling’s return module?*](https://arxiv.org/abs/2406.07501). arXiv:2406.07501 (2024).
- **[27]** Milton Minervino, Jörg M. Thuswaldner. [*The geometry of non-unit Pisot substitutions*](https://doi.org/10.5802/aif.2884). Annales de l'Institut Fourier 64 (2014), 1373–1417.

## Skew products, toral numeration and spectral cocycles

**Hirotada Anzai** and **Eijun Kin** supplied the skew-product precedent for carrying a cocycle over a base action. **Olivier Carton, Jake Sudbery and Reem Yassawi (CSY)** supplied an early insight for Ravel’s modularity strategy through the group quotient and torus map of their Pisot numeration paper.

- **[28]** Hirotada Anzai. [*Ergodic Skew Product Transformations on the Torus*](https://doi.org/10.18910/11966). Osaka Mathematical Journal 3 (1951), 83–99.
- **[29]** Eijun Kin. [*Skew Products of Dynamical Systems*](https://doi.org/10.1090/S0002-9947-1972-0296252-9). Transactions of the American Mathematical Society 166 (1972), 27–43. Theorems 5.1 and 6.4.
- **[30]** Olivier Carton, Jake Sudbery, Reem Yassawi. [*From some Pisot numerations to topological groups*](https://arxiv.org/abs/2606.30496v2). arXiv:2606.30496v2 (2026). Theorem 1, Proposition 27 and Theorems 34 and 36.
- **[31]** Christiane Frougny, Boris Solomyak. [*Finite Beta-Expansions*](https://doi.org/10.1017/S0143385700007057). Ergodic Theory and Dynamical Systems 12 (1992), 713–723.
- **[32]** Valérie Berthé, Milton Minervino, Wolfgang Steiner, Jörg Thuswaldner. [*The S-adic Pisot conjecture on two letters*](https://doi.org/10.1016/j.topol.2016.01.019). Topology and its Applications 205 (2016), 47–57.
- **[33]** Boris Solomyak, Rodrigo Treviño. [*Spectral cocycle for substitution tilings*](https://doi.org/10.1017/etds.2023.64). Ergodic Theory and Dynamical Systems 44 (2024), 1629–1672.

## Comparator specification

- **[34]** constantterm. [GLₙ comparator statement](https://math.mit.edu/~drew/gln/challenge/Challenge.lean), [revision 2e2c0bfdd88e](https://github.com/constantterm/gln/tree/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474). See Andrew V. Sutherland’s [verification archive](https://math.mit.edu/~drew/gln/). The paper compares the Satake normalization and the objects quantified by the two statements on page 32.
