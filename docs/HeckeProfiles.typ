#set document(title: "GLₙ Hecke Eigenfunctions Realize Arbitrary Unramified Euler Data", author: "Ravel Project", keywords: ("Satake parameters", "finite survival", "abelian surfaces", "Lean 4"))
#let ink = rgb("#192c42")
#let accent = rgb("#006858")
#let pale = rgb("#edf6f3")
#let muted = rgb("#495f71")
#let sans = "DejaVu Sans"
#let mono = "DejaVu Sans Mono"
#let labeltext(it) = text(font: sans, weight: "bold", size: 9pt, tracking: .65pt, fill: accent, it)
#set page(paper: "a4", margin: (top: 23mm, bottom: 23mm, x: 23mm),
  header: context if counter(page).get().first() > 1 {
    text(font:sans,size:9pt,fill:muted)[RAVEL PROJECT #h(1fr) GLₙ HECKE EIGENFUNCTIONS AND EULER DATA]
    v(2pt)
    line(length:100%,stroke:.45pt + muted)
  },
  footer: context [
    #line(length:100%,stroke:.4pt + muted)
    #v(3pt)
    #text(font:sans,size:9pt,fill:muted)[RavelLeanLib  /  v0.5.0 #h(1fr) December 2026   #h(14pt) #counter(page).display("01")]
  ])
#set text(font: "Libertinus Serif", size: 11.7pt, fill: ink, lang: "en")
#set par(leading: .77em, justify: true, spacing: .92em)
#show raw: set text(font:mono,size:.79em,fill:accent)
#show link: set text(fill:accent)
#show heading.where(level:1): set text(size:20pt,weight:"bold")
#show heading.where(level:2): set text(font:sans,size:13pt,weight:"bold",fill:accent)
#let note(body) = block(fill:pale,inset:10pt,width:100%,stroke:(left:2pt+accent),body)
#let src(body) = block(width:100%,above:9pt,below:5pt)[#set par(justify:false,leading:4pt)
  #text(size:10pt,fill:muted)[#labeltext[LEAN] #h(4pt) #body]]
#let part(n,title) = {pagebreak();labeltext(n);v(3pt);heading(level:1,title)}
#let GL = math.op("GL")
#let GSp = math.op("GSp")
#let ord = math.op("ord")
#let rk = math.op("rank")
#let Af = $AA_f$
#let ref = "https://github.com/AMcRoberts/RavelLeanLib/releases/download/v0.5.0/LanglandsMonolith.lean"
#let mon = link(ref)[`LanglandsMonolith.lean`]
#let tag(t) = link("https://stacks.math.columbia.edu/tag/"+t)[#t]
#let tab(..args) = {
  set text(size:10.3pt)
  set par(justify:false)
  table(inset:(x:6pt,y:5pt),stroke:(x,y)=>(bottom:.4pt+rgb("#c2d4d5")),fill:(x,y)=>if y==0 {pale},..args)
}
#labeltext[RAVEL PROJECT    /    PROOF EXPOSITION     05     /     SECOND EDITION]
#v(12pt)
#set par(justify:false)
#text(size:26pt,weight:"bold")[GLₙ Hecke Eigenfunctions Realize#linebreak()Arbitrary Unramified Euler Data]
#v(6pt)
#text(font:sans, size:12.3pt,fill:accent)[Global Hecke data in every rank and Archimedean descent for GSp₄]
#v(12pt)
*Ravel Project  ·  A. McRoberts* #h(1fr) #text(size:10pt)[31 December 2026]
#v(5pt)
#line(length:100%,stroke:.65pt+accent)
#set par(justify:true)
== Abstract
Given monic complex polynomials of degree $n$ with nonzero constant term at all but finitely many primes, we construct a normalized, nowhere-zero Hecke eigenfunction on $GL_n (Af)$. We compute the eigenvalues by counting triangular coset representatives. In degree four, the arithmetic input comes from two point counts. Their reconstruction also gives a section on symplectic frames and an exact descent law for solutions modulo integers.

#note[
  *One input, three constructions.* At a good place $v$, let $N_1>0$ and $N_2$ count points of the chosen model over $bb(F)_q$ and $bb(F)_(q^2)$. They determine a unique quartic of the form
  $ P(X)=X^4-b X^3+m X^2-q b X+q^2, $
  $ P(1)=N_1, quad P(1)P(-1)=N_2. $
  The quartic gives a $GL_4$ profile (§4). Its coefficients give three symplectic Hecke readings (§8). Their scaled integer vector is forced by one further residue refinement (§§6–7).
]

Theorem 1 proves the complete `GLnAutomorphic` predicate of RavelLeanLib. Theorem 2 incorporates the Archimedean component for $GSp_4$ through rational frame descent. The $GL_4$ specialization takes the model and exceptional set from the surface theorem and applies Theorem 1 to the resulting quartic. The comparison on page 32 derives the common unramified eigenvalues in the normalization of the independent comparator challenge [34].

== Guide to the argument
Sections 1–4 prove the arbitrary-rank result. Sections 5–8 explain the arithmetic normalization, the two uses of finite survival and the descent from a marked frame. Section 9 separates polynomial operations from the related results on substitution dynamics, prefix recovery and rank. Throughout, *M* followed by a line number refers to #mon, release v0.5.0, our sole source for Ravel proofs. Bracketed references give mathematical and historical credit.

#part[01    /    STATEMENT][The finite-adelic theorem]
Write $Af$ for the finite adeles of $QQ$. Let $B$ be a finite set of finite places. For each $v in.not B$, put $q_v=abs(k_v)$, where $k_v$ is the residue field. Fix $n>=1$ and give a polynomial
$ P_v (X)=product_(r=0)^(n-1) (X-rho_(v,r)) in CC[X], quad P_v (0)!=0. $
Only monicity, degree and the condition at zero are required. No ordering of roots is part of the input. In particular, the definition imposes no compatibility equation between two different places.

Let $K=product_v GL_n (ZZ_v)$. At $v$ let $t_(v,j)$ have $j$ uniformizers followed by $n-j$ ones on its diagonal, and be the identity elsewhere. Write $K t_(v,j) K$ as a disjoint union of cosets $s K$. The operator $T_(v,j)$ sums right translates by these representatives, with no averaging.

#note[
  *Theorem 1 (finite-adelic realization).* There is a right-$K$-invariant function $Phi: GL_n (Af) -> CC$ with $Phi(1)=1$ and $Phi(g)!=0$ for every $g$. For every $v in.not B$ and $0<=j<=n$,
  $ (T_(v,j) Phi)(g)=q_v^(-binom(j,2))(-1)^j [X^(n-j)]P_v (X) dot Phi(g). $
  The same function satisfies scalar equivariance with the character given in §4. Its shifted local parameters factor $P_v$ exactly. The tables of finite-length Hecke words satisfy `CompleteSurvival` (§7) and have a unique compatible thread.
]
#src[M 197636–197669 · `LocalPolyFamily`, `glTarget`, `glPlaceParams_good`. #linebreak()M 197917–197942 · `unconditional_gln_langlands`. The Lean statement also includes rank zero by the empty product convention.]

== The meaning of “global”
At M 197917 the conclusion is written out in full. Its clauses agree term for term with `GLnAutomorphic` at M 198075. One function serves all places. Its domain `FiniteGL` is $GL_n (Af)$ by M 197369. For the rational quotient of the full adelic group, the real and finite actions must also agree under rational translation [1, 2].

For example, in rank one take $P_p=X-2$ at a single prime $p$ and $P_v=X-1$ elsewhere. The finite profile takes the value $2$ on the finite diagonal image of $p$, since the other components are units. Left rational invariance on the finite group alone would give $1$. This illustrates exactly why passing to a rational quotient is a separate mathematical assertion.

== What is unique
The polynomial determines the eigenvalues without choosing any root order. The compatible thread of tables is unique as well. The statement does not assert uniqueness of the function $Phi$ or of a representation in an automorphic spectrum. We will see a concrete reason for the first distinction in §2.

#part[02    /    LOCAL STRUCTURE][A triangular character gives a Hecke eigenvector]
Fix a nonarchimedean place and suppress $v$. Write $F$ for its field, $O$ for the valuation ring, $pi$ for a uniformizer, and normalize $ord(pi)=1$. Put $G=GL_n (F)$, $K_0=GL_n (O)$ and let $B_0$ be upper triangular. The group $K_0$ is specified by integrality of both a matrix and its inverse.

== 2.1  The pivot operation
The local Iwasawa decomposition gives $G=B_0 K_0$. Here is the induction used in the formalization. In the last row of $g$ choose a nonzero entry with maximal absolute value. A column permutation places it last. Every other last-row entry divided by this pivot belongs to $O$. Integral column shears, with integral inverses, clear the other entries. The remaining upper-left block is invertible by the determinant formula for a block triangular matrix. Apply the induction hypothesis there and extend its compact factor by the identity. The empty matrix starts the induction.

#src[M 165715–165822, 166011–166191 · `glK`, `glB`, `glLastRowClear`, `iwasawaGL`.]

== 2.2  Why one evaluation suffices
For nonzero $alpha_0,...,alpha_(n-1)$ define
$ chi_alpha (b)=product_(r=0)^(n-1) alpha_r^(ord(b_(r r))), quad phi_alpha (b k)=chi_alpha (b). $
The diagonal of an upper triangular product multiplies entrywise. Every diagonal entry in $B_0 inter K_0$ is a unit, so the two decompositions of a matrix give the same answer. Thus $phi_alpha$ is normalized, nowhere zero and right invariant under $K_0$. It transforms by $chi_alpha$ on the left under $B_0$.

Let $R$ represent the cosets $s K_0$ in $K_0 t K_0$. For $g=b k$, left multiplication by $k$ permutes these cosets. The finite sum obeys
$ sum_(s in R) phi_alpha (g s)
 = chi_alpha (b) sum_(s in R) phi_alpha (s)
 = phi_alpha (g) sum_(s in R) phi_alpha (s). $
Hence the eigenvalue is the sum at the identity. This is the spherical vector calculation in the unramified principal series [3, 4]. The character above fixes the normalization without a half-modulus twist. A permutation of the shifted roots can change the vector, although it preserves every eigenvalue below.

#src[M 164653–164700, 166192–166226 · `phiGL_eq_of_decomp`, `phiGL_B_mul`, `phiGL_hecke_eigen`. #linebreak()M 166310–166363 · `iwasawa_hecke_sum_of_reps`, shared with the symplectic calculation.]

== 2.3  A check in rank two
Let $P=(X-r)(X-s)$ with $r!=s$. The two choices $(r/q,s)$ and $(s/q,r)$ yield respective values $r/q$ and $s/q$ at the diagonal matrix with entries $pi,1$. Both give the same sum of translates $r+s$ at the identity. A spherical vector remembers the chosen inducing character, whereas its eigenvalue records a symmetric polynomial.

#part[03    /    THE LOCAL COUNT][Where the power of the residue size comes from]
Set $t_j="diag"(pi,...,pi,1,...,1)$ with $j$ entries equal to $pi$. For a $j$-element subset $I$ of $\{0,...,n-1\}$, let $D_I$ put $pi$ on the diagonal positions in $I$ and $1$ elsewhere. The allowed free positions are
$ U(I)=\{(r,s) : r<s, r in I, s in.not I\}. $
Choose one lift to $O$ of each residue field element. For $u:U(I) -> k_v$, let $N(u)$ contain the lifted entries in these positions and zeros elsewhere. The representative is $b(I,u)=(1+N(u))D_I$. Since every column index of a free entry lies outside the set of allowed row indices, $N(u)^2=0$.

== 3.1  Why the representatives are exhaustive
*Membership.* The unipotent matrix has integral inverse $1-N(u)$, and $D_I$ is a permutation conjugate of $t_j$. Thus $b(I,u)$ belongs to the required double coset.

*Uniqueness.* Equality of cosets modulo $K_0$ on the right makes the transition matrix and its inverse integral. Its diagonal entries are the ratios of the two diagonal choices. These are units precisely when the subsets coincide. With $I$ fixed, conjugation by $D_I$ divides each difference of lifted entries by $pi$. Integrality forces agreement of the residues at every free position.

*Existence.* A lattice $L$ represented by the double coset lies between $pi O^n$ and $O^n$. The subspace $L \/ (pi O^n)$ has dimension $n-j$. Its column echelon form, using the last nonzero coordinate as pivot, has pivot rows $I^c$ and exactly the slots $U(I)$ [5]. Taking its full inverse image gives the asserted lattice. The Lean proof carries this elimination out over the valuation ring. It triangularizes, normalizes the diagonal, recursively chooses residues and verifies integrality of the change of basis.

#src[M 168523–169323 · `glHecke`, `UpperSlot`, `hnfRep_mem`, `hnfRep_inj`, `hnfRep_surj`.]

== 3.2  The exponent
Each selected row $r$ has $n-1-r$ later columns, of which selected pairs account for $binom(j,2)$ in total. Thus
$ abs(U(I))=sum_(r in I) (n-1-r)-binom(j,2). $
All $q^abs(U(I))$ representatives for $I$ have character value $product_(r in I) alpha_r$. This count produces the normalization in Theorem 1.

#note[
*Check in rank four.* For $j=2$ the index sets in lexicographic order are $01,02,03,12,13,23$, writing $02$ for the set $\{0,2\}$. The free slot counts are $4,3,2,2,1,0$. Thus the coset count is $q^4+q^3+2q^2+q+1$. At $q=2$ these are the 35 two-dimensional subspaces of a four-dimensional vector space over $bb(F)_2$.
]
#part[04    /    ASSEMBLY][From local sums to one global profile]
Summing the characters in §3 gives the elementary symmetric polynomial $e_j$ in the shifted parameters,
$ lambda_j=sum_(abs(I)=j) q^abs(U(I)) product_(r in I) alpha_r
 = q^(-binom(j,2)) e_j (q^(n-1) alpha_0,...,alpha_(n-1)). $
Order the roots of $P_v$ with multiplicity, and take $alpha_r=rho_(v,r) / q^(n-1-r)$. All are nonzero. Viète’s identities give Theorem 1’s coefficient formula simultaneously for all $j$. At an exceptional place take every $alpha_r=1$. The local function is constant one. The shifted roots are then $q^(n-1),...,1$, a convention that supplies the product with a factor without specifying bad-place arithmetic.

#src[M 166228–166278, 169324–169599 · `exists_satake_params_gl`, `card_upperSlot_add_choose`, `glHecke_eigen`, `exists_glHecke_eigen_of_poly`.]

== 4.1  A finite product at each argument
Set $Phi(g)=product_v phi_v (g_v)$, using the local functions of §2. The entries of $g$ and $g^(-1)$ are integral outside a finite union of finite sets. Consequently $g_v in K_v$ and $phi_v (g_v)=1$ there. The product has finite multiplicative support at each $g$, so $Phi(1)=1$ and $Phi$ never vanishes. For a finite idele $z$ the scalar law is
$ Phi(z g)=omega(z) Phi(g), quad
 omega(z)=product_v (product_(r=0)^(n-1) alpha_(v,r))^(ord_v (z_v)). $
Only finitely many valuations are nonzero. This is the character evaluated on scalar matrices in the statement.

== 4.2  One local sum, with all other places fixed
Projection onto $v$ identifies $K \/ (K inter t K t^(-1))$ with its local counterpart for $t=t_(v,j)$. The inverse inserts a representative at $v$ and the identity elsewhere. The two maps respect the overlap subgroups. The sheets in Lean are these quotient classes. Away from $v$ the Hecke step lies in the local compact group, so the comparison for a global representative $s$ and its local image $s_v$ is
$ Phi(g s) phi_v (g_v)=Phi(g) phi_v (g_v s_v). $
Sum this equation across the bijection and use §2.2. Cancelling the nonzero local factor proves the global equation. Apply these equations successively to a word of operators and evaluate at the identity. Since $Phi(1)=1$, this gives the product of the eigenvalues. These are exactly the entries of the tables in §7.2.

#src[M 197369–197620 · projection, embedding and `sheetsEquivLocalGL`. #linebreak()M 197688–197887 · `glGlobalProfile`, scalar law and `glGlobalProfile_hecke`.]

*Endpoint checks.* When $j=0$ there is one coset, giving the identity. When $j=n$ there is again one coset, now represented by the central scalar $pi$. Its value $product_r alpha_r=q^(-binom(n,2)) product_r rho_r$ agrees with both the last polynomial coefficient and the scalar law.

#part[05    /    ARITHMETIC INPUT][The reconstruction problem in Hu’s framework]
*Intellectual debt.* Boyang Hu’s work on modularity of abelian surfaces over $QQ$ supplied the framework for Ravel’s reconstruction question [6, 7]. In the Galois approach the rational Tate module supplies a representation. Faltings’s theorems give semisimplicity and identify the commutant through endomorphisms. His isogeny criterion compares varieties [8]. Hu’s earlier project manuscript uses these inputs in §§2 and 5. His signed preprint also addresses local data at bad primes. The background includes the potential modularity theorem of Boxer, Calegari, Gee and Pilloni [9].

The problem of following the same constituent as the coefficient prime varies motivated Ravel’s arithmetic tensor geometry (ATG) approach. Our arithmetic conclusion concerns compatibility under reduction at a fixed residue place and the retention of those readings when new places enter the table. Identifying a single Galois constituent across coefficient primes would require further information.

== 5.1  Where the counts come from
The input is a proper, geometrically integral group object $A$ over $QQ$. The monolith glues an integral atlas and constructs a finite-type model over $ZZ$ whose generic fibre is identified with $A$. A section extends the identity and supplies a point in each fibre. Outside a finite set the fibres are smooth. Two choices of model yield the same counts off a further finite set. See [10] for the finite-presentation and descent results behind this method.

== 5.2  Why opposite evaluations occur
For an abelian surface with good reduction, let $rho_1,...,rho_4$ be the Frobenius roots in characteristic-polynomial order. Reciprocal pairs have product $q$. By the usual point-count formula [11],
$ N_1=product_r (1-rho_r), quad N_2=product_r (1-rho_r^2). $
Each factor in the second product splits as $(1-rho_r)(1+rho_r)$. Since the degree is even, $product_r (1+rho_r)=P(-1)$. This proves the two evaluations on page 1. In other dimensions, $P$ denotes the quartic defined by those evaluations and the prescribed shape. We make no identification with a characteristic polynomial of a different degree.

#src[M 8490–8506, 14221–14230 · `Model`, `count`, `counts`. M 110383–110516, 110817–110850, 193936, 194174, 196221 · construction, smooth places and comparison of models.]

#part[06    /    EXACT ARITHMETIC][Why two counts give three readings]
Eliminating $m$ from the two count equations, then solving for $m$ in the first, gives
$ b=(N_2-N_1^2)/(2(q+1)N_1), quad m=N_1-1-q^2+(q+1)b. $
Our next objective is to determine the eigenvalues of the *three* symplectic operators listed in §8.1. Their triple is
$ (a,b,c)=(q^(-2),b,(m-q-q^(-1))/q). $
The first coordinate is the prescribed value of a central operator. Keeping it as a coordinate makes $m$ linear in the same three variables, even when we change the scale.

== 6.1  A system without denominators
At scale $d$, set $x=d(a,b,c)$. Then $q^2 x_0=d$ and $q x_2+(q^3+q)x_0=d m$. As $x_1=d b$, the two count identities give
$ d m-(q+1)x_1 &= d(N_1-1-q^2), \
  N_1 [d m+(q+1)x_1] &= d[N_2-N_1 (1+q^2)]. $
The second equation retains $N_1$ as a multiplier so it need never be inverted in a residue ring. Substitution gives one integral matrix $D$,
$ underbrace(mat(q^2,0,0; q^3+q,-(q+1),q;N_1 (q^3+q),N_1 (q+1),N_1 q), D)
  vec(x_0,x_1,x_2) = d vec(1,N_1-1-q^2,N_2-N_1 (1+q^2)). $

== 6.2  An integer witness
Write $F=2(q+1)N_1$, $s=q^2 F$ and $Delta=q^3 F$. Expanding along the first row gives $det D=-Delta$. Put $u=N_2-N_1^2$ and $v=F(N_1-1-q^2)+(q+1)u$. Then $u=F b$ and $v=F m$. Multiplying the triple by $s$ gives
$ w=(F,q^2 u,q v-(q^2+1)F) in ZZ^3. $
In particular $w$ solves the displayed system at $d=s$ over every commutative ring by reduction of an integer identity. The rational triple is $w/s$. Keeping these operations in this order is essential at primes dividing $s$.

#src[M 14164–14170, 14234–14348 · `recoverSpin`, `factor`, `scale`, `pivot`, `solved`, `forced`, `point_identities`.]

#part[06    /    DESCENT][One further level fixes the current residue]
== 6.3  The pivot kills every ambiguity
Subtract two solutions at the same scale. The adjugate identity gives $Delta(x-y)=0$ over any commutative ring. For a direct proof, let the coordinate differences be $z,t,u'$ and put $v'=q u'+(q^3+q)z$. Subtraction gives
$ q^2 z=0, quad v'=(q+1)t, quad N_1 (v'+(q+1)t)=0. $
Thus $F t=0$. Multiplying the middle equation by $q^2 F$ kills both $t$ and $z$, leaving $q^3 F u'=0$. All three differences are killed by the same pivot $Delta$. This elimination explains the calculation of `forced` in M 14274.

#note[
  *One-step descent.* Set $M_h=h! Delta^h$. Every solution at scale $s$ modulo $M_(h+1)$ restricts to $w$ modulo $M_h$.
]
Choose an integer representative $x$ of that solution. The pivot calculation gives $M_(h+1) mid Delta (x_j-w_j)$ for each coordinate $j$. Since $M_(h+1)=(h+1)Delta M_h$, cancellation of the positive integer $Delta$ in $ZZ$ gives $M_h mid (x_j-w_j)$. This works even when $D$ is singular in the residue ring.

== 6.4  A residue that fails to lift
Take $q=5$, $N_1=25$ and $N_2=1225$. The integers above are $F=300$, $s=7500$ and $Delta=37500$. They give
$ w=(300,15000,8700), quad w/7500=(1/25,2,29/25). $
At level one the modulus is $37500$. The vector $(0,0,7500)$ is a nonzero homogeneous solution because $5 dot 7500=37500$. Adding this vector to $w$ changes the level-one solution, but no level-two solution projects to the changed value. There is no inverse for $7500$ modulo $37500$. We recover the displayed triple by dividing the known integer vector over $QQ$.

#src[M 14364–14418 · `step_dvd`, `restrict`, `one_step`, `all_levels`. Section 8.4 returns to these same counts.]

#part[07    /    COMPATIBLE HISTORIES][Two distinct uses of finite survival]
For a tower of finite sets $L_h$ with maps $L_(h+1) -> L_h$, a thread selects a member of each level compatibly. Write $pi_(h,r)$ for restriction from $h+r$ to $h$. The stable image at $h$ is
$ S_h=inter.big_(r>=0) "im"(pi_(h,r)). $
These images decrease inside a finite set, so the sequence eventually equals $S_h$. The induced maps $S_(h+1) -> S_h$ are surjective. Indeed, choose a sufficiently late level realizing both stable images and lift there before restricting to $h+1$. This also proves that membership in $S_h$ is exactly extendibility to a thread. When all levels are nonempty, each stable image is nonempty.

The monolith invokes Mathlib’s finite inverse-system and Mittag-Leffler results [10, 18]. It also proves finite-horizon determinacy by backward induction and unique factorization of observations through $S_h$. For determinacy, the classical context is the Gale–Stewart game [12]. These statements are proved separately from the proposition named `SurvivalAxiom`. A unique thread fixes the projection to any prescribed level. Different levels can record different numbers.

== 7.1  Arithmetic levels
Inject the good places into $NN$. At level $h$, include all places with index at most $h$ and take the product of their solution sets modulo their respective $M_h$. Restriction drops newly added places and reduces retained coordinates. The integer witnesses of §6 give a point of every level. One-step descent forces every retained coordinate to equal its witness. Hence the stable image of each population is a singleton even though both the precision and the population vary.

For each fixed place, a compatible family agrees at every active precision with the reduction of $w$ for that place. The moduli distinguish integer vectors. If an integer difference is nonzero, a positive integer larger than its absolute value cannot divide it, yet divides every sufficiently late modulus. Existence of the integral representative comes from the formula for $w$, since a general system of coherent residues need not come from an integer.

== 7.2  Hecke word tables
For the arbitrary-rank theorem, a level-$h$ table assigns a value to each length-$h$ word of pairs $(v,j)$ with $v in.not B$ and $0<=j<=n$. Its defining equation is
$ T_h ((v_a,j_a)_(a<h))=product_(a<h) lambda_(v_a,j_a). $
The empty word has value one. At positive length the table has infinitely many entries, but the set of admissible tables is a singleton by function extensionality. Restriction returns the prescribed table of length $h$. Here uniqueness is immediate from the definition. In §7.1 it took a determinant calculation to prove it.

#src[M 8583–8611, 8804–8861, 8875–8912 · `mittagLeffler`, `unique_but_changing`, `complete_survival`. #linebreak()M 195170–195206 and 197888–197908 · `all_survival` and `allDownGL_survival`.]

#part[08    /    THE GEOMETRIC SPECIALIZATION][A section on symplectic frames]
== 8.1  The statement and conventions
Write $G=GSp_4$ with symplectic form $J=mat(0,-I_2; I_2,0)$ and multiplier $mu$ defined by $g^t J g=mu(g)J$. Let $G_f=G(Af)$ and $K=product_v G(ZZ_v)$. A frame here includes its multiplier coordinate. Specifically, put
$ W_0=vec(italic(i) I_2,I_2), quad
 cal(F)=\{(g W_0, mu(g)) : g in G(RR)\}. $
Here and below a stacked pair denotes a four-by-two matrix and $italic(i)^2=-1$. Write $z=(W,tau)$ for an element of $cal(F)$. A rational $gamma in G(QQ)$ acts by $gamma z=(gamma W, mu(gamma) tau)$, with finite component $gamma_f$. A frame change $(W,tau) mapsto (W D,tau u)$ is considered whenever the new pair belongs to $cal(F)$. Both frames have rank two, so $D in GL_2 (CC)$.

Choose $x,y in RR$ with $1,x,y$ linearly independent over $QQ$. Put $R=mat(x,y;y,0)$, $Z=R+italic(i) I_2$ and $W_*=vec(Z,I_2)$. Then $z_*=(W_*,1)$ is the image of the real symplectic shear with block rows $(I_2,R)$ and $(0,I_2)$.

#note[
*Theorem 2 (marked section).* For the surface data of §5 there is a function $f:cal(F) times G_f -> CC$ satisfying the following four laws at every applicable argument, with $b_f in G_f$ and $k in K$.
$ f(gamma z,gamma_f b_f) &= f(z,b_f), \
  f(z,b_f k) &= f(z,b_f), \
  f((W D,tau u),b_f) &= u^3/(det(D)^2) f(z,b_f), \
  sum_(s in R_(v,j)) f(z,b_f s) &= lambda_(v,j) f(z,b_f). $
At the mark $f(z_*,b_f)=h(b_f)$ for the finite profile constructed below. Thus $f(z_*,1)=1$.
]
At each good $v$, $R_(v,j)$ represents the cosets $s K$ of the double coset of the indicated diagonal element at $v$, with identity elsewhere. Each representative is counted once.
#tab(columns:(.6fr,2.5fr,1.3fr),[*Index*],[*Diagonal entries at the place*],[*Eigenvalue*],
[$0$],[$(pi,pi,pi,pi)$],[$a=q^(-2)$],
[$1$],[$(1,1,pi,pi)$],[$b$],
[$2$],[$(1,pi,pi^2,pi)$],[$c=(m-q-q^(-1))/q$])
#src[M 10303–10305, 10442–10471, 15140, 161471–161502, 161628–161650, 166364–166369, 162016, 162099–162104 and 197229–197270. The full marked identity follows from `at_origin` and `marked_extension`.]

#part[08    /    LOCAL COMPUTATION][Counting the middle sheets]
== 8.1a  The finite profile
For a local triangular symplectic representative write
$ B(A,S,nu)=mat(A,A S;0,nu A^(-t)), quad
 A=mat(d_1,u;0,d_2), quad S=S^t. $
Its character is $alpha_1^(ord(d_1)) alpha_2^(ord(d_2)) beta^(ord(nu))$. As in §2, the Iwasawa decomposition gives a right-invariant function with that character on the left. The three sums at the identity determine its eigenvalues everywhere. In the tables below $e_r=ord(d_r)$.

For operator zero the sole representative is scalar. It contributes $alpha_1 alpha_2 beta^2$. For operator one, $nu=pi$ and the four exponent pairs $(0,0),(0,1),(1,0),(1,1)$ have multiplicities $1,q,q^2,q^3$. This gives the sum $beta+q alpha_2 beta+q^2 alpha_1 beta+q^3 alpha_1 alpha_2 beta$.

For operator two put $nu=pi^2$ and write $k$ for the residue field. The last two rows below account for the entire central correction.
#tab(columns:(1fr,1.4fr,1fr,1.9fr),[*Exponents*],[*Parameters*],[*Sheets*],[*Value per sheet*],
[$(0,1)$],[one choice],[$1$],[$alpha_2 beta^2$],
[$(1,0)$],[$k$],[$q$],[$alpha_1 beta^2$],
[$(1,2)$],[$k^3$],[$q^3$],[$alpha_1 alpha_2^2 beta^2$],
[$(2,1)$],[$k^4$],[$q^4$],[$alpha_1^2 alpha_2 beta^2$],
[$(1,1)$],[$k^times$],[$q-1$],[$alpha_1 alpha_2 beta^2$],
[$(1,1)$],[$k^times times k$],[$q(q-1)$],[$alpha_1 alpha_2 beta^2$])
For $(1,1)$ take $A=pi I_2$. The reduction of $pi S$ is a nonzero symmetric matrix of rank one. Its determinant vanishes. If its first diagonal entry is zero, the off-diagonal entry is zero too, leaving $q-1$ possible last entries. Otherwise the matrix has the form
$ mat(x,y;y,y^2/x), quad x in k^times, quad y in k. $
These are disjoint cases, including in characteristic two. Their sum contributes $(q-1+q(q-1))alpha_1 alpha_2 beta^2=(q^2-1)/q^2$ after imposing the central value.
#src[M 165361, 165629, 166387–166458, 167049–167059, 167440–167452, 167535–167561 and 168461–168496. In particular see `T2Idx` and `t2Rep`.]

#part[08    /    REPRESENTATIVES][Why these sheets occur exactly once]
For a direct check fix lifts of $k$ to the valuation ring $O$. Write $[r]$ for a chosen lift, and let $L$ denote a two-digit lift $[l_0]+pi[l_1]$. A triple in the last column denotes the entries $(S_(11),S_(12),S_(22))$ of the symmetric matrix. The diagonal of $A$ is $(pi^(e_1),pi^(e_2))$. All single-digit parameters vary independently.

#tab(columns:(.72fr,.95fr,.75fr,2.35fr),[*Operator*],[*Exponents*],[$u$],[*Symmetric entries*],
[$1$],[$(0,0)$],[$0$],[$(0,0,0)$],
[$1$],[$(0,1)$],[$0$],[$(0,0,[r]\/pi)$],
[$1$],[$(1,0)$],[$[s]$],[$([r]\/pi,0,0)$],
[$1$],[$(1,1)$],[$0$],[$([r],[s],[t])\/pi$],
[$2$],[$(0,1)$],[$0$],[$(0,0,0)$],
[$2$],[$(1,0)$],[$[s]$],[$(0,0,0)$],
[$2$],[$(1,2)$],[$0$],[$(0,[r]\/pi,L\/pi^2)$],
[$2$],[$(2,1)$],[$pi [s]$],[$(L\/pi^2,[r]\/pi,0)$],
[$2$],[$(1,1)$],[$0$],[lift the rank-one matrix of §8.1a, then divide by $pi$])

*Distinctness.* In the quotient of two representatives the top-left block must be in $GL_2 (O)$. Comparing its diagonal and then its upper entry forces first the same exponents and then the same $u$. The remaining condition is $S'-S in M_2 (O)$, which identifies every residue digit.

*Exhaustion.* Let $Lambda=O^4$ with the standard unimodular alternating form. An operator-one lattice is the inverse image of a Lagrangian plane modulo $pi$. A count of ordered isotropic bases divided by the number of bases of a plane gives
$ ((q^4-1)(q^3-q))/((q^2-1)(q^2-q))=(q+1)(q^2+1). $
The table has this many distinct representatives. Each has integral entries, multiplier $pi$ and rank two modulo $pi$. To check exhaustion directly, the image lattice contains $pi Lambda$ since the symplectic inverse formula makes $pi$ times the inverse integral. Its reduction is isotropic by the multiplier equation, hence Lagrangian. A basis of this plane extends to a symplectic basis of the ambient space. Lift the basis to $O$ by pairing off primitive vectors with unit pairing and taking orthogonal complements. This realizes the lattice as a translate of the standard one. Two representatives giving the same lattice differ on the right by an integral automorphism with unit multiplier, hence by a member of $K_v$.

#src[M 166387–166445, 167049–167059, 167535–167561, 167732–167805, 167869 and 168382. The monolith checks membership, injectivity and surjectivity by valuation-ring operations.]

#part[08    /    ROOT PAIRING][The second lattice count and the three eigenvalues]
Let $L'$ be the image of $Lambda$ under an operator-two representative. Reduction gives a line $ell$ in $k^4$. Every nonzero vector on a line is isotropic for an alternating form. If $v$ lifts a generator and belongs to $L'$, the lattice is
$ L'=O v + pi \{w in Lambda : w mod pi in ell^perp\}. $
Indeed $L'$ contains $pi^2 Lambda$ by the inverse formula for a similitude. Its image modulo $pi$ has dimension one, and its index is $q^4$ by the determinant. The elements in $L' inter pi Lambda$ therefore give a three-dimensional subspace modulo $pi^2 Lambda$ after division by $pi$. Pairing with $v$ places that subspace in $ell^perp$, proving equality.

Conversely any primitive $v$ extends to a symplectic basis over $O$. Choose a partner pairing to one and split off their unimodular plane, then choose a symplectic basis of the complement. In that basis the displayed lattice has elementary exponents $0,1,2,1$ in paired order. With the generator of $ell$ fixed, replacing $v$ by $v+pi w$ changes the lattice precisely by the class of $w$ in $k^4\/ell^perp$. Thus each of the $q^3+q^2+q+1$ lines admits $q$ choices. The table gives integral matrices of rank one modulo $pi$ with multiplier $pi^2$. For example in class $(2,1)$ the first two columns vanish modulo $pi$. The last lower-block column vanishes as well, and the other lower-block column starts with a one. The symmetric entries make the last upper-block column zero modulo $pi$. In class $(1,1)$ only the rank-one symmetric block remains. The count $q^4+q^3+q^2+q$ exhausts the cosets.

== Choosing the parameters
Solve $t_1+t_2=b$ and $t_1 t_2=m-2q$. Take $r_1,r_4$ to have sum $t_1$ and product $q$, and $r_2,r_3$ to have sum $t_2$ and product $q$. The two monic quadratics multiply to $P$. Choose
$ beta=r_1, quad alpha_2=r_2/(q r_1), quad alpha_1=r_3/(q^2 r_1). $
Their central product is $q^(-2)$. The four terms of operator one are the four roots in order. The first four weighted terms of operator two are $r_1 r_2/q,r_1 r_3/q,r_2 r_4/q,r_3 r_4/q$. Adding the last two families gives
$ t_1 t_2/q+(q^2-1)/q^2 = (m-q-q^(-1))/q=c. $
At excluded places use $(1,1,q^(-1))$. The resulting finite product $h$ is nowhere zero. The one-place comparison of §4 applies to these symplectic sheets as well. For a rational scalar $r!=0$, the product of its local weights $q_v^(-2 ord_v (r))$ is $r^(-2)$. Hence $h(r b_f)=r^(-2)h(b_f)$.

#src[M 165645–165700, 196874, 196928–196950, 196983–197095 · `exists_satake_params`, `placeParams_central`, `globalProfile_centralLaw`, `globalProfile_finiteProfile`.]

#part[08    /    MARKED-FRAME DESCENT][The only ambiguity at the mark is scalar]
== 8.2  The rational stabilizer
Fix $z_*=(W_*,1)$ as in §8.1. The independent pair exists by choosing $x$ irrational and $y$ outside the countable rational span of $1,x$. The relevant stabilizer preserves the column plane, allowing a basis change. Thus consider
$ gamma W_*= W_* P, quad
  gamma=mat(A,B;C,D) in G(QQ), quad P in GL_2 (CC). $
The bottom block says $P=C Z+D$ and the top block gives
$ A Z+B=Z(C Z+D). $
Expanding $Z=R+italic(i) I_2$ and comparing imaginary parts gives $A-D=C R+R C$. With indices $1,2$, three entries are
$ A_(11)-D_(11)&=2 C_(11)x+(C_(12)+C_(21))y, \
  A_(12)-D_(12)&= C_(12)x+(C_(11)+C_(22))y, \
  A_(21)-D_(21)&= C_(21)x+(C_(11)+C_(22))y. $
Every coefficient and every left side is rational. Independence of $1,x,y$ kills $C_(11),C_(12),C_(21)$ and $C_(11)+C_(22)$. Thus $C=0$ and the full imaginary equation gives $D=A$.

The real equation reduces to $B=R A-A R$. Its off-diagonal entries are
$ B_(12)&= A_(12)x+(A_(22)-A_(11))y, \
  -B_(21)&= A_(21)x+(A_(22)-A_(11))y. $
Independence again gives $A_(12)=A_(21)=0$ and $A_(11)=A_(22)$. Consequently $A=D=r I_2$, $B=C=0$ and $P=r I_2$ for some $r in QQ^times$. The similitude equation gives $mu(gamma)=r^2$.

#note[
*Why this is the right stabilizer.* The mark need not distinguish every presentation. It must distinguish them up to transformations whose effects the finite profile cancels. Here the remaining freedom is exactly a rational scalar, and §8.1 has fixed its character.
]
#src[M 15140, 161471–161566, 161618–161644, 161693–161714 · `upperPlane`, `IndependentPair`, `lower_zero`, `blocks_scalar`, `scalar_multiplier`, `rigid`, `CentralLaw`.]

#part[08    /    PRESENTATIONS][The two factors cancel, including the inverse]
A presentation of $z=(W,tau)$ from the mark is a pair $(gamma,D)$ with $W=gamma W_* D$. Here $gamma in G(QQ)$ and $D in GL_2 (CC)$. The scalar $tau$ is part of the target frame. Define the transported value by
$ f(z,b_f) = (tau/mu(gamma))^3/(det(D)^2) h(gamma_f^(-1) b_f). $ <transport>
To see the inverse, first undo the rational change at the finite argument. The simultaneous rational action restores it to $b_f$. What remains at infinity is the basis change $D$ and the multiplier change $tau/mu(gamma)$.

== Comparing two choices
If $gamma W_* D = gamma' W_* D'$, then
$ (gamma')^(-1)gamma W_* = W_* D' D^(-1). $
By §8.2 the relative matrix is $r I_4$, so $D'=r D$, $gamma=gamma' r I_4$ and $mu(gamma)=r^2 mu(gamma')$. If $b'=(gamma'_f)^(-1)b_f$, the finite argument in the first choice is $r^(-1)b'$. The central law gives $h(r^(-1)b')=r^2 h(b')$. Thus
$ (tau/mu(gamma))^3/(det(D)^2) h(gamma_f^(-1)b_f)
 &= r^(-6) r^2 (tau/mu(gamma'))^3/(det(D)^2) h(b') \
 &= (tau/mu(gamma'))^3/(det(D')^2) h(b'). $
The last equality uses $det(r D)=r^2 det D$. This proves consistency on the entire marked orbit.

#note[
*An explicit presentation change.* Present the mark itself by $(I_4,I_2)$ and $(2 I_4, I_2/2)$. The second weight is $(1/4)^3/(1/4)^2=1/4$. Its finite factor is $h(b_f \/ 2)=4h(b_f)$. Both presentations therefore return $h(b_f)$ for every finite argument, including the identity.
]
#src[M 161749–161793 · `compare_lifts`, `Lift.eval`, `Lift.independent`. M 161887–161914 and 162009–162022 · `consistent_mark` and `at_origin`. The scalar example uses the rational element $2$ at all finite places.]

#part[08    /    TRANSPORT][One source works for every right translate]
== Extending over other orbits
A presentation from $u=(W_u,tau_u)$ to $z$ satisfies $W=gamma W_u D$. Presentations compose and reverse, so they define equivalence classes. Select one source $u$ per class and prefer the mark on its class. A source profile $h_u$ uses the convention that the value at $u$ is $tau_u^3 h_u (b_f)$. The formula on the previous page therefore applies verbatim with $h_u$ in place of $h$.

For every stabilizing pair $(eta,L)$ with $eta W_u=W_u L$, consistency asks for
$ h_u (eta_f b)=det(L)^2/mu(eta)^3 h_u (b). $
Indeed, compare the identity presentation of $u$ and $(eta,L^(-1))$ at $eta_f b$. Conversely any two presentations differ by just such a pair, so substitution in the transport formula gives equality. On the marked orbit this condition is exactly the scalar law proved above.

Let $V$ be the span of all $b mapsto h(a b)$ for $a in G_f$. Choose $h_u=h$ whenever consistent, otherwise a nonzero consistent element of $V$ if there is one. Zero is always consistent and is allowed on the remaining classes, because the required equations are homogeneous and the marked class already guarantees a nonzero value.

== Verification of the four laws
A rational shift by $delta$ replaces $gamma$ by $delta gamma$, $tau$ by $mu(delta)tau$ and $b_f$ by $delta_f b_f$. Both factors in the formula are unchanged. A basis change by $E$ and multiplier change by $v$ replace $D$ by $D E$ and $tau$ by $tau v$, giving the weight $v^3/det(E)^2$.

Right translation commutes with the left translations generating $V$. For example $sum_s h(a(b s))=sum_s h((a b)s)=lambda h(a b)$. Linearity gives this identity for $h_u$. The level relation follows in the same way. Fix the source and presentation once. With $w=gamma_f^(-1)b_f$ and weight $A=(tau/mu(gamma))^3/det(D)^2$,
$ sum_(s in R_(v,j)) f(z,b_f s)=A sum_(s in R_(v,j)) h_u (w s)
 =A lambda_(v,j) h_u (w)=lambda_(v,j) f(z,b_f). $
Taking one right multiplier in $K$ gives the level law for $f$. This completes the proof of Theorem 2.

#src[M 161808–161946, 161973–162104 · `Presentation`, `source_eq`, `profileAt`, `relation_transport`, `extend_relation`, `extend_change`, `extend_hecke`.]

#part[08    /    THE CYCLIC QUOTIENT][Three nonvanishing statements]
== The profile, the section and the generator
The finite profile $h$ never vanishes since every local character takes values in $CC^times$ and only finitely many factors contribute at each argument. The section $f$ has the more specific guarantee $f(z_*,1)=1$. It may vanish on other frame classes. This guarantee at one point is all that is needed to start the following algebraic construction.

Pull the section back along the frame map to get $F(g,b)=f((g W_0,mu(g)),b)$ on $G_"all"=G(RR) times G_f$. Let $cal(A)=CC[G_"all"]$ be the abstract complex group algebra, acting by finite sums of right translations. Set
$ I_F=\{a in cal(A) : a dot F=0\}. $
This is a left ideal. It is proper since $1 dot F=F!=0$. The cyclic module generated by $F$ is $cal(A)\/I_F$. Choose a maximal proper left ideal $J$ containing $I_F$. Then $cal(A)\/J$ is simple and the class $e$ of $1$ is nonzero. Killing $e$ would kill the entire cyclic module in the quotient.

== Which relations descend?
For each chosen set of coset representatives, the difference between its Hecke sum and the prescribed eigenvalue times the identity belongs to $I_F$. Thus it acts by zero on $e$. The same argument gives invariance under the finite level and the prescribed character under the archimedean stabilizer of the reference plane. The monolith packages these properties in `realizes`. It also proves the central transformation of the adelic function by the norm of the similitude multiplier.

#note[
*What evaluation proves.* Point evaluation witnesses that $F$ is nonzero. A functional on the cyclic module descends to a quotient only if it kills the additional relations in $J$. The proof does not require point evaluation to descend.
]
The construction supplies an algebraic section and a quotient with the displayed relations. Analytic dependence on frames, cuspidality and square integrability require further proofs. Section 9.11 gives the separate rank criterion for analytic sections and identifies its extra input.

#src[M 10066–10103, 10415, 10464–10489, 10601–10624, 10767–10798, 197229–197338 · `Operators`, `simple_quotient`, `sections`, `realizes`, `analyticReadings`, `analyticSections`.]

#part[08    /    CONTINUED][The degree-four map and a worked example]
== 8.3  How the Lean proof passes to the general linear group
The final proof of `unconditional_surface_gl4_lift` extracts the pointed model $M$ and finite exceptional set from the surface theorem. It forms the quartic of §6 at each remaining place. Its leading coefficient is one and its constant term $q^2$ is nonzero. Theorem 1 applies immediately. The conclusion includes both point-count identities for the very same polynomial recovered from the shifted parameters.

The proof term at M 198251–198255 extracts the model and exceptional set. It uses the polynomial attached to these counts. The Archimedean result is a second conclusion about the same input. For $GSp_4$, §8.2 couples the real frame to the finite variable and proves rational invariance. For $GL_4$, the object returned here is the finite profile. The proof term does not transport the real frame between groups.

== 8.4  An arithmetic check with repeated roots
Take $q=5$, $N_1=25$ and $N_2=1225$. These numbers illustrate the algebra without any need to choose an integral model. Section 6 gives
$ b=(1225-625)/(2 dot 6 dot 25)=2, quad m=25-1-25+12=11. $
Hence $P(X)=(X^2-X+5)^2$, with $P(1)=25$ and $P(-1)=49$. The first count times the latter value is $1225$. The two conjugate roots occur twice each. The eigenvalues can be computed before choosing any ordering.
#tab(columns:(.65fr,1.5fr,1.3fr,1.3fr),
  [*Index*],[*Signed coefficient*],[*Divisor*],[*Hecke value*],
  [$0$],[$1$],[$1$],[$1$],
  [$1$],[$2$],[$1$],[$2$],
  [$2$],[$11$],[$5$],[$11/5$],
  [$3$],[$10$],[$125$],[$2/25$],
  [$4$],[$25$],[$15625$],[$1/625$])
The surviving integer witness of §6.4 is $w=(300,15000,8700)$. Over $QQ$ it gives $w/7500=(1/25,2,29/25)$. The change of normalization is explicit,
$ lambda_2 (GL_4) = m/q = c+1+q^(-2) = 29/25+1+1/25 = 11/5. $
Thus the two operators have different eigenvalues while recovering the same middle coefficient $m=11$.

#src[M 198134–198220 · `surfaceEulerPoly`, `surfaceEulerPoly_pointCounts`, `surfacePolyFamily`. #linebreak()M 198226–198255 · `unconditional_surface_gl4_lift`. The numerical example is a paper calculation.]

#part[09    /    OPERATIONS AND PROVENANCE][Polynomial operations and independent ATG work]
The classical spherical-vector calculation underlies §§2–4. Ravel formalizes the representatives and their multiplicities, gives the integral reconstruction of §§6–7 and combines these at the degree-four endpoint. Only §9.1 reuses Theorem 1 to construct new profiles. Sections 9.2–9.7 describe the mathematical lineage, §§9.8–9.9 prove separate results for prefixes and packets, and §§9.10–9.11 explain a rank criterion for an analytic section.

== 9.1  Four operations on local data
At a good place let $R$ and $S$ be the multisets of shifted roots of two input polynomials of degrees $n$ and $m$. Use a common exceptional set, enlarging the original sets if necessary. Each output multiset $U$ specifies $product_(u in U) (X-u)$. Polynomial factorization with multiplicity makes the following formulas independent of the enumerations.
#tab(columns:(1.2fr,2fr,.7fr),
  [*Operation*],[*Output roots with multiplicity*],[*Degree*],
  [Direct sum],[Multiset union of $R$ and $S$],[$n+m$],
  [Tensor product],[$r_i s_j$ for every ordered pair],[$n m$],
  [Dual],[$r_i^(-1)$ for every index],[$n$],
  [Exterior power],[$product_(i in I) r_i$ for $abs(I)=k$],[$binom(n,k)$])
Every output root is nonzero. For $k=0$ there is one empty product with value one. For $k>n$ the polynomial is one and the rank-zero convention in M 197917 applies. Theorem 1 gives the positive-rank profiles. This implements the local polynomial operations suggested by functoriality [1]. It supplies no claim of automorphic transfer between irreducible global representations.
#src[M 197949–198124 · `rootsOf`, the four `LocalPolyFamily` operations, and `gln_isobaric_sum`, `gln_rankin_selberg`, `gln_contragredient`, `gln_exterior_power`.]

== 9.2  Independence and the precise rank statement
*Ravel developed its exact rank and finite-carrier route independently of OpenAI’s arithmetic tensor geometry program.* This is the project’s account of its derivation. Ravel consulted OpenAI’s ATG preprints for comparison, including the two-error bound in Theorem 1.1 of \[13\]. The determinant proof below uses no external ATG comparison theorem. OpenAI’s independent ATG papers [13, 14] study shared indices, local measurements and adelic comparisons. Ravel’s exact cut argument uses a proper ideal and a finite minor.

Suppose $Y=Z+G+E$ over a commutative ring embedded in a field, $G$ has entries in a proper ideal, and $Y$ contains an identity block of size $d$. The corresponding minor of $Z+E$ has determinant congruent to one modulo that ideal. Hence it is nonzero. Rank subadditivity gives $d<=rk(Z)+rk(E)$. The argument assigns rank to the entire discrepancy. Section 6 uses a related determinant principle with a specific nonunit pivot. Its explicit elimination is distinct from an invocation of the general cut lemma.

#src[M 75323–75448 · `PisotSpec.ExactATG.exact_cut_rank`. Hu’s influence on the question is described in §5. Independence here concerns the derivation and carries no priority claim.]

#part[09    /    DYNAMICAL FOUNDATIONS][Where the arithmetic coordinates came from]
== 9.3  The work behind the construction
*Lean and Mathlib.* Ravel builds on the work of the Lean developers and the Mathlib community \[18\]. The monolith imports Mathlib at M 9. Its applications include finite inverse systems (§7), matrices over fields and quotient rings (§6), polynomial splitting (§4) and the scheme constructions in §5. Historical credit below refers to the mathematical ideas that guided Ravel. The source locators identify the related formal statements.

*Tilings and the adelic viewpoint.* Ravel credits *Marcy Barge and Lorenzo Sadun* and their collaborators for early insights that led the project to retain arithmetic coordinates alongside real displacements. Solomyak’s tiling dynamics and the overlap algorithm of Akiyama and Lee provide the spectral background \[19, 20\]. The geometric realization of Barge and Kwapisz, and the non-unimodular work of Baker, Barge and Kwapisz, explain why a torus or solenoid enters the picture \[21, 22\]. Barge, Diamond, Hunton and Sadun study the cohomology of substitution tiling spaces \[23\]. Barge, Bruin, Jones and Sadun connect homological Pisot substitutions to exact regularity \[24\]. Clark and Sadun explain the role of tile lengths, and Perryman and Sadun relate return modules to cohomology \[25, 26\]. Minervino and Thuswaldner give an explicit adelic representation space in the non-unit case \[27\].

*Skew products.* Hirotada Anzai’s torus construction and Eijun Kin’s generalization supplied the lifting principle \[28, 29\]. For a base action $T$, a fibre action $S$ and an additive cocycle $a$, the law
$ a(t+s,x)=a(t,x)+a(s,T_t x) $
makes $(x,y) mapsto (T_t x,S_(a(t,x)) y)$ an action. The fibre records the actual base history. Kin’s Theorems 5.1 and 6.4 address pure point spectrum for ergodic extensions. This is the precedent for retaining transport along successive lifts. See also the spectral cocycle of Solomyak and Treviño \[33\].

*The toral insight for modularity.* Olivier Carton, Jake Sudbery and Reem Yassawi (CSY) \[30\] supplied an early insight for Ravel’s approach to modularity. Their Theorem 1 gives a continuous group epimorphism $ZZ_U -> TT^(d-1)$ for a degree-$d$ Pisot numeration with standard initial conditions that preserves zeros. In the unimodular case it is an isomorphism. Proposition 27 shows why the map descends to the quotient. The closure of zero expansions maps into the lattice. Distinct digit descriptions can therefore have the same arithmetic image. Ravel asked for a comparable passage from many presentations to a well-defined Hecke reading. The comparison of presentations in §8.2 gives the relevant argument. The zero-preservation condition and its relation to finite expansions are discussed in \[30, 31\].

#src[M 39170–39180 · `torusEnd`. M 73946–73986 · `cocycle_add`. M 100384–100457 · `compact_internal`, `dense_diagonal`, `read_act`. M 161887–161914 · `consistent_mark`.]

#part[09    /    PISOT FOUNDATIONS][From a transposition to a lattice obstruction]
== 9.4  Andrew Best and Yuval Peres
*Andrew Best and Yuval Peres* \[15\] give the stationary starting point. Their Theorem 2 compares $sigma^h (a b)$ and $sigma^h (b a)$ as labelled intervals. The words have equal letter counts, so their lattice paths have the same endpoint. Subtracting the paths gives a cycle. Here $lambda$ denotes the expansion factor. Their cancellation argument controls the total length of noncoincident intervals by $O(lambda^((1-epsilon)h))$ for some $epsilon>0$ while total length grows like $lambda^h$. They use the periodic-tiling criterion of Barge, Štimac and Williams \[16\] in proving Theorem 1, pure point spectrum for the irreducible Pisot substitution shift and its tiling flow.

The related Ravel statement records cancellation geometrically. A signed tile chain is *cleared* on an open interval when no tile with nonzero coefficient meets its interior. The predicate `Slow` quantifies over every starting depth and tile and asks for a descendant whose interval is cleared at the corresponding further inflation. The descendant may depend on the starting data. Theorem `every_closed_slow` uses the length-vector and moment hypotheses. The nonsingular Pisot case supplies the moment criterion via `onlyLength_of_det`.

#src[M 119056–119114, 123280–123322 · `Cleared`, `Slow`, `onlyLength_of_det`, `every_closed_slow`. M 124462 and 130120 · trap and physical tiling conclusions.]

== 9.5  The exact displacement calculation
The Best–Peres transposition has a concrete extension in the monolith. For two placed letters with displacement $z=z^+ - z^-$ in the integer lattice, choose words $p_+$ and $p_-$ with count vectors $z^+$ and $z^-$. Compare
$ p_- a p_+ b quad "and" quad p_+ b p_- a. $
They have equal counts. Starting both at the first tile’s position minus $z^-$ places the two marked letters exactly at the desired positions. A family that perpetually separates them would contradict clearing of this closed difference. This is the step that allows integer offsets beyond a realized return witness.

For example, the two words become the original transposition $a b$ and $b a$ at zero displacement. The common prefix-count construction is what permits the shift from the stationary comparison to the whole lattice pool in Rust’s argument.

A trap is a finite nonempty set of noncoincident overlaps closed under every child. The linear carrier principle says that under the Pisot and length hypotheses a trap containing a realized overlap forces a nonzero integral $delta$ with $ell dot delta=0$. The physical-flow theorem uses finite realized overlaps, primitivity and trap freedom. These hypotheses determine where the spectrum conclusion applies.

#src[M 24478–24495, 129201–129220, 130120–130183 · carrier and spectrum. M 174219–174254 · `no_pair_family` and its explicit use of `every_closed_slow`.]

#part[09    /    DIRECTIVE SEQUENCES][Dan Rust’s common-matrix argument]
== 9.6  A uniform time for changing substitutions
*Dan Rust* supplied the common-matrix $S$-adic argument and posed the extension beyond unimodularity \[17\]. For the earlier two-letter setting see Berthé, Minervino, Steiner and Thuswaldner \[32\]. A directive sequence chooses a substitution at each step. If all choices have incidence matrix $M$, every block of length $h$ has matrix $M^h$, independently of its order. The order still governs which descendants can coincide. Rust’s subset argument keeps precisely this dependence.

On a finite pool $P$ closed under the child maps, start with its noncoincident overlaps. For each directive letter take the predecessor set whose children all belong to the current set. Under the seriality and persistence conditions in `uniform_empty`, a repeated nonempty state would give a nonempty set closed under a nonempty block. Excluding such traps forces the bad state to empty in at most $2^abs(P)$ steps. The same time works for every directive block of that length.

#src[M 174262–174304 credits Rust. M 174367–174432, 174512–174534 · `uniform_empty` and `uniform_geometric_coincidence`.]

== 9.7  From the Pisot proof to residue classes and packets
For at least two letters the Ravel construction uses the family in M 174645–174657. It has a finite nonempty collection of rules, a common nonsingular matrix with a simple expanding Pisot root and all other roots strictly contracting, and common positive lengths. The block theorem retains the Pisot property. The lattice argument of §9.5 excludes product traps on integral offsets. Contraction gives a finite closed pool for each finite seed set. These are the inputs to Rust’s uniform argument.

No recurrence of a particular directive block is needed. The power $M^h$ controls displacements, while the predecessor calculation works with the actual ordered rule product. Ravel derives irreducibility from the nonsingular Pisot hypotheses at M 174660 and treats nonempty products at M 174860.

The extra finite-place coordinate at level $l$ is $ZZ^d\/M^l ZZ^d$, with $abs(det M)^l$ elements. A unit determinant leaves a single class. In the other cases, `cylinder_matches` chooses a common time before selecting a residue or a sufficiently long block. Each residue has a representative $v$ giving two equal letters whose prefix-count difference is $M^h v$ in that block.

The same no-trap result gives access to coincidence for the finite lattice packets. The unmatched transfer matrix then has spectral radius below the expansion factor. Given the small-offset witness, `common_price` supplies a positive common energy floor. This is a packet theorem. Its use of Best–Peres cancellation and Rust’s common geometry is distinct from the general-rank local Hecke computation in §§2–3.

#src[M 100284–100315, 174860–174903, 174989–175134, 175210–175230, 175907–175926 · residue, block, uniformity and access. M 132204, 132328, 176085 · transfer, gap and common energy.]

#part[09    /    ARITHMETIC APPLICATIONS][Which object does a matched prefix recover?]
== 9.8  The source and the projection
Fix the family of §9.7 on $d>=2$ letters, an initial letter and one rule in that family. In this section $M$ is the common incidence matrix. Let $p$ be a prime dividing $det M$. Take a group object $A$ as in §5 and write $D=A(overline(QQ))$ additively. The first-level datum is an ordered basis of four points for $D[p]$ over $bb(F)_p$. It is supplied to this theorem. The monolith uses it to obtain a basis $e_1,...,e_4$ of
$ T_p A=\{(x_r)_(r>=0) : x_r in D, x_0=0, p x_(r+1)=x_r\}. $
For $u=(u_1,...,u_4) in (T_p A)^4$, its *strand* at depth $k$ is $s_k (u)=(u_1 (k),...,u_4 (k)) in D^4$. Thus $p^k s_k (u)=0$.

Let $H$ be the kernel of the Galois action on the orbit of the ordered basis snapshot $(e_j (2))_(j=1)^4$. For each $m$ let $B_m$ be the additive subgroup of $D^4$ generated by $(gamma e_j (m))_(j=1)^4$ for $gamma in H$. Write
$ Q_m:D^4 -> Y_m=D^4 \/ B_m $
for the quotient homomorphism. The object to recover is $Q_m (s_k (u))$. The two indices have different jobs. The index $m$ determines which subgroup we quotient by, while $k$ determines the torsion points being observed.

#note[
*Three different reductions.* The integer witness of §6 is reduced modulo $h! Delta^h$. The group $ZZ^d \/ M^l ZZ^d$ locates prefix differences in a word. The quotient $Y_m$ records a projected strand. The decoder below maps information from the second construction into the third using the given surface data. No identification with the first quotient is made.
]

== Short displacements that generate the lattice
Fix the starting letter $i$. Write $ell(z)=sum_j ell_j z_j$ and use $e_j$ for the standard lattice vectors. Since $ell$ is injective on $ZZ^d$ and $d>=2$, its image is dense in $RR$. Otherwise this subgroup would be discrete and cyclic, which cannot contain a copy of $ZZ^d$. Choose $v$ with $0<eta=ell(v)<ell_i$. For every $j$ put
$ t_j=floor(ell_j/eta), quad u_j=e_j-t_j v, quad S=\{v\} union \{u_j : 1<=j<=d\}. $
The floor inequalities give $0<=ell(u_j)=ell_j-t_j eta<eta$. Thus every displacement in $S$ is short in observed length, even if its coordinates are large. Since $e_j=u_j+t_j v$ with $t_j in ZZ$, the integer span of $S$ contains every basis vector.

#src[M 13848–13879, 14567–14577, 14770, 15083–15115, 20356–20385, 88689–88695, 88903–88908, 96029 and 171614 · `FirstLevel`, `snapshot`, `orbitKernel`, `projectOrbit`, `principalFrame`, `strand`. M 175151–175204, 175402–175430 · `dense_integer_positions`, `length_faithful`, `short_generators`.]

#part[09    /    THE PREFIX DECODER][Evaluating one pair and separating two strands]
Write $delta=det M=p r$ and choose $s>=1$, $c in ZZ_p$ with $r c=p^(s-1)$, hence $delta c=p^s$. Let $J$ be the adjugate of $M$. In $Y_m$ put
$ y_L (u)=Q_m (s_(s L) (c^L u)), quad
  R_(b,L) (z,u)=(J^L z)_b dot y_L (u). $
Let $W$ be the image of $i$ under a directive block of length $h$. For $W[j_1]=W[j_2]$, take $z$ to be the prefix-count vector before $j_1$ minus the one before $j_2$. The coordinate $b$ selects an integer multiplier. A prefix table at $(m,k,W)$ consists of the readings $R_(b,d k+h) (z,u)$ over every $b$ and every matched pair in $W$.

Since the strands satisfy the $p$-division law, $delta y_(L+1)=y_L$. Together with $J M=delta I$, this gives
$ R_(b,L+1) (M v,u)=R_(b,L) (v,u). $
Thus a matched pair with $z=M^h v$ reads exactly $R_(b,d k) (v,u)$. For $L=d k$ this last map factors through residues modulo $M^L$, since its value at $M^L w$ is $w_b Q_m (s_0 (u))=0$.

*Separation.* Fix $p$ and the surface data. Choose $s,c$ once. For every $k$ there is an $N$ such that for every $m$, every directive block of length $h>=N$, and every $u,u'$, equality of the two entire prefix tables implies
$ Q_m (s_k (u))=Q_m (s_k (u')). $
Apply the previous paragraph to $u-u'$. The uniform residue matches at level $L=d k$ give $(J^L v)_b y_L=0$ for every $b,v$. The order of $y_L$ therefore divides every entry of $J^L$. Its $d$th power divides $det(J^L)=delta^((d-1)L)$, so the order divides $delta^((d-1)k)$. Finally
$ r^k delta^((d-1)k) y_(d k) (u-u')= Q_m (s_k (u-u')). $
Indeed $delta^((d-1)k)y_(d k)=y_k$ and $r^k c^k=p^((s-1)k)$. This proves separation.

== Why one length works for all precisions
For every $v in S$, the intervals $[0,ell_i)$ and $[ell(v),ell(v)+ell_i)$ overlap because $0<=ell(v)<ell_i$. Both carry the letter $i$. Take one finite pool $P$ containing these overlaps and closed under all rules (§9.7). Rust’s subset argument gives $N=2^abs(P)$. Every block of length $h>=N$ has a coincident descendant for each seed. Equality of the two left endpoints gives $ell(z)=beta^h ell(v)=ell(M^h v)$. Injectivity gives $z=M^h v$. For the zero seed the two positions may coincide.

The residue argument above chose a threshold after fixing $k$. Here $S,P,N$ are fixed before the prime, depth or surface. Only the matched positions may depend on the block. The next calculation explains why this one generating set suffices.

#src[M 173731–173769, 173994–174067, 175125–175134, 175210–175230, 175303–175311, 175333–175364, 175527–175590 · `digit_step`, `phase_step`, `adjugate_order`, `prefixTable`, `prefix_separation`, `cylinder_matches` and `fixed_prefix_decoder`.]

#part[09    /    QUANTIFIERS AND NORMALIZATION][One selected reading and the packet energy]
Use the same set $S$ and threshold $N$ from `fixed_matches`. Fix $p,k$ and $L=d k$. Among all entries $a=(J^L v)_b$ for $v in S$ choose one minimizing $g=gcd(a,p^(s L))$. These gcds are powers of $p$, so the smallest divides all of them. Since $S$ generates, $g$ divides every entry of $J^L$. As above $g mid delta^((d-1)k)$. Bézout now gives
$ delta^((d-1)k) = B a+C p^(s L). $
The second summand kills $y_L$. Thus $D'=r^k B$ times this one prefix reading recovers $Q_m (s_k (u))$. For each $p$ and $k$ the index $b$, displacement $v$ and multiplier $D'$ are fixed before the block is chosen. The corresponding pair then works for every supplied surface, first-level datum, $m$ and $u$.
#src[M 175402–175416, 175432–175544 and 175557–175590 · `short_generators`, `one_entry_decoder`, `decode_scalar`, `fixed_matches`.]

== 9.9  Why the unmatched transition has no fixed vector
A separate consequence of access to coincidence concerns the finite packet. For a fixed rule let $C_(i j)$ count its children in unmatched state $j$ from unmatched state $i$. Let $l_i>0$ be the overlap mass and $beta$ the expansion. With $D_l="diag"(l_i)$, the retained transition is
$ U_(i j)=(C_(i j) l_j)/(beta l_i), quad U=beta^(-1) D_l^(-1) C D_l. $
The count matrix has spectral radius below $beta$ by `transfer_radius`. Similarity gives spectral radius below *one* for $U$. There is also a direct proof. Each row of $U$ sums to one minus its absorbed fraction. Each state has a positive path to absorption, so at the maximum of these finitely many path lengths every row sum of the corresponding power is strictly below one. A nonzero fixed vector would violate the resulting strict contraction of the maximum norm.

For a nonempty unmatched set define $H=(I-U)^t (I-U)$. Its least eigenvalue $E=min_(norm(f)=1) norm((I-U)f)^2$ is positive. If $f$ takes the value one at a state, its squared norm is at least one and its defect is at least $E$. Independently, define $V_(i j)=H_(i j) (z_j-z_i)$ using state separations $z_i$. The squared speed is the largest eigenvalue of $V^t V$. The small-offset construction gives a packet with $V!=0$ for every rule. Mass is *defined* as $E$ divided by squared speed. Taking the minimum of the energies across this finite nonempty family proves `common_price`.

#src[M 78773–78781, 78927–78941, 79003–79009, 79162, 79303–79310, 132204, 132296–132329, 175907–175976 and 176026–176094 · `survivalMatrix`, `neutralGroundEnergy`, `speedSquared`, `massGap_pos_iff`, `lattice_pool` and `coercive`.]

#part[09    /    THE HECKE APPLICATION][What the rank argument preserves]
== 9.10  From substitution positions to Hecke sheets
Best and Peres keep track of labelled intervals through inflation. Rust keeps that ordering as the directive sequence changes. Ravel uses the same indexing idea for Hecke words. The rank identity itself only needs finite substitution semantics. Let $tau$ be a substitution and $w$ a finite word. A slot is a pair consisting of a position in $w$ and a position inside the substituted word of the letter at that position. Concatenation maps the slots bijectively to positions of $tau(w)$. An empty letter image contributes no slot.

Let $A_(s,j)$ equal one when slot $s$ lands at position $j$ and zero otherwise. Permuting the columns by the position bijection exhibits an identity matrix. For any nonunit integer $d$, replacing $A$ by an integral matrix congruent to $A$ modulo $d$ preserves its full rational rank by §9.2. The formal proof applies this calculation to the substitution in which each letter produces the entire list of sheets of a Hecke operator. If there are $a$ sheets, the word at depth $h$ has $a^h$ positions. The next incidence matrix has rank $a^(h+1)$.

#src[M 160267–160304 · `slotMatrix`, `slot_rank`, `rank_at_depth`. #linebreak()M 160621–160685 · the Hecke substitution, `indexed_rank`, `move` and `path`.]

== 9.11  From indexed paths to evaluations
The slot matrix indexes positions before any function is evaluated. Consider two distinct positions. Their incidence rows are $(1,0)$ and $(0,1)$. Sampling a single function equal to one at both positions gives instead the two rows $(1)$ and $(1)$. The difference of the position evaluations is nonzero as a formal row but vanishes on that function.

#note[
  *The test that survives evaluation.* Let $u_1,...,u_N$ be a fixed family of functions on frame and finite-argument pairs. A formal row $r$ is a finite linear combination of point evaluations. Its sample is
  $ S(r)=(r(u_1),...,r(u_N)) in CC^N. $
  A marked point $x$ survives the tests if its evaluation row $S(delta_x)$ is outside the span of all sampled test rows. Equivalently it raises the rank of every finite matrix of such rows when appended.
]
Indeed, membership in a span is witnessed by a finite sum. If the mark is outside the span, a linear functional can separate it from the span. Writing that functional in coordinates gives one combination of the $u_i$ that vanishes on every relation and is nonzero at the mark. This argument explains why both the columns and the mark must be fixed before varying the finite list of tests. We now specify the inputs that turn this elementary statement into the theorem `surface_rank`.

#src[M 160770–160804, 160995–161114 · `FormalRow`, `sample`, `samples_strict`, `common_tests`, `simultaneous` and `singleton_rank`.]

#part[09    /    ANALYTIC COLUMNS][Why three Hecke equations leave two tests]
In §8 the orbit choices need not vary analytically. Here each candidate is analytic and already satisfies the central equation. We seek a combination satisfying the other laws.

== 9.11a  Fix the targets before choosing columns
Over $QQ$ fix the level $K$ with finite sheets, the group object $A$ of §5, a prime $p$ and an exceptional set $B$. Work at places $v in.not B$ away from $p$. The first-level basis of §9.8 lifts by successive $p$-division to a basis of $T_p A$.

On the *dual* space of $ZZ_p$-linear maps $T_p A -> QQ_p$, geometric Frobenius $gamma_v$ (the inverse of the chosen arithmetic lift) acts by
$ (gamma_v dot phi)(t)=phi(gamma_v^(-1) t). $
Its matrix is the inverse transpose of the original action matrix. Map its characteristic polynomial to $CC$ by the fixed coefficient embedding. Write
$ P_v (X)=X^4-b_v X^3+m_v X^2-d_3 X+d_4. $
In the symplectic normalization of §6 this gives
$ (a_v,b_v,c_v)=(q_v^(-2),b_v,(m_v-q_v-q_v^(-1))/q_v). $

== How the radial calculation recovers the targets
Start with the identity matrix. A shift replaces a row by its product with $C$, the row companion of $P_v$. Sum the determinants for all choices of exactly $j$ shifted rows. By multilinearity the sum is the coefficient of $t^j$ in $det(I+t C)$, where
$ C=mat(0,1,0,0;0,0,1,0;0,0,0,1;-d_4,d_3,-m_v,b_v), quad
 det(I+t C)=t^4 P_v (-1/t). $
For one shift, only the last row can move without colliding with the next row. Its determinant is $b_v$. For two shifts only the last two rows can move together. Their bottom-right block has rows $(0,1)$ and $(-m_v,b_v)$, of determinant $m_v$. Every other place contributes one at the initial profile. Thus the two shifts in `TwoTests` recover the input to the formula above. Identifying these readings with those from counts in Theorem 2 would be a separate comparison.

#note[
*Keep the two normalizations separate.* For $q_v=5$ and $P_v=(X^2-X+5)^2$, the tests use $2$ and $29/25$. The $GL_4$ middle value $11/5$ belongs to a different operator.
]
#src[M 14702–14715, 14957–14960, 15001–15009, 15047–15053, 15083–15112 · `dualAction`, `matrixAction`, `FirstLevel.basis`. M 18544, 18625, 18673, 18749, 22098–22116, 22160–22178, 22223, 22423, 22524, 22564, 22698–22723 · `chosenFrob`, `spinFactor`, `readings_recovered`.]

#part[09    /    THE CENTRAL EQUATION][Exactly which columns are allowed?]
== 9.11b  An analytic function for each central coset
Let $cal(R)$ be the space of functions $r:cal(F) -> CC$ on the frames of §8.1 satisfying the following condition. Near each frame $(W_0,tau_0)$ there is one complex analytic function $g$ on an open neighborhood of $W_0$ in the space of four-by-two complex matrices such that
$ r(W,tau)=tau^3 g(W) $
for every frame with matrix in that neighborhood. One $g$ must work for all such frames in the neighborhood. Finite linear combinations satisfy this condition by intersecting the finitely many neighborhoods and combining their analytic functions.

For an allowed $v$, let $z_v$ be the finite scalar matrix equal to $pi_v I_4$ at $v$ and the identity elsewhere. Let $Z_0$ be the subgroup generated by all these steps, including their inverses. Write
$ d(b)=abs(mu(b))_f=product_w abs(mu(b)_w)_w, quad b in G_f. $
The local absolute value takes $pi_v$ to $q_v^(-1)$. The multiplier of a scalar is its square, so $d(z_v)=q_v^(-2)=a_v$. All these factors are nonzero.

A reduced column is any function $U:G_f \/ Z_0 -> cal(R)$. Its expansion on the original arguments is
$ u(z,b)=d(b) U([b])(z). $
Fix the central representative $z_v$ itself, with no extra factor from $K$. Before imposing level invariance, $T_(v,0)$ on a column means this particular translation. Since $[b z_v]=[b]$, expansion gives

$ (T_(v,0) u)(z,b)=u(z,b z_v)=d(b)d(z_v) U([b])(z)=a_v u(z,b). $

== The converse loses no eligible function
Suppose $u$ is analytic in the above sense at each fixed finite argument and satisfies every central equation. Then
$ u(z,b z_v)/d(b z_v)=a_v u(z,b)/(a_v d(b))=u(z,b)/d(b). $
Replacing $b$ by $b z_v^(-1)$ gives invariance under the inverse as well. Iteration proves invariance under all of $Z_0$. Thus $U([b])(z)=u(z,b)/d(b)$ is independent of the representative, analytic in the frame and uniquely determined. This proves that reducing the columns absorbs precisely the central equations. Rational and level invariance, frame weight and the other two Hecke equations still have to be imposed.

#src[M 10767–10798 · `analyticReadings`. M 160364, 160469, 160505–160518, 160558–160610 · `central_translate`, `scale_hecke`, `ReducedColumn`, `expand_central`, `column_descent`.]

#part[09    /    SIMULTANEOUS TESTS][How a Hecke equation becomes a matrix row]
== 9.11c  Fixing the level and operator indices
Fix one subgroup $K$ with finite sheets at every allowed place. For each $t=t_(v,j)$ of §8.1 choose representatives $k_s$ for $K \/ (K inter t K t^(-1))$ and set $R_(v,j)=\{k_s t\}$.

*Central convention.* For $j=0$, $t=z_v$ is central, so the quotient is a singleton. Choose $k_s=1$ and $R_(v,0)=\{z_v\}$ before testing any column. A single sheet does not yet make $u(z,b z_v k)$ equal to $u(z,b z_v)$. The right-$K$ rows enforce this equality on the assembled section. With this convention §9.11b handles label zero. Lean’s `select` sends indices $0,1$ to labels $1,2$.

== One coefficient vector for all relations
Write $E(x)=(u_1 (x),...,u_N (x))$ at $x=(z,b)$. For $f(x)=E(x)a$ the following rows must annihilate $a in CC^N$ for all admissible arguments of Theorem 2.
$ E(gamma z,gamma_f b)&-E(z,b), \
  E(z,b k)&-E(z,b), \
  E((W D,tau v),b)&-v^3/det(D)^2 E((W,tau),b). $
These are the rational, right-$K$ and frame-change rows. Here $k in K$.

For $j in \{1,2\}$ put $lambda_(v,1)=b_v$ and $lambda_(v,2)=c_v$. The first Hecke row is
$ H_1 (z,b)=sum_(s in R_(v,j)) E(z,b s)-lambda_(v,j) E(z,b). $
The equation $H_1 (z,b)a=0$ is the eigenvalue equation for $f$. The level rows ensure that replacing any $s$ by $s k$ has no effect on this equation.

The formal tests include every power of this same operator. Set $lambda=lambda_(v,j)$ and $R=R_(v,j)$. The row at depth $h$ is
$ H_h (z,b)=sum_((s_1,...,s_h) in R^h) E(z,b s_1 dots s_h)-lambda^h E(z,b). $
The empty path gives $H_0=0$. Grouping the paths by their first step gives
$ H_(h+1) (z,b)=sum_(s in R) H_h (z,b s)+lambda^h H_1 (z,b). $
Indeed the intermediate terms with $lambda^h E(z,b s)$ cancel. One-step relations at *every* argument therefore imply all powers, retaining repeated endpoints with their multiplicities. The reverse implication uses $h=1$. The same $a$ must satisfy both families and every transformation row.

#src[M 9554–9558, 22930–22936, 160352–160374, 160678–160690, 160717–160751 · `path`, `path_eq_iff`, `powers`. M 160770–160804, 160995–161043 and 161148–161157 · `heckeRow`, `Test`, `RankTest`, `select` and `TwoTests`.]

#part[09    /    THE MARKED EVALUATION][What can make the common test fail?]
== 9.11d  Why the order of the quantifiers matters
The homogeneous system always has the zero solution. Fix a point $x_*$ before choosing any finite test set, and require $E(x_*)a=1$. Every nonzero section has such a normalization at some point. For a finite list of test rows $U$, let $M_U$ be the matrix formed by stacking them. Then
$ M_U a=0, quad E(x_*)a=1 $
is solvable exactly when appending $E(x_*)$ increases the rank by one. To see necessity, if the mark belonged to the test span, $M_U a=0$ would force $E(x_*)a=0$. For sufficiency, extend a basis of the row span by $E(x_*)$ and then to a basis of $CC^N$. The functional with value one on the marked row and zero on the other basis rows is multiplication by a suitable $a$.

#note[
*Example with two columns.* Suppose the marked row is $(1,1)$. Consider a trace residual $(1,-1)$ and a middle residual $(2,-2)$. The two residuals span a line. Appending the mark raises the rank from one to two. The unique normalized coefficient vector has both entries $1/2$.

Now replace the middle residual by $(0,1)$. Each test separately still admits a normalized solution. The trace test admits $(1/2,1/2)$ and the new middle test admits $(1,0)$. Together they have rank two before the mark is appended, so the only common homogeneous solution is zero. These are sample rows illustrating the rank test, with no claim that a particular surface realizes them.
]

== Which basis can change?
The Tate basis fixes the coordinates for the Frobenius matrices. Changing that basis conjugates each dual action matrix, preserving its characteristic polynomial and the three targets. The row basis in the rank argument has another role. It is chosen *after* the columns, from their sampled relations. It spans the constraints in $CC^N$, regardless of the rank four of $T_p A$.

== From finite lists to a common answer
With the columns and mark fixed, finite lists may mix places, depths, points and relations. If the rank rises for every such list, select a finite list spanning the entire sampled row space. It exists because this space lies in $CC^N$. The solution for that one list kills every row. Neither compactness of a space of candidate functions nor a choice of new columns at increasing depths is needed.

The existence obligation is to exhibit analytic columns and one mark that survives their *joint* row span.

#src[M 161003–161047 · `samples_rank`, `samples_strict`, `RankTest` and `common_tests`. M 161078–161113 · `simultaneous` and `singleton_rank`.]

#part[09    /    THE RANK CRITERION][A common mark at a fixed level]
*Arithmetic input.* Fix a proper geometrically integral group object $A$ over $QQ$, a prime $p$, a `FirstLevel` datum $D$ and a finite exceptional set $B$. The datum $D$ gives an ordered $bb(F)_p$-basis of $A[p](overline(QQ))$ with four elements. Use its induced $ZZ_p$-basis of $T_p A$ and the dual action in §9.11a at every $v in.not B$ with $v!=p$.

*Level and labels.* Fix a subgroup $K$ of $G_f=GSp_4 (Af)$ for which the sheets of all three operators are finite. Use this same $K$ on both sides. At each allowed $v$ the labels $0,1,2$ denote the central, trace and middle operators of §8.1, with targets $a_v,b_v,c_v$.

#note[
*Theorem 3* (rational case of `surface_rank`). For these fixed data the following are equivalent.

1. *TwoTests.* There exist finitely many reduced columns and one mark $x$ such that adjoining $E(x)$ raises the rank of every finite matrix of §9.11c on their expansions. Include all three transformation laws and the two Hecke families labelled $1,2$.
2. There is an analytic section at level $K$ with nonzero adelic pullback, satisfying the Hecke equations for labels $0,1,2$ at every allowed place and admitting a simple quotient as in §8.2.
]

*From one to two.* Choose a basis of the sampled row span from among the test rows in $CC^N$. Apply the rank condition to this finite basis. A functional $L$ kills that span and takes value one at $E(x)$. With $e_i$ the standard coordinate vectors of $CC^N$, put
$ f(y)=L(E(y))=sum_(i=1)^N L(e_i)u_i (y). $
The transformation rows give the section laws at $K$. The depth-one rows give the equations for labels $1,2$. Each column satisfies the central equation and is analytic by §9.11b. The equality $f(x)=1$ gives the nonzero cyclic generator and hence the simple quotient.

*From two to one.* Divide $f(z,b)$ by $d(b)$ as in §9.11b to obtain one reduced column. Its expansion is $f$. Choose a mark at which $f$ is nonzero. Every test row now vanishes by the section laws and the recurrence in §9.11c. Appending the mark gives rank one.

Theorem 2 chooses compatible values on each orbit. The analytic requirement of Theorem 3 concerns nearby frames even on different orbits. Theorem 3 explains what would suffice to meet it. The degree-four proof in §8.3 proceeds directly from the quartic.

#src[M 15083–15112, 160582–160610, 160824–160848 and 161118–161195 · `FirstLevel.basis`, `column_descent`, `section_of_rows`, `combination_reading`, `select`, `TwoTests`, `surface_rank`.]

#part[COMPARISON    /    THE EXTERNAL SPECIFICATION][Which Hecke equations coincide?]
The independent `constantterm/gln` upload supplies the comparator statement [34]. Denote its lines by C and the Ravel monolith’s by M. The specifications share an exact local calculation. To compare them, fix a rational prime outside both exceptional sets. Write $q$ for its residue size and $rho_i$ for the roots in Theorem 1.

== One change of normalization
In C 7842–7851, `HasSatake` uses parameters $alpha_i$ and a factor involving the square root of $q$. Here $alpha_i$ denotes the comparator parameter, distinct from the triangular character parameter in §2. Set $alpha_i=q^(-(n-1)/2) rho_i$. For every $1<=j<=n$, homogeneity of the elementary symmetric function gives
$ q^(j(n-j)/2) e_j (alpha)
 = q^((j(n-j)-j(n-1))/2) e_j (rho)
 = q^(-binom(j,2)) e_j (rho). $
The last expression is exactly Theorem 1’s eigenvalue. The local orbit in C consists of the cosets counted in §3. Replacing the uniformizer by a unit multiple leaves the double coset unchanged. Pulling the finite profile back to the full adelic group by ignoring the infinite component therefore gives these unramified equations. For $n=4$, $q=5$, $j=2$ and $m=11$, the comparator gives $5^2 (11\/5^3)=11\/5$, just as in §8.4. This calculation identifies the local formulas on paper.

== What the Archimedean result supplies
At M 10464 and M 197229, rational translation acts on a real symplectic frame and a finite argument. For a rational scalar $r$, the real factor transforms by $(r^2)^3/(r^2)^2=r^2$, cancelling the finite character $r^(-2)$. Section 8.2 proves descent for all rational translations on $GSp_4$.

C 10130–10135 also asks an `Eigenform` to satisfy `IsCuspForm`. The latter requires a nonzero, continuous, bounded function on the full adelic general linear group with rational left invariance and vanishing constant terms (C 7810–7819). The difference is visible already at rank one. If the eigenvalue at one tested prime is two, iterating its single translation multiplies any nonzero value by $2^h$. No bounded function can have that property. Theorem 1 allows this input.

#note[
*Reciprocity.* C 23721–23729 formulates matching in both directions between geometric semisimple representations and isobaric data, with uniqueness clauses. The corresponding results range over number fields (C 37661 and 37672). The monolith proves its full polynomial realization over $QQ$. The common Hecke identity alone does not establish those two directions.
]

#part[APPENDIX    /    SOURCE GUIDE][A reading order for the monolith]
Use #mon as the sole Lean reference for Ravel’s proofs. The table gives declaration starts in the release file. Read down the first seven rows for arbitrary rank and then the geometric branch for degree four. The companion indexes list all 738 embedded source sections and 711 selected declarations in file order.

#tab(columns:(1.01fr,2.46fr,.89fr),
  [*Stage*],[*Declaration*],[*Line in M*],
  [Local group],[`iwasawaGL`  ·  `phiGL_hecke_eigen`],[166011, 166216],
  [Root choice],[`exists_satake_params_gl`],[166228],
  [Cosets],[`hnfRep_mem`  ·  `hnfRep_inj`  ·  `hnfRep_surj`],[168655, 168810, 168926],
  [Local result],[`glHecke_eigen`  ·  `exists_glHecke_eigen_of_poly`],[169433, 169583],
  [Assembly],[`sheetsEquivLocalGL`  ·  `glGlobalProfile_hecke`],[197528, 197794],
  [Survival],[`complete_survival`  ·  `allDownGL_survival`],[8892, 197896],
  [Main result],[`unconditional_gln_langlands`],[197917],
  [Operations],[`gln_isobaric_sum` through `gln_exterior_power`],[198097–198118],
  [Geometric data],[`pointed_model`  ·  `smooth_places`],[110821, 194174],
  [Point counts],[`point_identities`  ·  `one_step`  ·  `all_survival`],[14334, 14406, 195190],
  [Marked orbit],[`at_origin`  ·  `extend_hecke`],[162016, 162087],
  [Symplectic result],[`unconditional_surface_modularity`],[197229],
  [Quartic],[`surfaceEulerPoly_pointCounts`],[198143],
  [Degree four],[`unconditional_surface_gl4_lift`],[198226])

== Source and audit record
The #link("https://github.com/AMcRoberts/RavelLeanLib/releases/tag/v0.5.0")[RavelLeanLib v0.5.0 release] supplies the 198,276-line monolith for Lean 4.33.0. It records a successful verification and a 346-theorem audit. All twelve declarations queried at M 198265–198276 report just #raw("propext"), #raw("Classical.choice") and #raw("Quot.sound"). `SurvivalAxiom` is absent. Its definition at M 96 is distinct from the finite theorem at M 8847.

The companion archive HeckeProfiles-source.zip includes `Sections.tsv`, `Declarations.tsv` and `verify.py` at its root. The corresponding repository directory is `docs/HeckeProfiles/`. Run `python3 verify.py` in the unpacked ZIP to check the fingerprint, indexes and examples. The script does not run Lean. With the release’s pinned Mathlib the separate Lean command is
#block(fill:pale,inset:7pt,width:100%)[`lake env lean -j 5 -DautoImplicit=false LanglandsMonolith.lean`]

#src[AMcRoberts/RavelLeanLib · revision #link("https://github.com/AMcRoberts/RavelLeanLib/tree/595933967c33f6220c4909e38f8a44609ac7bff8")[`595933967c33f6220c4909e38f8a44609ac7bff8`] #linebreak()SHA-256   `9217facb98cc7004bf443a233f1c6f335b6f2975fc0caddf40d3416923f9f5d8`]

#part[REFERENCES    /    SOURCES AND CREDIT][Literature and provenance]
#set par(justify:false,leading:.54em,spacing:.69em)
#set text(size:10.6pt)
#let cite(n,body) = block(above:7pt,below:7pt)[#grid(columns:(26pt,1fr),text(fill:accent,weight:"bold")[\[#n\]],body)]
#cite(1)[R. P. Langlands. #link("https://publications.ias.edu/sites/default/files/problems-in-the-theory-of-automorphic-forms_rpl_8.pdf")[Problems in the theory of automorphic forms]. *Lectures in Modern Analysis and Applications III*, Lecture Notes in Mathematics 170, 1970. The broader reciprocity and functoriality questions.]
#cite(2)[J. W. Cogdell. #link("https://www.math.columbia.edu/~urban/lect-notes/cogdell.pdf")[Lectures on integral representations of $L$-functions]. The global adelic setting and the role of the rational quotient.]
#cite(3)[I. Satake. #link("https://doi.org/10.1007/BF02684781")[Theory of spherical functions on reductive algebraic groups over $p$-adic fields]. *Publications Mathématiques de l’IHÉS* 18 (1963), 5–69.]
#cite(4)[W. Casselman. #link("https://www.numdam.org/item/CM_1980__40_3_387_0/")[The unramified principal series of $p$-adic groups I. The spherical function]. *Compositio Mathematica* 40 (1980), 387–406.]
#cite(5)[M. Brion. #link("https://arxiv.org/abs/math/0410240")[Lectures on the geometry of flag varieties] (2004), §1. Grassmannians, echelon forms and Schubert cells.]
#cite(6)[B. Hu, earlier project manuscript. #link("https://github.com/Rogerhu12/math-preprints/tree/3499dfb5e19eae8af91900e5fe8e4328da9d177f/abelian-surfaces")[Modularity of abelian surfaces over $QQ$], 11 December 2026, especially §§2 and 5. This edition leaves the byline blank and discloses AI generation. #link("https://hexagonmath.org/users/user_a2cd355a-fb8a-430e-9b60-6fa5c3014a91")[Hu’s author note] identifies the earlier project.]
#cite(7)[Boyang Hu. #link("https://hexagonmath.org/pdf/2612.04892v1")[Abelian surfaces over $QQ$ and the Clifford–Sen differential]. Hexagon 2612.04892v1, 20 December 2026. Signed preprint. Section 5 credits Hu’s Galois and Faltings framework.]
#cite(8)[G. Faltings. #link("https://geodesic.mathdoc.fr/item/IM_1983__73_143051/")[Endlichkeitssätze für abelsche Varietäten über Zahlkörpern]. *Inventiones Mathematicae* 73 (1983), 349–366, §5, Sätze 3 and 4 and Korollar 2.]
#cite(9)[G. Boxer, F. Calegari, T. Gee and V. Pilloni. #link("https://arxiv.org/abs/1812.09269")[Abelian surfaces over totally real fields are potentially modular], arXiv:1812.09269. See also A. Brumer and K. Kramer, #link("https://arxiv.org/abs/1004.4699")[Paramodular abelian varieties of odd conductor].]
#cite(10)[The Stacks Project Authors. Tags #tag("0597") (Mittag-Leffler), #tag("01ZB") (finite presentation) and #tag("0C0C") (descent of smoothness). See M 8583–8611 for the Mathlib calls.]
#cite(11)[J. S. Milne. #link("https://jmilne.org/math/articles/1986b.pdf")[Abelian varieties]. In *Arithmetic Geometry*, Springer, 1986, 103–150. Frobenius and finite-field point counts.]
#cite(12)[D. Gale and F. M. Stewart. #link("https://doi.org/10.1515/9781400881970-014")[Infinite games with perfect information]. *Contributions to the Theory of Games II*, Princeton University Press, 1953, 245–266.]
#cite(13)[OpenAI. #link("https://github.com/openai/math/tree/main/preprints/Arithmetic-tensor-geometry-December-11-2026")[Arithmetic tensor geometry]. Preprint, 11 December 2026.]
#cite(14)[OpenAI. #link("https://github.com/openai/math/tree/main/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026")[Simultaneous adelic comparison and arithmetic tensor geometry]. Preprint, 14 December 2026, Theorem 1.3.]

#cite(15)[Andrew Best and Yuval Peres. #link("https://hexagonmath.org/pdf/2612.00557v1")[The Pisot substitution conjecture via edit exponents]. Hexagon 2612.00557v1, December 2026, Theorems 1 and 2. The stationary Pisot argument discussed in §§9.4–9.5.]
#cite(16)[M. Barge, S. Štimac and R. F. Williams. #link("https://doi.org/10.3934/dcds.2013.33.579")[Pure discrete spectrum in substitution tiling spaces]. *Discrete and Continuous Dynamical Systems* 33 (2013), Theorem 3.1.]
#cite(17)[Dan Rust, mathematical direction and common-matrix argument, with Claude Opus 5.5. _Pure discrete spectrum for every directive sequence of substitutions with a common Pisot matrix_. Unpublished manuscript, 2026. Rust’s extension question and the subset argument are discussed in §§9.6–9.9. See M 100284, 174262–174272 and 174367.]

#v(3pt)
#line(length:100%,stroke:.4pt+muted)
#text(size:9.7pt,fill:muted)[*Formal source.* Ravel Project, various models. #link("https://github.com/AMcRoberts/RavelLeanLib")[AMcRoberts/RavelLeanLib], release v0.5.0, #mon. This exposition was prepared with assistance from OpenAI Codex. External works provide context and credit. All M references point to the monolith. Reference [34] is an external specification.]

#pagebreak()
#set text(size:11pt)
#set par(leading:.6em)
#labeltext[REFERENCES    /    DYNAMICAL AND FORMAL FOUNDATIONS]
#heading(level:1)[Dynamics, geometry and formalization]
#cite(18)[The mathlib Community. #link("https://doi.org/10.1145/3372885.3373824")[The Lean mathematical library]. *Certified Programs and Proofs* (2020), 367–381. The formalization uses Lean 4.33.0 with the project’s pinned Mathlib.]
#cite(19)[Boris Solomyak. #link("https://doi.org/10.1017/S0143385797084988")[Dynamics of self-similar tilings]. *Ergodic Theory and Dynamical Systems* 17 (1997), 695–738. See also the #link("https://doi.org/10.1017/S014338579917161X")[author’s corrections].]
#cite(20)[Shigeki Akiyama and Jeong-Yup Lee. #link("https://doi.org/10.1016/j.aim.2010.07.019")[Algorithm for determining pure pointedness of self-affine tilings]. *Advances in Mathematics* 226 (2011), 2855–2883.]
#cite(21)[Marcy Barge and Jarosław Kwapisz. #link("https://doi.org/10.1353/ajm.2006.0037")[Geometric theory of unimodular Pisot substitutions]. *American Journal of Mathematics* 128 (2006), 1219–1282.]
#cite(22)[Veronica Baker, Marcy Barge and Jarosław Kwapisz. #link("https://doi.org/10.5802/aif.2238")[Geometric realization and coincidence for reducible non-unimodular Pisot tiling spaces with an application to $beta$-shifts]. *Annales de l’Institut Fourier* 56 (2006), 2213–2248.]
#cite(23)[Marcy Barge, Beverly Diamond, John Hunton and Lorenzo Sadun. #link("https://doi.org/10.1017/S0143385709000777")[Cohomology of substitution tiling spaces]. *Ergodic Theory and Dynamical Systems* 30 (2010), 1607–1627.]
#cite(24)[Marcy Barge, Henk Bruin, Leslie Jones and Lorenzo Sadun. #link("https://arxiv.org/abs/1001.2027")[Homological Pisot substitutions and exact regularity]. *Israel Journal of Mathematics* 188 (2012), 281–300.]
#cite(25)[Alex Clark and Lorenzo Sadun. #link("https://doi.org/10.1017/S0143385702001633")[When size matters: subshifts and their related tiling spaces]. *Ergodic Theory and Dynamical Systems* 23 (2003), 1043–1057.]
#cite(26)[Abigail Perryman and Lorenzo Sadun. #link("https://arxiv.org/abs/2406.07501")[How big is a tiling’s return module?] arXiv:2406.07501 (2024).]
#cite(27)[Milton Minervino and Jörg M. Thuswaldner. #link("https://doi.org/10.5802/aif.2884")[The geometry of non-unit Pisot substitutions]. *Annales de l’Institut Fourier* 64 (2014), 1373–1417.]
#cite(28)[Hirotada Anzai. #link("https://doi.org/10.18910/11966")[Ergodic skew product transformations on the torus]. *Osaka Mathematical Journal* 3 (1951), 83–99.]
#cite(29)[Eijun Kin. #link("https://doi.org/10.1090/S0002-9947-1972-0296252-9")[Skew products of dynamical systems]. *Transactions of the American Mathematical Society* 166 (1972), 27–43.]
#cite(30)[Olivier Carton, Jake Sudbery and Reem Yassawi. #link("https://arxiv.org/abs/2606.30496v2")[From some Pisot numerations to topological groups]. arXiv:2606.30496v2 (2026), Theorem 1, Proposition 27 and Theorems 34 and 36.]
#cite(31)[Christiane Frougny and Boris Solomyak. #link("https://doi.org/10.1017/S0143385700007057")[Finite beta-expansions]. *Ergodic Theory and Dynamical Systems* 12 (1992), 713–723.]
#cite(32)[Valérie Berthé, Milton Minervino, Wolfgang Steiner and Jörg Thuswaldner. #link("https://doi.org/10.1016/j.topol.2016.01.019")[The S-adic Pisot conjecture on two letters]. *Topology and its Applications* 205 (2016), 47–57.]
#cite(33)[Boris Solomyak and Rodrigo Treviño. #link("https://doi.org/10.1017/etds.2023.64")[Spectral cocycle for substitution tilings]. *Ergodic Theory and Dynamical Systems* 44 (2024), 1629–1672.]

#cite(34)[constantterm. #link("https://github.com/constantterm/gln/tree/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474")[gln], commit `2e2c0bfdd88e`. External #link("https://math.mit.edu/~drew/gln/challenge/Challenge.lean")[comparator statement] archived by Andrew V. Sutherland with his #link("https://math.mit.edu/~drew/gln/")[verification files]. Lines C 7810–7851, 10130–10135, 23721–23729, 24287–24288 and 37650–37676.]
