import Foundations.Substitutions.Geometry.PairedOccurrenceEnumeration

/-!
# The return carrier: realized pairs and licensed overlaps

The executable return carrier (`BlindHistoryFamilies.realizedPairs`, `sourceSeeds`) derives tile pairs
(a → b, z) (tile b at distance z from tile a) by three rules: a tile with itself, two tiles forming a legal
two-letter word, and the inflation children of a derived pair. A same-label pair (c → c, y) is a return y,
and the seeds are the overlaps (a, b, z − y).

Soundness, proved here for any tile family `Λ` closed under taking images (`SourceImages sys Λ Λ`): every
derived pair occurs in `Λ`, so every seed is licensed by an actual same-label return (`ReturnLicensed`).
Completeness (every pair of the tiling within the prune bound is derived) uses desubstitution and is not
claimed here.
-/
namespace PairedOccurrenceEnumeration

variable {Label K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Tile pairs derived by the return-carrier rules; `legal u v` lists the two-letter words used. -/
inductive RealizedPair (sys : SubstitutionData Label K) (legal : Label → Label → Prop) :
    Label → Label → K → Prop
  | merged (a : Label) : RealizedPair sys legal a a 0
  | adjacent (u v : Label) (h : legal u v) : RealizedPair sys legal u v (sys.length u)
  | adjacentReversed (u v : Label) (h : legal u v) : RealizedPair sys legal v u (-(sys.length u))
  | child (A B a b : Label) (z : K) (j k : ℕ) (hA : (sys.word A)[j]? = some a) (hB : (sys.word B)[k]? = some b)
      (parent : RealizedPair sys legal A B z) :
      RealizedPair sys legal a b (sys.beta*z + prefixOffset sys.length (sys.word B) k -
        prefixOffset sys.length (sys.word A) j)

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- Every derived pair occurs in an image-closed tile family containing each label and each legal word. -/
theorem realized_occurs (sys : SubstitutionData Label K) (legal : Label → Label → Prop)
    (Λ : Label → K → Prop) (images : SourceImages sys Λ Λ) (labels : ∀ a, ∃ x, Λ a x)
    (words : ∀ u v, legal u v → ∃ x, Λ u x ∧ Λ v (x + sys.length u))
    {a b : Label} {z : K} (h : RealizedPair sys legal a b z) : ∃ x, Λ a x ∧ Λ b (x + z) := by
  induction h with
  | merged a =>
    obtain ⟨x, hx⟩ := labels a
    exact ⟨x, hx, by simpa using hx⟩
  | adjacent u v h => exact words u v h
  | adjacentReversed u v h =>
    obtain ⟨x, hu, hv⟩ := words u v h
    exact ⟨x + sys.length u, hv, by simpa using hu⟩
  | child A B a b z j k hA hB _ ih =>
    obtain ⟨x, hxA, hxB⟩ := ih
    refine ⟨sys.beta*x + prefixOffset sys.length (sys.word A) j, images A x hxA j a hA, ?_⟩
    have hb := images B (x + z) hxB k b hB
    convert hb using 1
    ring

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- A derived pair (a → b, z) and a derived return (c → c, y) license the overlap state with plus tile a and
minus tile b at separation z − y: the minus tile is b translated back by the return y. -/
theorem licensed_of_realized (sys : SubstitutionData Label K) (legal : Label → Label → Prop)
    (Λ : Label → K → Prop) (images : SourceImages sys Λ Λ) (labels : ∀ a, ∃ x, Λ a x)
    (words : ∀ u v, legal u v → ∃ x, Λ u x ∧ Λ v (x + sys.length u))
    {a b c : Label} {z y : K} (pair : RealizedPair sys legal a b z) (ret : RealizedPair sys legal c c y) :
    ∃ s : PairState Label K, s.plusLabel = a ∧ s.minusLabel = b ∧ separation s = z - y ∧
      Nonempty (ReturnLicensed Λ s) := by
  obtain ⟨x, hxa, hxb⟩ := realized_occurs sys legal Λ images labels words pair
  obtain ⟨q, hq, hqy⟩ := realized_occurs sys legal Λ images labels words ret
  refine ⟨⟨a, b, x, x + z - y⟩, rfl, rfl, by simp [separation]; ring, ⟨⟨y, hxa, ?_, ⟨c, q, hq, hqy⟩⟩⟩⟩
  change Λ b (x + z - y + y)
  simpa using hxb

/-! ### Completeness: every pair of a common supertile is derived inside the prune bound

A legal pair of tiles lies in some supertile σ^k(r). Following both tiles back to the root r of that supertile
derives the pair from the merged root by inflation children. Every intermediate pair is at distance at most
(|z| + c)/β, so the derivation stays inside any prune bound R with c ≤ (β−1)R. -/

/-- Tile `a` at position `x` in the level-`k` supertile of `r` (placed at 0): σ^{k+1}(r) subdivides σ^k(r). -/
inductive InSupertile (sys : SubstitutionData Label K) (r : Label) : ℕ → Label → K → Prop
  | root : InSupertile sys r 0 r 0
  | child (k : ℕ) (A a : Label) (x : K) (j : ℕ) (hA : (sys.word A)[j]? = some a)
      (parent : InSupertile sys r k A x) :
      InSupertile sys r (k+1) a (sys.beta*x + prefixOffset sys.length (sys.word A) j)

/-- The derivation actually searched: merged pairs and inflation children, every pair within `R`. -/
inductive RealizedWithin (sys : SubstitutionData Label K) (R : K) : Label → Label → K → Prop
  | merged (a : Label) : RealizedWithin sys R a a 0
  | child (A B a b : Label) (z : K) (j k : ℕ) (hA : (sys.word A)[j]? = some a) (hB : (sys.word B)[k]? = some b)
      (parent : RealizedWithin sys R A B z)
      (bound : |sys.beta*z + prefixOffset sys.length (sys.word B) k - prefixOffset sys.length (sys.word A) j| ≤ R) :
      RealizedWithin sys R a b (sys.beta*z + prefixOffset sys.length (sys.word B) k -
        prefixOffset sys.length (sys.word A) j)

/-- Every pair of tiles of one supertile within distance `R` is found by the bounded search. -/
theorem supertile_pair_realized (sys : SubstitutionData Label K) (beta_pos : 0 < sys.beta)
    (c R : K) (offsets : ∀ A B a b j k, (sys.word A)[j]? = some a → (sys.word B)[k]? = some b →
      |prefixOffset sys.length (sys.word B) k - prefixOffset sys.length (sys.word A) j| ≤ c)
    (margin : c ≤ (sys.beta - 1) * R) (r : Label) :
    ∀ (k : ℕ) {a b : Label} {x y : K}, InSupertile sys r k a x → InSupertile sys r k b y →
      |y - x| ≤ R → RealizedWithin sys R a b (y - x) := by
  intro k
  induction k with
  | zero =>
    intro a b x y ha hb _
    cases ha
    cases hb
    simpa using RealizedWithin.merged (sys := sys) (R := R) r
  | succ k ih =>
    intro a b x y ha hb hxy
    cases ha with
    | child _ A _ X j hA pa =>
    cases hb with
    | child _ B _ Y j' hB pb =>
    have bp : 0 < sys.beta := beta_pos
    have hoff := offsets A B a b j j' hA hB
    set δ := prefixOffset sys.length (sys.word B) j' - prefixOffset sys.length (sys.word A) j with hδ
    have split : sys.beta * Y + prefixOffset sys.length (sys.word B) j' -
        (sys.beta * X + prefixOffset sys.length (sys.word A) j) = sys.beta * (Y - X) + δ := by
      rw [hδ]; ring
    rw [split] at hxy ⊢
    -- the parent pair is within R: β|Y − X| ≤ |z| + c ≤ R + c ≤ βR
    have parent : |Y - X| ≤ R := by
      have tri : sys.beta * |Y - X| ≤ R + c := by
        have h1 : |sys.beta * (Y - X)| ≤ |sys.beta * (Y - X) + δ| + |δ| := by
          have := abs_sub (sys.beta * (Y - X) + δ) δ
          simpa using this
        rw [abs_mul, abs_of_pos bp] at h1
        linarith
      exact le_of_mul_le_mul_left (by linear_combination tri + margin) bp
    have hp := ih pa pb parent
    have eq : sys.beta * (Y - X) + prefixOffset sys.length (sys.word B) j' -
        prefixOffset sys.length (sys.word A) j = sys.beta * (Y - X) + δ := by rw [hδ]; ring
    have := RealizedWithin.child A B a b (Y - X) j j' hA hB hp (by rw [eq]; exact hxy)
    rw [eq] at this
    exact this

end PairedOccurrenceEnumeration
