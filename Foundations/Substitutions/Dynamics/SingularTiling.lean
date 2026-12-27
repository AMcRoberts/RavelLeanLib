import Foundations.Substitutions.Dynamics.UnmatchedDecay
import Foundations.Substitutions.SpectralBridge.PisotSpectrum

/-! **The singular cases in tiling-flow form.** Positive lengths at an expanding root give a physical
tiling whose translation flow carries an invariant probability measure; every closed chain is slow,
or lies over an explicit family of at least two sheets that never coincide, every column of which
holds exactly as many tiles as the family, at every depth. No determinant, Pisot property,
irreducibility or moment criterion. -/

namespace PisotSpec.SingularTiling

open PisotSpec Foundations Foundations.Substitutions.Geometry Foundations.Substitutions.Geometry.PhysicalWordRealization
open CompactOriginalPhysicalSource MeasureTheory
open ResetBranching TileChains UnmatchedDecay

variable {n : ℕ} {σ : Subst n} {β : ℝ} {ℓ : Fin n → ℝ}

/-- **Every case tiles, in tiling-flow form**: the flow has an invariant probability measure, and
each closed chain is slow or lies over the explicit singular sheets. -/
theorem tiling_flow (lengths : σ.LengthVec β ℓ) (expands : 1 < β) (a : Fin n) :
    (∃ μ : Measure (PhysicalTiling σ.img ℓ), IsProbabilityMeasure μ ∧
      ∀ t, MeasurePreserving ((physicalFlow σ.img ℓ).act t) μ μ) ∧
    ∀ X : Fin n → Lau n, bd X = 0 → Slow σ ℓ X ∨
      ∃ lo hi S, Family σ β ℓ (fun a b => a = b) lo hi S ∧ 2 ≤ S.card ∧
        ∀ m t, β^m * lo ≤ t → t < β^m * hi → (cfg σ ℓ S m t).card = S.card := by
  refine ⟨(SpectralBridge.PisotSpectrum.invariant_exists_iff lengths).mp
    ((SpectralBridge.PisotSpectrum.tiling_nonempty_iff lengths a).mpr expands), fun X closed => ?_⟩
  by_cases s : Slow σ ℓ X
  · exact Or.inl s
  · obtain ⟨k, Q, p⟩ := not_slow_iff.mp s
    exact Or.inr (persistent_sheets lengths expands closed p)


/-! ### Each sheet as a tiling

At a seam between two adjacent tiles of a sheet, the last letter of the left image and the first
letter of the right image follow a step map on letter pairs, so they repeat with some period `p`.
With period `p` the words `σ^{pq}` of the left letter are nested suffixes and those of the right
letter nested prefixes: their limit is an explicit legal bi-infinite word, `seamLabel`, and its
physical realization is a tiling in the hull, on which the translation flow acts. Recentred at the
seam, the sheet contains every tile of that tiling at every large depth. -/

section Seam

theorem seam_iter_ne_nil (lengths : σ.LengthVec β ℓ) (hb : 0 < β) (k : ℕ) (a : Fin n) :
    σ.iter k a ≠ [] := by
  intro e
  have h := σ.len_iter lengths k a
  rw [e] at h
  simp only [Subst.len, List.map_nil, List.sum_nil] at h
  linarith [mul_pos (pow_pos hb k) (lengths.1 a)]

theorem seam_img_ne_nil (lengths : σ.LengthVec β ℓ) (hb : 0 < β) (a : Fin n) : σ.img a ≠ [] := by
  have := seam_iter_ne_nil lengths hb 1 a
  simpa [Subst.iter] using this

theorem iter_eq_substituteIterate (k : ℕ) (a : Fin n) :
    σ.iter k a = Foundations.WordSubstitution.substituteIterate σ.img k a := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [Subst.iter, Foundations.WordSubstitution.substituteIterate_succ, ih]
    rfl

variable (σ) in
/-- One step along a seam: the last letter of the left image, the first of the right image. -/
def seamStep (xy : Fin n × Fin n) : Fin n × Fin n :=
  ((σ.img xy.1).reverse.headD xy.1, (σ.img xy.2).headD xy.2)

/-- The letters on both sides of a seam after `j` inflations. -/
theorem iter_seam (lengths : σ.LengthVec β ℓ) (hb : 0 < β) (x y : Fin n) (j : ℕ) :
    (∃ u, σ.iter j x = u ++ [((seamStep σ)^[j] (x, y)).1]) ∧
      ∃ v, σ.iter j y = ((seamStep σ)^[j] (x, y)).2 :: v := by
  induction j with
  | zero => exact ⟨⟨[], rfl⟩, ⟨[], rfl⟩⟩
  | succ j ih =>
    obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := ih
    rw [Function.iterate_succ_apply']
    generalize (seamStep σ)^[j] (x, y) = z at hu hv ⊢
    refine ⟨?_, ?_⟩
    · rcases List.eq_nil_or_concat (σ.img z.1) with h | ⟨w, c, hw⟩
      · exact absurd h (seam_img_ne_nil lengths hb z.1)
      · rw [List.concat_eq_append] at hw
        refine ⟨u.flatMap σ.img ++ w, ?_⟩
        rw [Subst.iter_succ, hu, List.flatMap_append, List.flatMap_singleton, hw]
        simp [seamStep, hw]
    · obtain ⟨c, w, hw⟩ := List.exists_cons_of_ne_nil (seam_img_ne_nil lengths hb z.2)
      refine ⟨w ++ v.flatMap σ.img, ?_⟩
      rw [Subst.iter_succ, hv, List.flatMap_cons, hw]
      simp [seamStep, hw]

/-- **The seam letters repeat.** -/
theorem seam_period (xy : Fin n × Fin n) :
    ∃ j p, 0 < p ∧ (seamStep σ)^[p] ((seamStep σ)^[j] xy) = (seamStep σ)^[j] xy := by
  obtain ⟨a, b, ne, e⟩ := Finite.exists_ne_map_eq_of_infinite fun j : ℕ => (seamStep σ)^[j] xy
  rcases lt_or_gt_of_ne ne with h | h
  · refine ⟨a, b - a, by omega, ?_⟩
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel h.le]
    exact e.symm
  · refine ⟨b, a - b, by omega, ?_⟩
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel h.le]
    exact e

variable {p : ℕ} {x0 y0 : Fin n} {u v : List (Fin n)}

theorem right_prefix (hv : σ.iter p y0 = y0 :: v) (q : ℕ) :
    σ.iter (p*q) y0 <+: σ.iter (p*(q+1)) y0 := by
  rw [show p*(q+1) = p + p*q by ring, Subst.iter_add, hv, List.flatMap_cons]
  exact List.prefix_append _ _

theorem left_suffix (hu : σ.iter p x0 = u ++ [x0]) (q : ℕ) :
    σ.iter (p*q) x0 <:+ σ.iter (p*(q+1)) x0 := by
  rw [show p*(q+1) = p + p*q by ring, Subst.iter_add, hu, List.flatMap_append, List.flatMap_singleton]
  exact List.suffix_append _ _

theorem right_prefix_mono (hv : σ.iter p y0 = y0 :: v) {q Q : ℕ} (h : q ≤ Q) :
    σ.iter (p*q) y0 <+: σ.iter (p*Q) y0 := by
  induction Q, h using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ Q _ ih => exact ih.trans (right_prefix hv Q)

theorem left_suffix_mono (hu : σ.iter p x0 = u ++ [x0]) {q Q : ℕ} (h : q ≤ Q) :
    σ.iter (p*q) x0 <:+ σ.iter (p*Q) x0 := by
  induction Q, h using Nat.le_induction with
  | base => exact List.suffix_refl _
  | succ Q _ ih => exact ih.trans (left_suffix hu Q)

theorem right_length (lengths : σ.LengthVec β ℓ) (expands : 1 < β) (hp : 0 < p)
    (hv : σ.iter p y0 = y0 :: v) (q : ℕ) : q + 1 ≤ (σ.iter (p*q) y0).length := by
  have hb := zero_lt_one.trans expands
  have vne : v ≠ [] := by
    rintro rfl
    have h := σ.len_iter lengths p y0
    rw [hv] at h
    simp only [Subst.len, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h
    have := one_lt_pow₀ expands hp.ne'
    exact lt_irrefl (0:ℝ) (by linear_combination mul_lt_mul_of_pos_right this (lengths.1 y0) - h)
  obtain ⟨c, w, rfl⟩ := List.exists_cons_of_ne_nil vne
  induction q with
  | zero => simp [Subst.iter]
  | succ q ih =>
    have e : (σ.iter (p*(q+1)) y0).length = (σ.iter (p*q) y0).length + (σ.iter (p*q) c).length +
        (w.flatMap (σ.iter (p*q))).length := by
      rw [show p*(q+1) = p + p*q by ring, Subst.iter_add, hv]
      simp only [List.flatMap_cons, List.length_append]
      omega
    have := List.length_pos_of_ne_nil (seam_iter_ne_nil lengths hb (p*q) c)
    omega

theorem left_length (lengths : σ.LengthVec β ℓ) (expands : 1 < β) (hp : 0 < p)
    (hu : σ.iter p x0 = u ++ [x0]) (q : ℕ) : q + 1 ≤ (σ.iter (p*q) x0).length := by
  have hb := zero_lt_one.trans expands
  have une : u ≠ [] := by
    rintro rfl
    have h := σ.len_iter lengths p x0
    rw [hu] at h
    simp only [Subst.len, List.nil_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero] at h
    have := one_lt_pow₀ expands hp.ne'
    exact lt_irrefl (0:ℝ) (by linear_combination mul_lt_mul_of_pos_right this (lengths.1 x0) - h)
  obtain ⟨c, w, rfl⟩ := List.exists_cons_of_ne_nil une
  induction q with
  | zero => simp [Subst.iter]
  | succ q ih =>
    have e : (σ.iter (p*(q+1)) x0).length = (σ.iter (p*q) c).length +
        (w.flatMap (σ.iter (p*q))).length + (σ.iter (p*q) x0).length := by
      rw [show p*(q+1) = p + p*q by ring, Subst.iter_add, hu]
      simp only [List.cons_append, List.flatMap_cons, List.flatMap_append, List.flatMap_singleton,
        List.flatMap_nil, List.append_nil, List.length_append]
      omega
    have := List.length_pos_of_ne_nil (seam_iter_ne_nil lengths hb (p*q) c)
    omega

variable (σ) in
/-- The right half of the seam word: the common prefix of the words `σ^{pq}(y₀)`. -/
def seamRight (p : ℕ) (y0 : Fin n) (i : ℕ) : Fin n := (σ.iter (p*(i+1)) y0).getD i y0

variable (σ) in
/-- The left half of the seam word, read leftwards: the common suffix of the words `σ^{pq}(x₀)`. -/
def seamLeft (p : ℕ) (x0 : Fin n) (i : ℕ) : Fin n := (σ.iter (p*(i+1)) x0).reverse.getD i x0

variable (σ) in
/-- **The seam word**, an explicit bi-infinite word. -/
def seamLabel (p : ℕ) (x0 y0 : Fin n) : ℤ → Fin n
  | Int.ofNat i => seamRight σ p y0 i
  | Int.negSucc i => seamLeft σ p x0 i

theorem getD_of_lt {l : List (Fin n)} {i : ℕ} {d : Fin n} (h : i < l.length) : l.getD i d = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]

theorem seamRight_eq (lengths : σ.LengthVec β ℓ) (expands : 1 < β) (hp : 0 < p)
    (hv : σ.iter p y0 = y0 :: v) {i q : ℕ} (h : i < (σ.iter (p*q) y0).length) :
    seamRight σ p y0 i = (σ.iter (p*q) y0)[i] := by
  have hi : i < (σ.iter (p*(i+1)) y0).length := by
    have := right_length lengths expands hp hv (i+1)
    omega
  unfold seamRight
  rw [getD_of_lt hi]
  rcases le_total (i+1) q with hq | hq
  · exact (right_prefix_mono hv hq).getElem hi
  · exact ((right_prefix_mono hv hq).getElem h).symm

theorem seamLeft_eq (lengths : σ.LengthVec β ℓ) (expands : 1 < β) (hp : 0 < p)
    (hu : σ.iter p x0 = u ++ [x0]) {i q : ℕ} (h : i < (σ.iter (p*q) x0).length) :
    seamLeft σ p x0 i = (σ.iter (p*q) x0).reverse[i]'(by rw [List.length_reverse]; exact h) := by
  have hi : i < (σ.iter (p*(i+1)) x0).reverse.length := by
    rw [List.length_reverse]
    have := left_length lengths expands hp hu (i+1)
    omega
  unfold seamLeft
  rw [getD_of_lt hi]
  rcases le_total (i+1) q with hq | hq
  · exact (List.reverse_prefix.mpr (left_suffix_mono hu hq)).getElem hi
  · exact ((List.reverse_prefix.mpr (left_suffix_mono hu hq)).getElem
      (by rw [List.length_reverse]; exact h)).symm

/-- The seam word read inside `σ^{pQ}(x₀) σ^{pQ}(y₀)`. -/
theorem seamLabel_append (lengths : σ.LengthVec β ℓ) (expands : 1 < β) (hp : 0 < p)
    (hu : σ.iter p x0 = u ++ [x0]) (hv : σ.iter p y0 = y0 :: v) (Q t : ℕ) (k : ℤ)
    (hk : k + (σ.iter (p*Q) x0).length = t)
    (ht : t < (σ.iter (p*Q) x0).length + (σ.iter (p*Q) y0).length) :
    seamLabel σ p x0 y0 k =
      (σ.iter (p*Q) x0 ++ σ.iter (p*Q) y0)[t]'(by rw [List.length_append]; exact ht) := by
  rw [List.getElem_append]
  rcases lt_or_ge k 0 with k0 | k0
  · obtain ⟨s, rfl⟩ := Int.eq_negSucc_of_lt_zero k0
    rw [Int.negSucc_eq] at hk
    have tl : t < (σ.iter (p*Q) x0).length := by omega
    rw [dif_pos tl]
    show seamLeft σ p x0 s = _
    rw [seamLeft_eq lengths expands hp hu (q := Q) (by omega), List.getElem_reverse]
    congr 1
    omega
  · obtain ⟨s, rfl⟩ := Int.eq_ofNat_of_zero_le k0
    have tl : ¬ t < (σ.iter (p*Q) x0).length := by omega
    rw [dif_neg tl]
    show seamRight σ p y0 s = _
    rw [seamRight_eq lengths expands hp hv (q := Q) (by omega)]
    congr 1
    omega

theorem seam_window (lengths : σ.LengthVec β ℓ) (expands : 1 < β) (hp : 0 < p)
    (hu : σ.iter p x0 = u ++ [x0]) (hv : σ.iter p y0 = y0 :: v) (i : ℤ) (N : ℕ) :
    (List.range N).map (fun j : ℕ => seamLabel σ p x0 y0 (i + j)) <:+:
      σ.iter (p*(i.natAbs + N)) x0 ++ σ.iter (p*(i.natAbs + N)) y0 := by
  have hL := left_length lengths expands hp hu (i.natAbs + N)
  have hR := right_length lengths expands hp hv (i.natAbs + N)
  obtain ⟨d, hd⟩ : ∃ d : ℕ, (d : ℤ) = i + (σ.iter (p*(i.natAbs + N)) x0).length :=
    ⟨(i + (σ.iter (p*(i.natAbs + N)) x0).length).toNat, Int.toNat_of_nonneg (by omega)⟩
  have e : (List.range N).map (fun j : ℕ => seamLabel σ p x0 y0 (i + j)) =
      ((σ.iter (p*(i.natAbs + N)) x0 ++ σ.iter (p*(i.natAbs + N)) y0).drop d).take N := by
    apply List.ext_getElem
    · simp only [List.length_map, List.length_range, List.length_take, List.length_drop,
        List.length_append]
      omega
    · intro j h₁ h₂
      simp only [List.length_map, List.length_range] at h₁
      simp only [List.getElem_map, List.getElem_range, List.getElem_take, List.getElem_drop]
      exact seamLabel_append lengths expands hp hu hv _ (d + j) (i + j) (by push_cast; omega)
        (by omega)
  rw [e]
  exact (List.take_prefix N _).isInfix.trans (List.drop_suffix d _).isInfix

/-- **The seam word is legal**: every window lies in an iterate. -/
theorem seam_legal (lengths : σ.LengthVec β ℓ) (expands : 1 < β) (hp : 0 < p)
    (hu : σ.iter p x0 = u ++ [x0]) (hv : σ.iter p y0 = y0 :: v) {K : ℕ} {r : Fin n}
    (adj : [x0, y0] <:+: σ.iter K r) (i : ℤ) (N : ℕ) :
    LegalWord σ.img ((List.range N).map fun j : ℕ => seamLabel σ p x0 y0 (i + j)) := by
  refine ⟨K + p*(i.natAbs + N), r, ?_⟩
  rw [← iter_eq_substituteIterate, Subst.iter_add]
  refine (seam_window lengths expands hp hu hv i N).trans ?_
  obtain ⟨s, t, hst⟩ := adj
  rw [← hst]
  simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  exact ⟨s.flatMap (σ.iter (p*(i.natAbs + N))), t.flatMap (σ.iter (p*(i.natAbs + N))),
    by simp only [List.append_assoc]⟩

variable (σ) in
/-- The seam word as a legal bi-infinite word. -/
def seamWord (lengths : σ.LengthVec β ℓ) (expands : 1 < β) (hp : 0 < p)
    (hu : σ.iter p x0 = u ++ [x0]) (hv : σ.iter p y0 = y0 :: v) {K : ℕ} {r : Fin n}
    (adj : [x0, y0] <:+: σ.iter K r) : LegalBiInfiniteWord σ.img :=
  ⟨seamLabel σ p x0 y0, seam_legal lengths expands hp hu hv adj⟩

theorem forwardMass_seam (lengths : σ.LengthVec β ℓ) (expands : 1 < β) (hp : 0 < p)
    (hv : σ.iter p y0 = y0 :: v) (Q : ℕ) :
    ∀ i ≤ (σ.iter (p*Q) y0).length,
      forwardMass ℓ (seamLabel σ p x0 y0) i = Subst.pos ℓ (σ.iter (p*Q) y0) i := by
  intro i
  induction i with
  | zero => intro _; simp [forwardMass, Subst.pos_zero]
  | succ i ih =>
    intro h
    rw [forwardMass, ih (by omega), Subst.pos_succ ℓ _ i (by omega)]
    congr 1
    exact congrArg ℓ (seamRight_eq lengths expands hp hv (by omega))

theorem backwardMass_seam (lengths : σ.LengthVec β ℓ) (expands : 1 < β) (hp : 0 < p)
    (hu : σ.iter p x0 = u ++ [x0]) (Q : ℕ) :
    ∀ s ≤ (σ.iter (p*Q) x0).length,
      backwardMass ℓ (seamLabel σ p x0 y0) s =
        Subst.len ℓ (σ.iter (p*Q) x0) - Subst.pos ℓ (σ.iter (p*Q) x0) ((σ.iter (p*Q) x0).length - s) := by
  intro s
  induction s with
  | zero => intro _; simp [backwardMass, Subst.pos_length]
  | succ s ih =>
    intro h
    have e : (σ.iter (p*Q) x0).length - s = ((σ.iter (p*Q) x0).length - (s+1)) + 1 := by omega
    rw [backwardMass, ih (by omega), e, Subst.pos_succ ℓ _ _ (by omega)]
    have lab : seamLabel σ p x0 y0 (-((s : ℤ) + 1)) = seamLeft σ p x0 s := rfl
    rw [lab, seamLeft_eq lengths expands hp hu (q := Q) (by omega), List.getElem_reverse]
    have i₁ : (σ.iter (p*Q) x0).length - 1 - s = (σ.iter (p*Q) x0).length - (s+1) := by omega
    simp only [i₁]
    ring

end Seam


section SeamSheet

variable {p : ℕ} {x0 y0 : Fin n} {u v : List (Fin n)}

variable (σ) in
/-- The seam word realized physically, origin at the seam. -/
noncomputable def seamConfig (lengths : σ.LengthVec β ℓ) (expands : 1 < β) (hp : 0 < p)
    (hu : σ.iter p x0 = u ++ [x0]) (hv : σ.iter p y0 = y0 :: v) {K : ℕ} {r : Fin n}
    (adj : [x0, y0] <:+: σ.iter K r) : Configuration σ.img ℓ :=
  realizeWord σ.img ℓ lengths.1 (seamWord σ lengths expands hp hu hv adj) 0

theorem seam_right_tiles (lengths : σ.LengthVec β ℓ) (expands : 1 < β) (hp : 0 < p)
    (hv : σ.iter p y0 = y0 :: v) {Ys : Tile n} (hY : Ys.1 = y0) (Q i : ℕ)
    (hi : i < (σ.iter (p*Q) y0).length) :
    ∃ A, Below σ (p*Q) Ys A ∧ A.1 = seamLabel σ p x0 y0 i ∧
      lft ℓ A = β^(p*Q) * lft ℓ Ys + forwardMass ℓ (seamLabel σ p x0 y0) i := by
  subst hY
  refine ⟨_, ⟨i, hi, rfl⟩, (seamRight_eq lengths expands hp hv hi).symm, ?_⟩
  rw [lft_index lengths, forwardMass_seam lengths expands hp hv Q i hi.le]

theorem seam_left_tiles (lengths : σ.LengthVec β ℓ) (expands : 1 < β) (hp : 0 < p)
    (hu : σ.iter p x0 = u ++ [x0]) {Xs : Tile n} (hX : Xs.1 = x0) (Q t : ℕ)
    (ht : t < (σ.iter (p*Q) x0).length) :
    ∃ A, Below σ (p*Q) Xs A ∧ A.1 = seamLabel σ p x0 y0 (Int.negSucc t) ∧
      lft ℓ A = β^(p*Q) * rgt ℓ Xs - backwardMass ℓ (seamLabel σ p x0 y0) (t+1) := by
  subst hX
  have hidx : (σ.iter (p*Q) Xs.1).length - 1 - t < (σ.iter (p*Q) Xs.1).length := by omega
  refine ⟨_, ⟨_, hidx, rfl⟩, ?_, ?_⟩
  · show _ = seamLeft σ p Xs.1 t
    rw [seamLeft_eq lengths expands hp hu (q := Q) ht, List.getElem_reverse]
  · rw [lft_index lengths, backwardMass_seam lengths expands hp hu Q (t+1) (by omega)]
    have hlen := σ.len_iter lengths (p*Q) Xs.1
    have e : (σ.iter (p*Q) Xs.1).length - (t+1) = (σ.iter (p*Q) Xs.1).length - 1 - t := by omega
    rw [e, hlen]
    simp only [rgt, lft]
    ring

/-- **The sheet at its seam is the seam tiling.** Between two adjacent tiles `Xs | Ys`, every tile of
the seam configuration with index of size at most `Q` is, at depth `pQ`, a tile of their images, at
the same letter and at the same place relative to the inflated seam. -/
theorem seam_tiling (lengths : σ.LengthVec β ℓ) (expands : 1 < β) (hp : 0 < p)
    (hu : σ.iter p x0 = u ++ [x0]) (hv : σ.iter p y0 = y0 :: v) {K : ℕ} {r : Fin n}
    (adj : [x0, y0] <:+: σ.iter K r) {Xs Ys : Tile n} (hX : Xs.1 = x0) (hY : Ys.1 = y0)
    (adjacent : rgt ℓ Xs = lft ℓ Ys) (Q : ℕ) (k : ℤ) (hk : k.natAbs ≤ Q) :
    ∃ A, (Below σ (p*Q) Xs A ∨ Below σ (p*Q) Ys A) ∧
      A.1 = (seamConfig σ lengths expands hp hu hv adj).label k ∧
      lft ℓ A = β^(p*Q) * lft ℓ Ys + (seamConfig σ lengths expands hp hu hv adj).endpoint k := by
  rcases lt_or_ge k 0 with k0 | k0
  · obtain ⟨t, rfl⟩ := Int.eq_negSucc_of_lt_zero k0
    have hL := left_length lengths expands hp hu Q
    have ht : t < (σ.iter (p*Q) x0).length := by
      simp only [Int.natAbs_negSucc] at hk
      omega
    obtain ⟨A, b, l, e⟩ := seam_left_tiles (y0 := y0) lengths expands hp hu hX Q t ht
    refine ⟨A, Or.inl b, l, ?_⟩
    rw [e, adjacent]
    show _ = _ + (0 - backwardMass ℓ (seamLabel σ p x0 y0) (t+1))
    ring
  · obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le k0
    have hR := right_length lengths expands hp hv Q
    have hi : i < (σ.iter (p*Q) y0).length := by
      simp only [Int.natAbs_natCast] at hk
      omega
    obtain ⟨A, b, l, e⟩ := seam_right_tiles (x0 := x0) lengths expands hp hv hY Q i hi
    refine ⟨A, Or.inr b, l, ?_⟩
    rw [e]
    show _ = _ + (0 + forwardMass ℓ (seamLabel σ p x0 y0) i)
    ring

/-- **Each sheet is a tiling.** Every member of a family has, inside the window, a seam at which
its images converge exactly to a legal bi-infinite tiling: at every depth `m + J + pQ` the sheet
carries every tile of that tiling of index at most `Q`, recentred at the inflated seam. -/
theorem sheet_tiling (lengths : σ.LengthVec β ℓ) (expands : 1 < β) {lo hi : ℝ} {S : Finset (Tile n)}
    (F : Family σ β ℓ (fun a b => a = b) lo hi S) {P : Tile n} (hP : P ∈ S) :
    ∃ (m J p : ℕ) (b : ℝ) (C : Configuration σ.img ℓ), β^m * lo < b ∧ b < β^m * hi ∧ 0 < p ∧
      ∀ Q (k : ℤ), k.natAbs ≤ Q → ∃ A, Below σ (m + J + p*Q) P A ∧ A.1 = C.label k ∧
        lft ℓ A = β^(J + p*Q) * b + C.endpoint k := by
  classical
  have hb := zero_lt_one.trans expands
  obtain ⟨i₁, i₂⟩ := F.inside P hP
  have room := F.room
  obtain ⟨δ, δ0, hδ⟩ : ∃ δ : ℝ, 0 < δ ∧ lo + δ + δ < hi - δ :=
    ⟨(hi - lo) / 4, by linarith, by linarith⟩
  obtain ⟨m, hm⟩ : ∃ m : ℕ, (2 * ∑ x, ℓ x) / δ < β^m := pow_unbounded_of_one_lt _ expands
  have pm := pow_pos hb m
  have gap : β^m * (lo + δ) + 2 * ∑ x, ℓ x < β^m * (hi - δ) := by
    rw [div_lt_iff₀ δ0] at hm
    linear_combination hm + mul_le_mul_of_nonneg_left hδ.le pm.le
  obtain ⟨R, bR, lR, rR⟩ := below_within lengths (m := m) (Q := P) (a := β^m * (lo + δ))
    (b := β^m * (hi - δ)) (mul_le_mul_of_nonneg_left (by linarith) pm.le)
    (mul_le_mul_of_nonneg_left (by linarith) pm.le) gap
  obtain ⟨i, hi', hR⟩ := id bR
  have lRi : lft ℓ R = β^m * lft ℓ P + Subst.pos ℓ (σ.iter m P.1) i := by rw [hR, lft_index lengths]
  have hR1 : R.1 = (σ.iter m P.1)[i] := by rw [hR]
  have rRi : rgt ℓ R = β^m * lft ℓ P + Subst.pos ℓ (σ.iter m P.1) (i+1) := by
    rw [Subst.pos_succ ℓ _ i hi', ← add_assoc, ← lRi, ← hR1]
    rfl
  have h1 : i + 1 < (σ.iter m P.1).length := by
    by_contra h
    have e : i + 1 = (σ.iter m P.1).length := by omega
    rw [e, Subst.pos_length, σ.len_iter lengths] at rRi
    have : rgt ℓ R = β^m * rgt ℓ P := by rw [rRi]; simp only [rgt, lft]; ring
    exact lt_irrefl (0:ℝ) (by linear_combination - this + rR + mul_le_mul_of_nonneg_left i₂ pm.le + mul_pos pm δ0)
  obtain ⟨Y, bY, lY, hY1⟩ : ∃ Y, Below σ m P Y ∧
      lft ℓ Y = β^m * lft ℓ P + Subst.pos ℓ (σ.iter m P.1) (i+1) ∧ Y.1 = (σ.iter m P.1)[i+1] :=
    ⟨_, ⟨i+1, h1, rfl⟩, lft_index lengths m P (i+1) _, rfl⟩
  have adjRY : rgt ℓ R = lft ℓ Y := by rw [rRi, lY]
  -- the seam letters and their period
  obtain ⟨J, p, hp, per⟩ := seam_period (σ := σ) (R.1, Y.1)
  set z := (seamStep σ)^[J] (R.1, Y.1) with hz
  obtain ⟨⟨u', hu'⟩, ⟨v', hv'⟩⟩ := iter_seam lengths hb R.1 Y.1 J
  rw [← hz] at hu' hv'
  obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := iter_seam lengths hb z.1 z.2 p
  rw [Prod.mk.eta, per] at hu hv
  have adj : [z.1, z.2] <:+: σ.iter (m + J) P.1 := by
    rw [Subst.iter_add, ← List.take_append_drop i (σ.iter m P.1), List.drop_eq_getElem_cons hi',
      List.drop_eq_getElem_cons h1, ← hR1, ← hY1]
    simp only [List.flatMap_append, List.flatMap_cons, hu', hv']
    exact ⟨(List.take i (σ.iter m P.1)).flatMap (σ.iter J) ++ u',
      v' ++ (List.drop (i + 1 + 1) (σ.iter m P.1)).flatMap (σ.iter J), by simp⟩
  -- the two tiles at the seam at depth `m + J`
  have hlast : u'.length < (σ.iter J R.1).length := by rw [hu']; simp
  obtain ⟨Xs, bXs, rXs, hXs⟩ : ∃ Xs, Below σ J R Xs ∧ rgt ℓ Xs = β^J * rgt ℓ R ∧ Xs.1 = z.1 := by
    refine ⟨_, ⟨u'.length, hlast, rfl⟩, ?_, by simp [hu']⟩
    have lx := lft_index lengths J R u'.length ((σ.iter J R.1)[u'.length])
    have ps := Subst.pos_succ ℓ (σ.iter J R.1) u'.length hlast
    have pl : u'.length + 1 = (σ.iter J R.1).length := by rw [hu']; simp
    rw [pl, Subst.pos_length, σ.len_iter lengths] at ps
    show lft ℓ _ + ℓ _ = _
    rw [lx]
    simp only [rgt, lft] at ps ⊢
    linarith
  have hfirst : 0 < (σ.iter J Y.1).length := by rw [hv']; simp
  obtain ⟨Ys, bYs, lYs, hYs⟩ : ∃ Ys, Below σ J Y Ys ∧ lft ℓ Ys = β^J * lft ℓ Y ∧ Ys.1 = z.2 := by
    refine ⟨_, ⟨0, hfirst, rfl⟩, ?_, by simp [hv']⟩
    rw [lft_index lengths, Subst.pos_zero, add_zero]
  have adjXY : rgt ℓ Xs = lft ℓ Ys := by rw [rXs, lYs, adjRY]
  refine ⟨m, J, p, rgt ℓ R, seamConfig σ lengths expands hp hu hv adj, ?_, ?_, hp, ?_⟩
  · have := mul_lt_mul_of_pos_left (show lo < lo + δ by linarith) pm
    have := lft_lt_rgt lengths R
    linarith
  · have := mul_lt_mul_of_pos_left (show hi - δ < hi by linarith) pm
    linarith
  · intro Q k hk
    obtain ⟨A, hA, l, e⟩ := seam_tiling lengths expands hp hu hv adj hXs hYs adjXY Q k hk
    refine ⟨A, ?_, l, ?_⟩
    · rcases hA with hA | hA
      · exact below_trans (below_trans bR bXs) hA
      · exact below_trans (below_trans bY bYs) hA
    · rw [e, lYs, ← adjRY, pow_add]
      ring

end SeamSheet

/-- **The singular cases as tilings, in tiling-flow form.** The tiling flow carries an invariant
probability measure; every closed chain is slow, or it lies over an explicit family of at least two
sheets that never coincide, each column of which holds exactly as many tiles as the family, and each
sheet of which converges exactly, at a seam inside the window, to a legal bi-infinite tiling of the
hull. No determinant, Pisot property, irreducibility or moment criterion. -/
theorem singular_tiling_flow (lengths : σ.LengthVec β ℓ) (expands : 1 < β) (a : Fin n) :
    (∃ μ : Measure (PhysicalTiling σ.img ℓ), IsProbabilityMeasure μ ∧
      ∀ t, MeasurePreserving ((physicalFlow σ.img ℓ).act t) μ μ) ∧
    ∀ X : Fin n → Lau n, bd X = 0 → Slow σ ℓ X ∨
      ∃ lo hi S, Family σ β ℓ (fun a b => a = b) lo hi S ∧ 2 ≤ S.card ∧
        (∀ m t, β^m * lo ≤ t → t < β^m * hi → (cfg σ ℓ S m t).card = S.card) ∧
        ∀ P ∈ S, ∃ (m J p : ℕ) (b : ℝ) (C : Configuration σ.img ℓ), β^m * lo < b ∧ b < β^m * hi ∧
          0 < p ∧ ∀ Q (k : ℤ), k.natAbs ≤ Q → ∃ A, Below σ (m + J + p*Q) P A ∧ A.1 = C.label k ∧
            lft ℓ A = β^(J + p*Q) * b + C.endpoint k := by
  refine ⟨(tiling_flow lengths expands a).1, fun X closed => ?_⟩
  rcases (tiling_flow lengths expands a).2 X closed with s | ⟨lo, hi, S, F, two, col⟩
  · exact Or.inl s
  · exact Or.inr ⟨lo, hi, S, F, two, col, fun P hP => sheet_tiling lengths expands F hP⟩


section Exchange
open Subst Matrix

/-- The exchange chain of two words with equal letter counts is closed. -/
theorem exchange_closed {u v : List (Fin n)} (balanced : ab u = ab v) (D : Fin n → ℤ) :
    bd (chain u D - chain v D) = 0 := by
  rw [bd_sub, bd_chain, bd_chain, balanced, sub_self]

/-- **Exact coincidence of the refined reads.** On a cleared window the two refined words carry
the same multiplicity at every tile meeting the window. -/
theorem refined_reads_eq {u v : List (Fin n)} {D : Fin n → ℤ} {m : ℕ} {lo up : ℝ}
    (h : Cleared ℓ (infl σ m (chain u D - chain v D)) lo up) (T : Tile n)
    (l : lo < rgt ℓ T) (r : lft ℓ T < up) :
    coef (chain (u.flatMap (σ.iter m)) ((σ.mat^m) *ᵥ D)) T =
      coef (chain (v.flatMap (σ.iter m)) ((σ.mat^m) *ᵥ D)) T := by
  rw [infl_sub, infl_chain, infl_chain] at h
  by_contra ne
  have nz : coef (chain (u.flatMap (σ.iter m)) ((σ.mat^m) *ᵥ D) -
      chain (v.flatMap (σ.iter m)) ((σ.mat^m) *ᵥ D)) T ≠ 0 := by
    intro h0; apply ne; simp only [sub_eq_add_neg, coef_add, coef_neg] at h0; omega
  rcases h T nz with c | c <;> linarith

/-- **The exchange, exactly.** For two words with equal letter counts, either below every placed
tile some descendant window carries identical refined reads, or the exchange is singular: at
least two permanently distinct sheets with exact column counts, each realized by a legal tiling. -/
theorem exchange_exact (lengths : σ.LengthVec β ℓ) (expands : 1 < β) (a : Fin n)
    {u v : List (Fin n)} (balanced : ab u = ab v) (D : Fin n → ℤ) :
    (∀ k (Q : Tile n), ∃ j R, Below σ j Q R ∧ ∀ T : Tile n, lft ℓ R < rgt ℓ T → lft ℓ T < rgt ℓ R →
      coef (chain (u.flatMap (σ.iter (k+j))) ((σ.mat^(k+j)) *ᵥ D)) T =
        coef (chain (v.flatMap (σ.iter (k+j))) ((σ.mat^(k+j)) *ᵥ D)) T) ∨
    ∃ lo hi S, Family σ β ℓ (fun a b => a = b) lo hi S ∧ 2 ≤ S.card ∧
      (∀ m t, β^m * lo ≤ t → t < β^m * hi → (cfg σ ℓ S m t).card = S.card) ∧
      ∀ P ∈ S, ∃ (m J p : ℕ) (b : ℝ) (C : Configuration σ.img ℓ), β^m * lo < b ∧ b < β^m * hi ∧
        0 < p ∧ ∀ Q (k : ℤ), k.natAbs ≤ Q → ∃ A, Below σ (m + J + p*Q) P A ∧ A.1 = C.label k ∧
          lft ℓ A = β^(J + p*Q) * b + C.endpoint k := by
  rcases (singular_tiling_flow lengths expands a).2 _ (exchange_closed balanced D) with s | sing
  · left
    intro k Q
    obtain ⟨j, R, below, cl⟩ := s k Q
    exact ⟨j, R, below, fun T l r => refined_reads_eq cl T l r⟩
  · exact Or.inr sing

end Exchange

section Segments
open Subst Matrix OrderedResidueSupport

theorem sum_ab (w : List (Fin n)) : ∑ a, ab w a = w.length := by
  induction w with
  | nil => simp [ab_nil]
  | cons x w ih =>
    rw [ab_cons]
    simp only [Pi.add_apply, Finset.sum_add_distrib, ih, Finset.sum_pi_single', Finset.mem_univ,
      if_true, List.length_cons]
    push_cast; ring

/-- The total count of a prefix is its length. -/
theorem sum_cut (w : List (Fin n)) {i : ℕ} (hi : i ≤ w.length) : ∑ a, cut w i a = i := by
  unfold cut
  rw [sum_ab, List.length_take, min_eq_left hi]

/-- The tiles of a literal word are distinct: the index is the total count of the position. -/
theorem tile_inj (u : List (Fin n)) (D : Fin n → ℤ) :
    Function.Injective fun j : Fin u.length => ((u[j], D + cut u j) : Tile n) := by
  intro i j h
  have h2 := congrArg (fun A : Tile n => ∑ a, (A.2 - D) a) h
  simp only [add_sub_cancel_left] at h2
  rw [sum_cut u i.2.le, sum_cut u j.2.le] at h2
  exact Fin.ext (by exact_mod_cast h2)

/-- The tiles of a word started at `D`. -/
noncomputable def tiles (u : List (Fin n)) (D : Fin n → ℤ) : Finset (Tile n) :=
  open Classical in Finset.univ.image fun j : Fin u.length => ((u[j], D + cut u j) : Tile n)

theorem chain_eq_chi (u : List (Fin n)) (D : Fin n → ℤ) : chain u D = chi (tiles u D) := by
  classical
  rw [chain_sum, chi, tiles, Finset.sum_image fun i _ j _ h => tile_inj u D h]

/-- **Same edge at the same index.** If the difference of two word chains is cleared on a
window, every occurrence of the first word meeting the window is the occurrence of the second
word at the same index. -/
theorem cleared_same_edge {u v : List (Fin n)} {D : Fin n → ℤ} {lo up : ℝ}
    (h : Cleared ℓ (chain u D - chain v D) lo up) {i : ℕ} (hu : i < u.length)
    (l : lo < rgt ℓ (u[i], D + cut u i)) (r : lft ℓ (u[i], D + cut u i) < up) :
    ∃ hv : i < v.length, v[i] = u[i] ∧ cut v i = cut u i := by
  classical
  have zero : coef (chain u D - chain v D) (u[i], D + cut u i) = 0 := by
    by_contra nz
    rcases h _ nz with c | c <;> linarith
  have mu : ((u[i], D + cut u i) : Tile n) ∈ tiles u D := by
    unfold tiles
    exact Finset.mem_image.mpr ⟨⟨i, hu⟩, Finset.mem_univ _, rfl⟩
  have one : coef (chain u D) (u[i], D + cut u i) = 1 := by
    rw [chain_eq_chi, coef_chi, if_pos mu]
  have mem : ((u[i], D + cut u i) : Tile n) ∈ tiles v D := by
    have e : coef (chain v D) (u[i], D + cut u i) = 1 := by
      simp only [sub_eq_add_neg, coef_add, coef_neg] at zero
      omega
    rw [chain_eq_chi, coef_chi] at e
    by_contra nm
    rw [if_neg nm] at e
    exact absurd e (by decide)
  obtain ⟨j, _, e⟩ := Finset.mem_image.mp mem
  have e1 : v[j] = u[i] := congrArg Prod.fst e
  have c : cut v j = cut u i := add_left_cancel (congrArg Prod.snd e)
  have ij : (j : ℕ) = i := by
    have s : ∑ a, cut v j a = ∑ a, cut u i a := by rw [c]
    rw [sum_cut v j.2.le, sum_cut u hu.le] at s
    exact_mod_cast s
  have hv : i < v.length := ij ▸ j.2
  refine ⟨hv, ?_, ?_⟩
  · have : v[i] = v[(j : ℕ)] := by simp [ij]
    rw [this]; exact e1
  · calc cut v i = cut v j := by rw [ij]
      _ = cut u i := c

/-- **Identical refined segment.** A run of consecutive occurrences meeting a cleared window is
the same subword in both words, started at the same vertex. -/
theorem cleared_segment {u v : List (Fin n)} {D : Fin n → ℤ} {lo up : ℝ}
    (h : Cleared ℓ (chain u D - chain v D) lo up) {i₀ i₁ : ℕ} (lt : i₀ < i₁) (le : i₁ ≤ u.length)
    (meets : ∀ i (hu : i < u.length), i₀ ≤ i → i < i₁ →
      lo < rgt ℓ (u[i], D + cut u i) ∧ lft ℓ (u[i], D + cut u i) < up) :
    (u.take i₁).drop i₀ = (v.take i₁).drop i₀ ∧ cut v i₀ = cut u i₀ := by
  have edge (i) (a : i₀ ≤ i) (b : i < i₁) :=
    cleared_same_edge h (by omega : i < u.length) (meets i (by omega) a b).1 (meets i (by omega) a b).2
  obtain ⟨hv₁, -, -⟩ := edge (i₁ - 1) (by omega) (by omega)
  refine ⟨List.ext_getElem (by simp; omega) fun k hk₁ hk₂ => ?_, (edge i₀ le_rfl lt).2.2⟩
  simp only [List.length_drop, List.length_take] at hk₁
  simp only [List.getElem_drop, List.getElem_take]
  obtain ⟨_, e, -⟩ := edge (i₀ + k) (by omega) (by omega)
  exact e.symm

variable (σ β ℓ) in
/-- **The exchange read exactly.** For two words with equal letter counts, either below every
placed tile some descendant window is read identically by the two refined words, as the same
subword from the same vertex over every run of occurrences meeting it, or the exchange is
singular: at least two permanently distinct sheets with exact column counts, each a legal tiling. -/
def ExactExchange (u v : List (Fin n)) (D : Fin n → ℤ) : Prop :=
    (∀ k (Q : Tile n), ∃ j R, Below σ j Q R ∧
      ∀ i₀ i₁, i₀ < i₁ → i₁ ≤ (u.flatMap (σ.iter (k+j))).length →
        (∀ i (hu : i < (u.flatMap (σ.iter (k+j))).length), i₀ ≤ i → i < i₁ →
          lft ℓ R < rgt ℓ ((u.flatMap (σ.iter (k+j)))[i],
            (σ.mat^(k+j)) *ᵥ D + cut (u.flatMap (σ.iter (k+j))) i) ∧
          lft ℓ ((u.flatMap (σ.iter (k+j)))[i],
            (σ.mat^(k+j)) *ᵥ D + cut (u.flatMap (σ.iter (k+j))) i) < rgt ℓ R) →
        ((u.flatMap (σ.iter (k+j))).take i₁).drop i₀ = ((v.flatMap (σ.iter (k+j))).take i₁).drop i₀ ∧
          cut (v.flatMap (σ.iter (k+j))) i₀ = cut (u.flatMap (σ.iter (k+j))) i₀) ∨
    ∃ lo hi S, Family σ β ℓ (fun a b => a = b) lo hi S ∧ 2 ≤ S.card ∧
      (∀ m t, β^m * lo ≤ t → t < β^m * hi → (cfg σ ℓ S m t).card = S.card) ∧
      ∀ P ∈ S, ∃ (m J p : ℕ) (b : ℝ) (C : Configuration σ.img ℓ), β^m * lo < b ∧ b < β^m * hi ∧
        0 < p ∧ ∀ Q (k : ℤ), k.natAbs ≤ Q → ∃ A, Below σ (m + J + p*Q) P A ∧ A.1 = C.label k ∧
          lft ℓ A = β^(J + p*Q) * b + C.endpoint k

/-- Every exchange of two words with equal letter counts is read exactly. -/
theorem exchange_reads (lengths : σ.LengthVec β ℓ) (expands : 1 < β) (a : Fin n)
    {u v : List (Fin n)} (balanced : ab u = ab v) (D : Fin n → ℤ) : ExactExchange σ β ℓ u v D := by
  unfold ExactExchange
  rcases (singular_tiling_flow lengths expands a).2 _ (exchange_closed balanced D) with s | sing
  · left
    intro k Q
    obtain ⟨j, R, below, cl⟩ := s k Q
    rw [infl_sub, infl_chain, infl_chain] at cl
    exact ⟨j, R, below, fun i₀ i₁ lt le meets => cleared_segment cl lt le meets⟩
  · exact Or.inr sing

end Segments

end PisotSpec.SingularTiling
