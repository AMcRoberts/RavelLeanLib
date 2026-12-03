import Foundations.Substitutions.Dynamics.ForkItinerary
import Mathlib.Algebra.MonoidAlgebra.MapDomain

/-! Signed tile chains over the Laurent ring of the letter lattice.

A chain assigns to each letter a Laurent polynomial recording where signed tiles
of that letter start. Inflation is semilinear over the Laurent ring. A chain is
slow when its number of signed tiles is eventually negligible against `beta^k`.
Multiplication by a nonzero polynomial cannot make a fast chain slow. -/

namespace PisotSpec.TileChains

open Matrix Subst NonunitReturnSeparation OrderedSourceRefinement StaggeredReturnFamily
open OrderedResidueSupport OrderedShiftTurns ExposedPairExclusion DigitOccupancy SignedBlockBudget
open NormGapPacking LevelBalance RareJointZero ResetBranching ForkPersistence ForkItinerary

variable {n : ℕ}

abbrev Lau (n : ℕ) := AddMonoidAlgebra ℤ (Fin n → ℤ)

noncomputable def mon (v : Fin n → ℤ) : Lau n := AddMonoidAlgebra.single v 1

theorem mon_mul (u v : Fin n → ℤ) : mon u * mon v = mon (u+v) := by
  simp [mon, AddMonoidAlgebra.single_mul_single]

theorem mon_zero : (mon 0 : Lau n) = 1 := rfl

/-- Weighted coefficient norm. -/
noncomputable def wt (ω : (Fin n → ℤ) → ℝ) (f : Lau n) : ℝ :=
  ∑ v ∈ f.coeff.support, |(f.coeff v : ℝ)| * ω v

theorem wt_eq (ω : (Fin n → ℤ) → ℝ) (f : Lau n) (s : Finset (Fin n → ℤ)) (h : f.coeff.support ⊆ s) :
    wt ω f = ∑ v ∈ s, |(f.coeff v : ℝ)| * ω v := by
  refine Finset.sum_subset h fun v _ hv => ?_
  rw [Finsupp.notMem_support_iff.mp hv]
  simp

theorem wt_nonneg {ω : (Fin n → ℤ) → ℝ} (pos : ∀ v, 0 ≤ ω v) (f : Lau n) : 0 ≤ wt ω f :=
  Finset.sum_nonneg fun v _ => mul_nonneg (abs_nonneg _) (pos v)

theorem wt_zero (ω : (Fin n → ℤ) → ℝ) : wt ω 0 = 0 := by simp [wt]

theorem wt_single (ω : (Fin n → ℤ) → ℝ) (v : Fin n → ℤ) (c : ℤ) :
    wt ω (AddMonoidAlgebra.single v c) = |(c:ℝ)| * ω v := by
  classical
  rw [wt_eq ω _ {v}]
  · simp
  · rw [AddMonoidAlgebra.coeff_single]
    exact Finsupp.support_single_subset

theorem wt_add_le {ω : (Fin n → ℤ) → ℝ} (pos : ∀ v, 0 ≤ ω v) (f g : Lau n) :
    wt ω (f+g) ≤ wt ω f + wt ω g := by
  classical
  let s := f.coeff.support ∪ g.coeff.support
  have hfg : (f+g).coeff.support ⊆ s := by
    rw [AddMonoidAlgebra.coeff_add]
    exact Finsupp.support_add
  rw [wt_eq ω (f+g) s hfg, wt_eq ω f s Finset.subset_union_left, wt_eq ω g s Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun v _ => ?_
  rw [← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ (pos v)
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  push_cast
  exact abs_add_le _ _

theorem wt_neg (ω : (Fin n → ℤ) → ℝ) (f : Lau n) : wt ω (-f) = wt ω f := by
  unfold wt
  rw [AddMonoidAlgebra.coeff_neg, Finsupp.support_neg]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finsupp.neg_apply]
  push_cast
  rw [abs_neg]

theorem wt_sum_le {ι : Type*} {ω : (Fin n → ℤ) → ℝ} (pos : ∀ v, 0 ≤ ω v) (s : Finset ι) (f : ι → Lau n) :
    wt ω (∑ i ∈ s, f i) ≤ ∑ i ∈ s, wt ω (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [wt_zero]
  | insert a s h ih =>
    rw [Finset.sum_insert h, Finset.sum_insert h]
    exact (wt_add_le pos _ _).trans (add_le_add le_rfl ih)

theorem expand (f : Lau n) : f = ∑ v ∈ f.coeff.support, AddMonoidAlgebra.single v (f.coeff v) :=
  (AddMonoidAlgebra.sum_coeff_single f).symm

theorem wt_mul_le {ω : (Fin n → ℤ) → ℝ} (pos : ∀ v, 0 ≤ ω v) (mult : ∀ u v, ω (u+v) = ω u * ω v) (f g : Lau n) :
    wt ω (f*g) ≤ wt ω f * wt ω g := by
  conv_lhs => rw [expand f, expand g, Finset.sum_mul_sum]
  refine (wt_sum_le pos _ _).trans ?_
  unfold wt
  rw [Finset.sum_mul_sum]
  refine Finset.sum_le_sum fun u _ => (wt_sum_le pos _ _).trans (Finset.sum_le_sum fun v _ => ?_)
  rw [AddMonoidAlgebra.single_mul_single]
  rw [wt_single, mult]
  push_cast
  rw [abs_mul]
  apply le_of_eq; ring

theorem wt_smul_int (ω : (Fin n → ℤ) → ℝ) (c : ℤ) (f : Lau n) : wt ω (c • f) = |(c:ℝ)| * wt ω f := by
  by_cases h : c = 0
  · subst h; simp [wt_zero]
  · unfold wt
    rw [AddMonoidAlgebra.coeff_smul, Finset.mul_sum]
    refine Finset.sum_congr ?_ fun v _ => ?_
    · ext v
      simp [h]
    · rw [Finsupp.smul_apply, smul_eq_mul]
      push_cast
      rw [abs_mul]; ring

/-- Weight of a unit monomial times a chain. -/
theorem wt_mon_mul {ω : (Fin n → ℤ) → ℝ} (pos : ∀ v, 0 < ω v) (mult : ∀ u v, ω (u+v) = ω u * ω v)
    (v : Fin n → ℤ) (f : Lau n) : wt ω (mon v * f) = ω v * wt ω f := by
  have p (v) := (pos v).le
  have one : ω 0 = 1 := by
    have := mult 0 0
    rw [add_zero] at this
    have := pos 0
    nlinarith
  have up (v : Fin n → ℤ) (f : Lau n) : wt ω (mon v * f) ≤ ω v * wt ω f := by
    refine (wt_mul_le p mult _ _).trans (le_of_eq ?_)
    rw [mon, wt_single]; simp
  refine le_antisymm (up v f) ?_
  have h := up (-v) (mon v * f)
  rw [← mul_assoc, mon_mul, neg_add_cancel, mon_zero, one_mul] at h
  have inv : ω v * ω (-v) = 1 := by rw [← mult, add_neg_cancel, one]
  calc ω v * wt ω f ≤ ω v * (ω (-v) * wt ω (mon v * f)) := mul_le_mul_of_nonneg_left h (p v)
    _ = _ := by rw [← mul_assoc, inv, one_mul]

/-- The semilinear coefficient map. -/
noncomputable def mu (sigma : Subst n) (k : ℕ) : Lau n →+* Lau n :=
  AddMonoidAlgebra.mapDomainRingHom ℤ ((sigma.mat^k).mulVecLin.toAddMonoidHom)

theorem mu_mon (sigma : Subst n) (k : ℕ) (v : Fin n → ℤ) : mu sigma k (mon v) = mon ((sigma.mat^k) *ᵥ v) := by
  simp [mu, mon]

theorem mu_single (sigma : Subst n) (k : ℕ) (v : Fin n → ℤ) (c : ℤ) :
    mu sigma k (AddMonoidAlgebra.single v c) = AddMonoidAlgebra.single ((sigma.mat^k) *ᵥ v) c := by
  simp [mu]

theorem mu_comp (sigma : Subst n) (k l : ℕ) (f : Lau n) : mu sigma l (mu sigma k f) = mu sigma (k+l) f := by
  conv_lhs => rw [expand f]
  conv_rhs => rw [expand f]
  simp only [map_sum, mu_single]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Matrix.mulVec_mulVec, ← pow_add, add_comm]

/-- Chain of a literal word started at `D`. -/
noncomputable def chain : List (Fin n) → (Fin n → ℤ) → (Fin n → Lau n)
  | [], _ => 0
  | a::u, D => Pi.single a (mon D) + chain u (D + Pi.single a 1)

theorem chain_append (u w : List (Fin n)) (D : Fin n → ℤ) : chain (u++w) D = chain u D + chain w (D + ab u) := by
  induction u generalizing D with
  | nil => simp [chain, ab_nil]
  | cons a u ih =>
    simp only [List.cons_append, chain]
    rw [ih, ab_cons, add_assoc, add_assoc]

theorem smul_single_lau (f : Lau n) (a : Fin n) (g : Lau n) :
    f • (Pi.single a g : Fin n → Lau n) = Pi.single a (f*g) := by
  funext b
  by_cases h : b = a
  · subst h; simp
  · simp [h]

theorem mon_chain (E : Fin n → ℤ) (u : List (Fin n)) (D : Fin n → ℤ) : mon E • chain u D = chain u (E+D) := by
  induction u generalizing D with
  | nil => simp [chain]
  | cons a u ih =>
    simp only [chain]
    rw [smul_add, smul_single_lau, mon_mul, ih, add_assoc]

/-- Inflation. -/
noncomputable def infl (sigma : Subst n) (k : ℕ) (X : Fin n → Lau n) : Fin n → Lau n :=
  ∑ a, mu sigma k (X a) • chain (sigma.iter k a) 0

theorem infl_add (sigma : Subst n) (k : ℕ) (X Y : Fin n → Lau n) :
    infl sigma k (X+Y) = infl sigma k X + infl sigma k Y := by
  simp only [infl, Pi.add_apply, map_add, add_smul, Finset.sum_add_distrib]

theorem infl_zero (sigma : Subst n) (k : ℕ) : infl sigma k (0 : Fin n → Lau n) = 0 := by
  simp [infl]

theorem infl_neg (sigma : Subst n) (k : ℕ) (X : Fin n → Lau n) : infl sigma k (-X) = -infl sigma k X := by
  simp only [infl, Pi.neg_apply, map_neg, neg_smul, Finset.sum_neg_distrib]

theorem infl_sub (sigma : Subst n) (k : ℕ) (X Y : Fin n → Lau n) :
    infl sigma k (X-Y) = infl sigma k X - infl sigma k Y := by
  rw [sub_eq_add_neg, infl_add, infl_neg, sub_eq_add_neg]

theorem infl_sum {ι : Type*} (sigma : Subst n) (k : ℕ) (s : Finset ι) (f : ι → Fin n → Lau n) :
    infl sigma k (∑ i ∈ s, f i) = ∑ i ∈ s, infl sigma k (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [infl_zero]
  | insert a s h ih => rw [Finset.sum_insert h, Finset.sum_insert h, infl_add, ih]

theorem infl_smul (sigma : Subst n) (k : ℕ) (f : Lau n) (X : Fin n → Lau n) :
    infl sigma k (f • X) = mu sigma k f • infl sigma k X := by
  simp only [infl, Pi.smul_apply, smul_eq_mul, map_mul, mul_smul, Finset.smul_sum]

theorem infl_tile (sigma : Subst n) (k : ℕ) (a : Fin n) (D : Fin n → ℤ) :
    infl sigma k (Pi.single a (mon D)) = chain (sigma.iter k a) ((sigma.mat^k) *ᵥ D) := by
  unfold infl
  rw [Finset.sum_eq_single a]
  · rw [Pi.single_eq_same, mu_mon, mon_chain, add_zero]
  · intro b _ h; simp [h]
  · simp

theorem infl_chain (sigma : Subst n) (k : ℕ) (u : List (Fin n)) (D : Fin n → ℤ) :
    infl sigma k (chain u D) = chain (u.flatMap (sigma.iter k)) ((sigma.mat^k) *ᵥ D) := by
  induction u generalizing D with
  | nil => simp [chain, infl_zero]
  | cons a u ih =>
    simp only [chain]
    rw [infl_add, infl_tile, ih, List.flatMap_cons, chain_append]
    congr 2
    rw [Matrix.mulVec_add]
    congr 1
    have := ab_flatMap_iter sigma k [a]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, ab_cons, ab_nil, add_zero] at this
    exact this.symm

theorem infl_comp (sigma : Subst n) (k l : ℕ) (X : Fin n → Lau n) :
    infl sigma l (infl sigma k X) = infl sigma (k+l) X := by
  conv_lhs => rw [infl.eq_def sigma k]
  rw [infl_sum]
  simp only [infl_smul, infl_chain, Matrix.mulVec_zero, mu_comp]
  unfold infl
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [sigma.iter_add]

/-- Boundary. -/
noncomputable def bd (X : Fin n → Lau n) : Lau n := ∑ a, (mon (Pi.single a 1) - 1) * X a

theorem bd_add (X Y : Fin n → Lau n) : bd (X+Y) = bd X + bd Y := by
  simp only [bd, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem bd_neg (X : Fin n → Lau n) : bd (-X) = -bd X := by
  simp only [bd, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]

theorem bd_sub (X Y : Fin n → Lau n) : bd (X-Y) = bd X - bd Y := by
  rw [sub_eq_add_neg, bd_add, bd_neg, sub_eq_add_neg]

theorem bd_smul (f : Lau n) (X : Fin n → Lau n) : bd (f • X) = f * bd X := by
  simp only [bd, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => by ring

theorem bd_sum {ι : Type*} (s : Finset ι) (f : ι → Fin n → Lau n) : bd (∑ i ∈ s, f i) = ∑ i ∈ s, bd (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [bd]
  | insert a s h ih => rw [Finset.sum_insert h, Finset.sum_insert h, bd_add, ih]

theorem bd_tile (a : Fin n) (D : Fin n → ℤ) : bd (Pi.single a (mon D)) = mon (D + Pi.single a 1) - mon D := by
  unfold bd
  rw [Finset.sum_eq_single a]
  · rw [Pi.single_eq_same, sub_mul, mon_mul, one_mul, add_comm]
  · intro b _ h; simp [h]
  · simp

theorem bd_chain (u : List (Fin n)) (D : Fin n → ℤ) : bd (chain u D) = mon (D + ab u) - mon D := by
  induction u generalizing D with
  | nil => simp [chain, bd, ab_nil]
  | cons a u ih =>
    simp only [chain]
    rw [bd_add, bd_tile, ih, ab_cons, add_assoc]
    abel

theorem bd_infl (sigma : Subst n) (k : ℕ) (X : Fin n → Lau n) : bd (infl sigma k X) = mu sigma k (bd X) := by
  unfold infl
  rw [bd_sum]
  unfold bd
  rw [map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h := bd_smul (mu sigma k (X a)) (chain (sigma.iter k a) 0)
  rw [bd_chain, zero_add] at h
  unfold bd at h
  rw [h, map_mul, map_sub, map_one, mu_mon]
  have := ab_flatMap_iter sigma k [a]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, ab_cons, ab_nil, add_zero] at this
  rw [this, mon_zero, mul_comm]

/-- Number of signed tiles. -/
noncomputable def nrm (X : Fin n → Lau n) : ℝ := ∑ a, wt (fun _ => 1) (X a)

theorem one_pos' : ∀ v : Fin n → ℤ, (0:ℝ) ≤ (fun _ => 1) v := fun _ => zero_le_one

theorem nrm_nonneg (X : Fin n → Lau n) : 0 ≤ nrm X := Finset.sum_nonneg fun _ _ => wt_nonneg one_pos' _

theorem nrm_add_le (X Y : Fin n → Lau n) : nrm (X+Y) ≤ nrm X + nrm Y := by
  unfold nrm
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => wt_add_le one_pos' _ _

theorem nrm_smul_le (f : Lau n) (X : Fin n → Lau n) : nrm (f • X) ≤ wt (fun _ => 1) f * nrm X := by
  unfold nrm
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun a _ => wt_mul_le one_pos' (fun _ _ => (one_mul 1).symm) _ _

theorem wt_mu_le (sigma : Subst n) (k : ℕ) (ω : (Fin n → ℤ) → ℝ) (pos : ∀ v, 0 ≤ ω v) (f : Lau n) :
    wt ω (mu sigma k f) ≤ wt (fun v => ω ((sigma.mat^k) *ᵥ v)) f := by
  conv_lhs => rw [expand f, map_sum]
  refine (wt_sum_le pos _ _).trans ?_
  unfold wt
  refine Finset.sum_le_sum fun v _ => ?_
  rw [mu_single]
  have h := wt_single ω ((sigma.mat^k) *ᵥ v) (f.coeff v)
  unfold wt at h
  rw [h]

/-- Number of signed tiles negligible against `beta^k`. -/
def Slow (sigma : Subst n) (beta : ℝ) (X : Fin n → Lau n) : Prop :=
  ∀ ε, 0 < ε → ∃ K, ∀ k, K ≤ k → nrm (infl sigma k X) ≤ ε * beta^k

theorem Slow.add {sigma : Subst n} {beta : ℝ} {X Y : Fin n → Lau n} (hX : Slow sigma beta X) (hY : Slow sigma beta Y) :
    Slow sigma beta (X+Y) := by
  intro ε ε0
  obtain ⟨K,hK⟩ := hX (ε/2) (by linarith)
  obtain ⟨L,hL⟩ := hY (ε/2) (by linarith)
  refine ⟨max K L,fun k hk => ?_⟩
  rw [infl_add]
  have a := hK k ((le_max_left _ _).trans hk)
  have b := hL k ((le_max_right _ _).trans hk)
  have := nrm_add_le (infl sigma k X) (infl sigma k Y)
  linarith

theorem slow_zero (sigma : Subst n) {beta : ℝ} (hb : 0 < beta) : Slow sigma beta (0 : Fin n → Lau n) := by
  intro ε ε0
  refine ⟨0,fun k _ => ?_⟩
  rw [infl_zero]
  simp only [nrm, Pi.zero_apply, wt_zero, Finset.sum_const_zero]
  exact mul_nonneg ε0.le (pow_pos hb k).le

theorem Slow.smul {sigma : Subst n} {beta : ℝ} {X : Fin n → Lau n} (hX : Slow sigma beta X) (hb : 0 < beta)
    (f : Lau n) : Slow sigma beta (f • X) := by
  intro ε ε0
  obtain ⟨C,hC⟩ : ∃ C, C = wt (fun _ => 1) f + 1 := ⟨_,rfl⟩
  have C0 : 0 < C := by have := wt_nonneg one_pos' f; linarith
  obtain ⟨K,hK⟩ := hX (ε/C) (div_pos ε0 C0)
  refine ⟨K,fun k hk => ?_⟩
  rw [infl_smul]
  refine (nrm_smul_le _ _).trans ?_
  have a : wt (fun _ => 1) (mu sigma k f) ≤ C := by
    have := wt_mu_le sigma k (fun _ => 1) one_pos' f
    linarith
  calc wt (fun _ => 1) (mu sigma k f) * nrm (infl sigma k X)
      ≤ C * (ε/C * beta^k) := mul_le_mul a (hK k hk) (nrm_nonneg _) C0.le
    _ = ε * beta^k := by field_simp

theorem Slow.sum {ι : Type*} {sigma : Subst n} {beta : ℝ} (hb : 0 < beta) (s : Finset ι) (f : ι → Fin n → Lau n)
    (h : ∀ i ∈ s, Slow sigma beta (f i)) : Slow sigma beta (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using slow_zero sigma hb
  | insert a s hs ih =>
    rw [Finset.sum_insert hs]
    exact (h a (Finset.mem_insert_self _ _)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem Slow.inflate {sigma : Subst n} {beta : ℝ} {X : Fin n → Lau n} (hX : Slow sigma beta X) (hb : 0 < beta) (i : ℕ) :
    Slow sigma beta (infl sigma i X) := by
  intro ε ε0
  obtain ⟨K,hK⟩ := hX (ε/beta^i) (div_pos ε0 (pow_pos hb i))
  refine ⟨K,fun k hk => ?_⟩
  rw [infl_comp]
  refine (hK (i+k) (by omega)).trans (le_of_eq ?_)
  rw [pow_add]
  have := (pow_pos hb i).ne'
  field_simp

section Saturation

variable {sigma : Subst n} {beta : ℝ} {ell : Fin n → ℝ}

/-- Every tile of every inflation of one chain lies within a fixed multiple of `beta^k`. -/
theorem support_bound (lengths : sigma.LengthVec beta ell) (hb : 0 < beta) (X : Fin n → Lau n) :
    ∃ L, 0 ≤ L ∧ ∀ k b v, v ∈ (infl sigma k X b).coeff.support → |observedLength ell v| ≤ L * beta^k := by
  classical
  have pos := lengths.1
  let Sup (r : ℝ) (f : Lau n) : Prop := ∀ v ∈ f.coeff.support, |observedLength ell v| ≤ r
  have sup_add (r : ℝ) (f g : Lau n) (hf : Sup r f) (hg : Sup r g) : Sup r (f+g) := by
    intro v hv
    rw [AddMonoidAlgebra.coeff_add] at hv
    rcases Finset.mem_union.mp (Finsupp.support_add hv) with h | h
    · exact hf v h
    · exact hg v h
  have sup_sum {ι : Type} (r : ℝ) (s : Finset ι) (f : ι → Lau n) (h : ∀ i ∈ s, Sup r (f i)) : Sup r (∑ i ∈ s, f i) := by
    induction s using Finset.induction_on with
    | empty => intro v hv; simp at hv
    | insert a s hs ih =>
      rw [Finset.sum_insert hs]
      exact sup_add r _ _ (h a (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
  have sup_single (r : ℝ) (v : Fin n → ℤ) (c : ℤ) (h : |observedLength ell v| ≤ r) :
      Sup r (AddMonoidAlgebra.single v c) := by
    intro u hu
    rw [AddMonoidAlgebra.coeff_single] at hu
    have := Finsupp.support_single_subset hu
    rw [Finset.mem_singleton] at this
    rw [this]; exact h
  have sup_mul (r s : ℝ) (f g : Lau n) (hf : Sup r f) (hg : Sup s g) : Sup (r+s) (f*g) := by
    rw [expand f, expand g, Finset.sum_mul_sum]
    refine sup_sum _ _ _ fun u hu => sup_sum _ _ _ fun v hv => ?_
    rw [AddMonoidAlgebra.single_mul_single]
    refine sup_single _ _ _ ?_
    rw [length_add]
    exact (abs_add_le _ _).trans (add_le_add (hf u hu) (hg v hv))
  have sup_chain (u : List (Fin n)) (D : Fin n → ℤ) (b : Fin n) (r : ℝ)
      (h₁ : |observedLength ell D| + len ell u ≤ r) : Sup r (chain u D b) := by
    induction u generalizing D with
    | nil => intro v hv; simp [chain] at hv
    | cons a u ih =>
      rw [len_cons] at h₁
      simp only [chain, Pi.add_apply]
      refine sup_add _ _ _ ?_ (ih _ ?_)
      · by_cases h : b = a
        · subst h
          rw [Pi.single_eq_same]
          exact sup_single _ _ _ (by linarith [len_nonneg pos u, pos b])
        · rw [Pi.single_eq_of_ne h]
          intro v hv; simp at hv
      · rw [length_add, length_single]
        have := abs_add_le (observedLength ell D) (ell a)
        rw [abs_of_pos (pos a)] at this
        linarith
  let roof := ∑ a : Fin n, ell a
  have cap (a : Fin n) : ell a ≤ roof :=
    Finset.single_le_sum (fun b _ => (pos b).le) (Finset.mem_univ a)
  let r : ℝ := ∑ a, ∑ v ∈ (X a).coeff.support, |observedLength ell v|
  have r0 : 0 ≤ r := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hr (a : Fin n) (v) (hv : v ∈ (X a).coeff.support) : |observedLength ell v| ≤ r := by
    refine le_trans ?_ (Finset.single_le_sum (f := fun a => ∑ v ∈ (X a).coeff.support, |observedLength ell v|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ a))
    exact Finset.single_le_sum (f := fun v => |observedLength ell v|) (fun _ _ => abs_nonneg _) hv
  refine ⟨r+roof,add_nonneg r0 (Finset.sum_nonneg fun a _ => (pos a).le),fun k b v hv => ?_⟩
  have pk := pow_pos hb k
  have main : Sup (r*beta^k + roof*beta^k) (infl sigma k X b) := by
    unfold infl
    rw [Finset.sum_apply]
    refine sup_sum _ _ _ fun a _ => ?_
    rw [Pi.smul_apply, smul_eq_mul]
    refine sup_mul _ _ _ _ ?_ (sup_chain _ _ _ _ ?_)
    · rw [expand (X a), map_sum]
      refine sup_sum _ _ _ fun v hv => ?_
      rw [mu_single]
      refine sup_single _ _ _ ?_
      rw [length_pow lengths, abs_mul, abs_of_pos pk, mul_comm]
      exact mul_le_mul_of_nonneg_right (hr a v hv) pk.le
    · have e := len_image lengths k [a]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at e
      rw [e, len_cons, len_nil, add_zero, show observedLength ell (0 : Fin n → ℤ) = 0 by simp [observedLength],
        abs_zero, zero_add, mul_comm]
      exact mul_le_mul_of_nonneg_right (cap a) pk.le
  have := main v hv
  linarith

/-- A nonzero polynomial cannot make a fast chain slow. -/
theorem Slow.of_smul (lengths : sigma.LengthVec beta ell) (hb : 0 < beta)
    (faithful : ∀ D, observedLength ell D = 0 → D = 0) {f : Lau n} (ne : f ≠ 0) {X : Fin n → Lau n}
    (h : Slow sigma beta (f • X)) : Slow sigma beta X := by
  classical
  obtain ⟨L,L0,sup⟩ := support_bound lengths hb X
  have some : f.coeff.support.Nonempty := by
    rw [Finsupp.support_nonempty_iff]
    intro z
    exact ne (by ext v; rw [z]; rfl)
  obtain ⟨z,hz,least⟩ := Finset.exists_min_image f.coeff.support (observedLength ell) some
  let f' : Lau n := f - AddMonoidAlgebra.single z (f.coeff z)
  have coef' (v) : f'.coeff v = if v = z then 0 else f.coeff v := by
    simp only [f', AddMonoidAlgebra.coeff_sub, AddMonoidAlgebra.coeff_single, Finsupp.sub_apply]
    by_cases q : v = z
    · subst q; simp
    · rw [Finsupp.single_eq_of_ne q]; simp [q]
  have gap (v) (hv : v ∈ f'.coeff.support) : 0 < observedLength ell v - observedLength ell z := by
    have c := Finsupp.mem_support_iff.mp hv
    rw [coef'] at c
    split_ifs at c with q
    · exact absurd rfl c
    · have le := least v (Finsupp.mem_support_iff.mpr c)
      rcases lt_or_eq_of_le le with lt | eq
      · linarith
      · exact absurd (sub_eq_zero.mp (faithful (v-z) (by rw [length_sub, eq, sub_self]))) q
  obtain ⟨g,g0,hg⟩ : ∃ g : ℝ, 0 < g ∧ ∀ v ∈ f'.coeff.support, g ≤ observedLength ell v - observedLength ell z := by
    rcases f'.coeff.support.eq_empty_or_nonempty with e | ne'
    · exact ⟨1,one_pos,by simp [e]⟩
    · obtain ⟨v,hv,l⟩ := Finset.exists_min_image _ (fun v => observedLength ell v - observedLength ell z) ne'
      exact ⟨_,gap v hv,l⟩
  obtain ⟨C,hC⟩ : ∃ C, C = wt (fun _ => 1) f := ⟨_,rfl⟩
  have C0 : 0 ≤ C := by rw [hC]; exact wt_nonneg one_pos' f
  have C' : wt (fun _ => 1) f' ≤ C := by
    have s : f'.coeff.support ⊆ f.coeff.support := by
      intro v hv
      have c := Finsupp.mem_support_iff.mp hv
      rw [coef'] at c
      split_ifs at c with q
      · exact absurd rfl c
      · exact Finsupp.mem_support_iff.mpr c
    rw [wt_eq _ f' _ s, hC]
    refine Finset.sum_le_sum fun v _ => ?_
    rw [coef']
    split_ifs with q
    · simp
    · exact le_rfl
  -- decay rate for which the leading term dominates
  obtain ⟨s,s0,hs⟩ : ∃ s : ℝ, 0 < s ∧ C * Real.exp (-(s*g)) ≤ 1/2 := by
    have t := (Real.tendsto_exp_neg_atTop_nhds_zero).const_mul C
    rw [mul_zero] at t
    obtain ⟨y,hy⟩ := (t.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))).exists_forall_of_atTop
    refine ⟨max y 1/g,div_pos (lt_max_of_lt_right one_pos) g0,?_⟩
    rw [div_mul_cancel₀ _ g0.ne']
    exact (hy _ (le_max_left _ _)).le
  obtain ⟨R,hR⟩ : ∃ R, R = ∑ v ∈ f.coeff.support, |observedLength ell v| := ⟨_,rfl⟩
  have R0 : 0 ≤ R := by rw [hR]; exact Finset.sum_nonneg fun _ _ => abs_nonneg _
  have Rz : |observedLength ell z| ≤ R := by
    rw [hR]; exact Finset.single_le_sum (f := fun v => |observedLength ell v|) (fun _ _ => abs_nonneg _) hz
  -- uniform lower bound
  have key (k : ℕ) (b : Fin n) : wt (fun _ => 1) (infl sigma k X b) ≤
      2 * Real.exp (s*(2*R+2*L)) * wt (fun _ => 1) (infl sigma k (f • X) b) := by
    have pk := pow_pos hb k
    let ω : (Fin n → ℤ) → ℝ := fun v => Real.exp (-(s*observedLength ell v/beta^k))
    have ω0 (v) : 0 < ω v := Real.exp_pos _
    have mult (u v) : ω (u+v) = ω u * ω v := by
      simp only [ω]; rw [← Real.exp_add, length_add]; congr 1; ring
    have ωM (v) : ω ((sigma.mat^k) *ᵥ v) = Real.exp (-(s*observedLength ell v)) := by
      simp only [ω]; rw [length_pow lengths]; congr 2; field_simp
    obtain ⟨G,hG⟩ : ∃ G, G = infl sigma k X b := ⟨_,rfl⟩
    have eq : infl sigma k (f • X) b = mu sigma k f * G := by rw [infl_smul, hG]; rfl
    have split : mu sigma k f * G = f.coeff z • (mon ((sigma.mat^k) *ᵥ z) * G) + mu sigma k f' * G := by
      have : f = AddMonoidAlgebra.single z (f.coeff z) + f' := by simp [f']
      conv_lhs => rw [this]
      rw [map_add, add_mul, mu_single]
      congr 1
      rw [← smul_mul_assoc]
      congr 1
      rw [mon, AddMonoidAlgebra.smul_single]; simp
    have c1 : (1:ℝ) ≤ |(f.coeff z : ℝ)| := by
      have := Finsupp.mem_support_iff.mp hz
      have := Int.one_le_abs this
      exact_mod_cast this
    have WG0 := wt_nonneg (fun v => (ω0 v).le) G
    have low : Real.exp (-(s*observedLength ell z)) * wt ω G ≤
        wt ω (mu sigma k f * G) + Real.exp (-(s*observedLength ell z)) * (1/2) * wt ω G := by
      have lead : Real.exp (-(s*observedLength ell z)) * wt ω G ≤ wt ω (f.coeff z • (mon ((sigma.mat^k) *ᵥ z) * G)) := by
        rw [wt_smul_int, wt_mon_mul ω0 mult, ωM]
        have := mul_nonneg (Real.exp_pos (-(s*observedLength ell z))).le WG0
        nlinarith
      have rest : wt ω (mu sigma k f' * G) ≤ Real.exp (-(s*observedLength ell z)) * (1/2) * wt ω G := by
        refine (wt_mul_le (fun v => (ω0 v).le) mult _ _).trans (mul_le_mul_of_nonneg_right ?_ WG0)
        refine (wt_mu_le sigma k ω (fun v => (ω0 v).le) f').trans ?_
        have e : Real.exp (-(s*observedLength ell z)) * (C*Real.exp (-(s*g))) ≤
            Real.exp (-(s*observedLength ell z)) * (1/2) :=
          mul_le_mul_of_nonneg_left hs (Real.exp_pos _).le
        refine le_trans ?_ e
        have e₂ : wt (fun v => ω ((sigma.mat^k) *ᵥ v)) f' ≤
            wt (fun _ => 1) f' * (Real.exp (-(s*observedLength ell z)) * Real.exp (-(s*g))) := by
          unfold wt
          rw [Finset.sum_mul]
          refine Finset.sum_le_sum fun v hv => ?_
          simp only []
          rw [ωM, mul_one, ← Real.exp_add]
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (abs_nonneg _)
          nlinarith [hg v hv]
        refine e₂.trans ?_
        have := mul_le_mul_of_nonneg_right C' (mul_pos (Real.exp_pos (-(s*observedLength ell z))) (Real.exp_pos (-(s*g)))).le
        linarith
      have tri : wt ω (f.coeff z • (mon ((sigma.mat^k) *ᵥ z) * G)) ≤ wt ω (mu sigma k f * G) + wt ω (mu sigma k f' * G) := by
        have e : f.coeff z • (mon ((sigma.mat^k) *ᵥ z) * G) = mu sigma k f * G + -(mu sigma k f' * G) := by
          rw [split]; abel
        rw [e]
        refine (wt_add_le (fun v => (ω0 v).le) _ _).trans ?_
        rw [wt_neg]
      linarith
    -- remove the weights on the two supports
    have lowG : Real.exp (-(s*L)) * wt (fun _ => 1) G ≤ wt ω G := by
      unfold wt
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun v hv => ?_
      rw [mul_one, mul_comm]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (abs_nonneg _)
      have := sup k b v (by rw [← hG]; exact hv)
      have := (abs_le.mp this).2
      have : s*observedLength ell v/beta^k ≤ s*L := by
        rw [div_le_iff₀ pk]; nlinarith
      linarith
    have highF : wt ω (mu sigma k f * G) ≤ Real.exp (s*(R+L)) * wt (fun _ => 1) (mu sigma k f * G) := by
      have all : ∀ v ∈ (mu sigma k f * G).coeff.support, -((R+L)*beta^k) ≤ observedLength ell v := by
        intro v hv
        have : ∃ x ∈ f.coeff.support, ∃ y ∈ G.coeff.support, v = (sigma.mat^k) *ᵥ x + y := by
          by_contra! no
          apply Finsupp.mem_support_iff.mp hv
          conv_lhs => rw [expand f, expand G]
          rw [map_sum, Finset.sum_mul_sum]
          have co {ι : Type} (S : Finset ι) (h : ι → Lau n) (v) : (∑ i ∈ S, h i).coeff v = ∑ i ∈ S, (h i).coeff v := by
            induction S using Finset.induction_on with
            | empty => simp
            | insert a S hs ih => rw [Finset.sum_insert hs, Finset.sum_insert hs, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ih]
          rw [co]
          refine Finset.sum_eq_zero fun x hx => ?_
          rw [co]
          refine Finset.sum_eq_zero fun y hy => ?_
          rw [mu_single, AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.coeff_single]
          exact Finsupp.single_eq_of_ne (no x hx y hy)
        obtain ⟨x,hx,y,hy,rfl⟩ := this
        have a := sup k b y (by rw [← hG]; exact hy)
        have b' : |observedLength ell x| ≤ R := by
          rw [hR]; exact Finset.single_le_sum (f := fun v => |observedLength ell v|) (fun _ _ => abs_nonneg _) hx
        rw [length_add, length_pow lengths]
        have := (abs_le.mp a).1
        have := (abs_le.mp b').1
        nlinarith
      unfold wt
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun v hv => ?_
      rw [mul_one, mul_comm]
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (abs_nonneg _)
      have := all v hv
      have : -(s*(R+L)) ≤ s*observedLength ell v/beta^k := by
        rw [le_div_iff₀ pk]; nlinarith
      linarith
    rw [eq, ← hG]
    have W1 := wt_nonneg one_pos' (mu sigma k f * G)
    have ez : Real.exp (-(s*R)) ≤ Real.exp (-(s*observedLength ell z)) := by
      refine Real.exp_le_exp.mpr ?_
      have := (abs_le.mp Rz).2
      nlinarith
    have half : Real.exp (-(s*observedLength ell z)) * wt ω G ≤ 2 * wt ω (mu sigma k f * G) := by linarith
    have chain₁ : Real.exp (-(s*R)) * (Real.exp (-(s*L)) * wt (fun _ => 1) G) ≤
        2 * (Real.exp (s*(R+L)) * wt (fun _ => 1) (mu sigma k f * G)) := by
      calc _ ≤ Real.exp (-(s*observedLength ell z)) * wt ω G :=
            mul_le_mul ez lowG (mul_nonneg (Real.exp_pos _).le (wt_nonneg one_pos' G)) (Real.exp_pos _).le
        _ ≤ _ := half.trans (mul_le_mul_of_nonneg_left highF (by norm_num))
    have e₁ : Real.exp (s*(R+L)) * (Real.exp (s*R) * Real.exp (s*L)) = Real.exp (s*(2*R+2*L)) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have e₂ : (Real.exp (s*R) * Real.exp (s*L)) * (Real.exp (-(s*R)) * Real.exp (-(s*L))) = 1 := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      rw [show s*R+s*L+(-(s*R)+-(s*L)) = 0 by ring, Real.exp_zero]
    have m := mul_le_mul_of_nonneg_left chain₁ (mul_pos (Real.exp_pos (s*R)) (Real.exp_pos (s*L))).le
    calc wt (fun _ => 1) G = (Real.exp (s*R) * Real.exp (s*L)) * (Real.exp (-(s*R)) * (Real.exp (-(s*L)) * wt (fun _ => 1) G)) := by
          rw [← mul_assoc (Real.exp (-(s*R))), ← mul_assoc, e₂, one_mul]
      _ ≤ _ := m
      _ = 2 * (Real.exp (s*(R+L)) * (Real.exp (s*R) * Real.exp (s*L))) * wt (fun _ => 1) (mu sigma k f * G) := by ring
      _ = _ := by rw [e₁]
  intro ε ε0
  obtain ⟨A,hA⟩ : ∃ A, A = 2 * Real.exp (s*(2*R+2*L)) := ⟨_,rfl⟩
  have A0 : 0 < A := by rw [hA]; positivity
  obtain ⟨K,hK⟩ := h (ε/A) (div_pos ε0 A0)
  refine ⟨K,fun k hk => ?_⟩
  have := hK k hk
  have le : nrm (infl sigma k X) ≤ A * nrm (infl sigma k (f • X)) := by
    unfold nrm
    rw [Finset.mul_sum, hA]
    exact Finset.sum_le_sum fun b _ => key k b
  calc _ ≤ A * nrm (infl sigma k (f • X)) := le
    _ ≤ A * (ε/A*beta^k) := mul_le_mul_of_nonneg_left this A0.le
    _ = _ := by field_simp

end Saturation

end PisotSpec.TileChains
