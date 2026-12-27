import Foundations.Substitutions.Dynamics.ForkItinerary
import Mathlib.Algebra.MonoidAlgebra.MapDomain

/-! Signed tile chains over the Laurent ring of the letter lattice.

A chain assigns to each letter a Laurent polynomial recording where signed tiles
of that letter start. Inflation is semilinear over the Laurent ring. A chain is
slow when every placed letter, at every depth, eventually contains a tile on which the
inflated chain has cancelled completely: an exact, combinatorial condition with no rate.
Slow chains form a Laurent submodule closed under inflation, and a multiplier whose
monomials have distinct lengths can be cancelled from a slow chain. -/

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
    have h := mult 0 0
    rw [add_zero] at h
    exact mul_left_cancel₀ (pos 0).ne' (h.symm.trans (mul_one _).symm)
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


section Coefficients

/-- Coefficient of the placed letter `Q` in a chain. -/
def coef (X : Fin n → Lau n) (Q : Tile n) : ℤ := (X Q.1).coeff Q.2

@[simp] theorem coef_add (X Y : Fin n → Lau n) (Q : Tile n) : coef (X+Y) Q = coef X Q + coef Y Q := rfl

@[simp] theorem coef_zero (Q : Tile n) : coef (0 : Fin n → Lau n) Q = 0 := rfl

@[simp] theorem coef_neg (X : Fin n → Lau n) (Q : Tile n) : coef (-X) Q = -coef X Q := rfl

@[simp] theorem coef_zsmul (c : ℤ) (X : Fin n → Lau n) (Q : Tile n) : coef (c • X) Q = c * coef X Q := rfl

theorem coef_mon_smul (w : Fin n → ℤ) (Y : Fin n → Lau n) (Q : Tile n) :
    coef (mon w • Y) Q = coef Y (shift (-w) Q) := by
  unfold coef shift
  simp only [Pi.smul_apply, smul_eq_mul, mon]
  have e : Q.2 = w + (Q.2 + -w) := by abel
  conv_lhs => rw [e]
  rw [AddMonoidAlgebra.coeff_single_mul_add, one_mul]

theorem single_eq_zsmul_mon (w : Fin n → ℤ) (c : ℤ) : (AddMonoidAlgebra.single w c : Lau n) = c • mon w := by
  rw [mon, AddMonoidAlgebra.smul_single', mul_one]

/-- The support of a chain lies in a predicate. -/
def SupportIn (P : Tile n → Prop) (X : Fin n → Lau n) : Prop := ∀ Q, coef X Q ≠ 0 → P Q

theorem SupportIn.add {P : Tile n → Prop} {X Y : Fin n → Lau n} (hX : SupportIn P X) (hY : SupportIn P Y) :
    SupportIn P (X+Y) := fun Q h => by
  rw [coef_add] at h
  by_cases hx : coef X Q = 0
  · exact hY Q (by rwa [hx, zero_add] at h)
  · exact hX Q hx

theorem SupportIn.zero (P : Tile n → Prop) : SupportIn P (0 : Fin n → Lau n) := fun _ h => absurd rfl h

theorem SupportIn.sum {ι : Type*} {P : Tile n → Prop} (s : Finset ι) (f : ι → Fin n → Lau n)
    (h : ∀ i ∈ s, SupportIn P (f i)) : SupportIn P (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using SupportIn.zero P
  | insert a s hs ih =>
    rw [Finset.sum_insert hs]
    exact (h a (Finset.mem_insert_self _ _)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem SupportIn.zsmul {P : Tile n → Prop} {X : Fin n → Lau n} (c : ℤ) (hX : SupportIn P X) :
    SupportIn P (c • X) := fun Q h => hX Q (by rw [coef_zsmul] at h; exact right_ne_zero_of_mul h)

theorem supportIn_tile (a : Fin n) (D : Fin n → ℤ) :
    SupportIn (fun Q => Q = (a, D)) (Pi.single a (mon D)) := by
  intro Q h
  unfold coef at h
  by_cases e : Q.1 = a
  · rw [e, Pi.single_eq_same, mon, AddMonoidAlgebra.coeff_single] at h
    have : Q.2 = D := by
      by_contra ne
      exact h (Finsupp.single_eq_of_ne ne)
    exact Prod.ext e this
  · rw [Pi.single_eq_of_ne e] at h
    exact absurd rfl h

theorem supportIn_chain (u : List (Fin n)) (D : Fin n → ℤ) :
    SupportIn (fun Q => ∃ (i : ℕ) (h : i < u.length), Q = (u[i], D + cut u i)) (chain u D) := by
  induction u generalizing D with
  | nil => intro Q h; exact absurd rfl h
  | cons a u ih =>
    refine SupportIn.add (fun Q h => ⟨0, by simp, ?_⟩) (fun Q h => ?_)
    · rw [supportIn_tile a D Q h]
      simp [cut, ab_nil]
    · obtain ⟨i, hi, rfl⟩ := ih (D + Pi.single a 1) Q h
      refine ⟨i+1, by simp [hi], ?_⟩
      simp only [List.getElem_cons_succ]
      congr 1
      simp only [cut, List.take_succ_cons, ab_cons]
      abel

/-- **Support descent.** A tile of an inflation lies below a tile of the chain. -/
theorem supportIn_infl (sigma : Subst n) (k : ℕ) (X : Fin n → Lau n) :
    SupportIn (fun T => ∃ Q, coef X Q ≠ 0 ∧ Below sigma k Q T) (infl sigma k X) := by
  unfold infl
  refine SupportIn.sum _ _ fun a _ => ?_
  rw [expand (X a), map_sum, Finset.sum_smul]
  refine SupportIn.sum _ _ fun v hv => ?_
  rw [mu_single]
  have e : (AddMonoidAlgebra.single ((sigma.mat^k) *ᵥ v) ((X a).coeff v) : Lau n) • chain (sigma.iter k a) 0
      = (X a).coeff v • chain (sigma.iter k a) ((sigma.mat^k) *ᵥ v) := by
    rw [single_eq_zsmul_mon, smul_assoc, mon_chain, add_zero]
  rw [e]
  refine SupportIn.zsmul _ fun T h => ?_
  obtain ⟨i, hi, rfl⟩ := supportIn_chain _ _ T h
  exact ⟨(a, v), Finsupp.mem_support_iff.mp hv, i, hi, rfl⟩

end Coefficients

section Clearing

variable {sigma : Subst n} {beta : ℝ} {ell : Fin n → ℝ}

/-- No signed tile of `Y` meets the open interval `(a, b)`. -/
def Cleared (ell : Fin n → ℝ) (Y : Fin n → Lau n) (a b : ℝ) : Prop :=
  ∀ T, coef Y T ≠ 0 → rgt ell T ≤ a ∨ b ≤ lft ell T

theorem Cleared.mono {Y : Fin n → Lau n} {a b a' b' : ℝ} (h : Cleared ell Y a b) (ha : a ≤ a') (hb : b' ≤ b) :
    Cleared ell Y a' b' := fun T hT => (h T hT).imp (fun x => x.trans ha) (fun x => hb.trans x)

theorem Cleared.add {Y Z : Fin n → Lau n} {a b : ℝ} (hY : Cleared ell Y a b) (hZ : Cleared ell Z a b) :
    Cleared ell (Y+Z) a b := (SupportIn.add hY hZ : SupportIn _ _)

theorem Cleared.zsmul {Y : Fin n → Lau n} {a b : ℝ} (c : ℤ) (h : Cleared ell Y a b) : Cleared ell (c • Y) a b :=
  (SupportIn.zsmul c h : SupportIn _ _)

theorem cleared_zero (a b : ℝ) : Cleared ell (0 : Fin n → Lau n) a b := SupportIn.zero _

theorem length_neg (ell : Fin n → ℝ) (w : Fin n → ℤ) : observedLength ell (-w) = -observedLength ell w := by
  have := length_add ell w (-w)
  rw [add_neg_cancel, show observedLength ell (0 : Fin n → ℤ) = 0 by simp [observedLength]] at this
  linarith

theorem lft_lt_rgt (lengths : sigma.LengthVec beta ell) (Q : Tile n) : lft ell Q < rgt ell Q := by
  simp only [lft, rgt]; linarith [lengths.1 Q.1]

theorem Cleared.mon_smul {Y : Fin n → Lau n} {a b : ℝ} (w : Fin n → ℤ) (h : Cleared ell Y a b) :
    Cleared ell (mon w • Y) (a + observedLength ell w) (b + observedLength ell w) := by
  intro T hT
  rw [coef_mon_smul] at hT
  have := h _ hT
  rw [lft_shift, rgt_shift, length_neg] at this
  rcases this with x | x
  · left; linarith
  · right; linarith

/-- **Permanence.** A cleared interval stays cleared, scaled, under inflation. -/
theorem Cleared.infl (lengths : sigma.LengthVec beta ell) (hb : 0 ≤ beta) {X : Fin n → Lau n} {k : ℕ}
    {a b : ℝ} (h : Cleared ell (infl sigma k X) a b) (i : ℕ) :
    Cleared ell (infl sigma (k+i) X) (beta^i * a) (beta^i * b) := by
  intro T hT
  rw [← infl_comp] at hT
  obtain ⟨Q, hQ, l⟩ := supportIn_infl sigma i _ T hT
  obtain ⟨i₁, i₂⟩ := below_inside lengths l
  have p := pow_nonneg hb i
  rcases h Q hQ with x | x
  · left; exact i₂.trans (mul_le_mul_of_nonneg_left x p)
  · right; exact (mul_le_mul_of_nonneg_left x p).trans i₁

end Clearing

section Definition

variable {sigma : Subst n} {beta : ℝ} {ell : Fin n → ℝ}

/-- **Slow chains.** Every placed letter, at every depth, eventually contains a tile on which every
later inflation of the chain has cancelled completely. -/
def Slow (sigma : Subst n) (ell : Fin n → ℝ) (X : Fin n → Lau n) : Prop :=
  ∀ k (Q : Tile n), ∃ j R, Below sigma j Q R ∧ Cleared ell (infl sigma (k+j) X) (lft ell R) (rgt ell R)

/-- A placed letter none of whose descendants is ever cleared. -/
def Persistent (sigma : Subst n) (ell : Fin n → ℝ) (X : Fin n → Lau n) (k : ℕ) (Q : Tile n) : Prop :=
  ∀ j R, Below sigma j Q R → ¬ Cleared ell (infl sigma (k+j) X) (lft ell R) (rgt ell R)

theorem not_slow_iff {X : Fin n → Lau n} : ¬ Slow sigma ell X ↔ ∃ k Q, Persistent sigma ell X k Q := by
  unfold Slow Persistent
  push Not
  rfl

theorem Persistent.below {X : Fin n → Lau n} {k i : ℕ} {Q Q' : Tile n} (h : Persistent sigma ell X k Q)
    (l : Below sigma i Q Q') : Persistent sigma ell X (k+i) Q' := by
  intro j R r
  rw [add_assoc]
  exact h (i+j) R (below_trans l r)

theorem slow_zero : Slow sigma ell (0 : Fin n → Lau n) := fun k Q =>
  ⟨0, Q, below_refl sigma Q, by rw [infl_zero]; exact cleared_zero _ _⟩

theorem Slow.add (lengths : sigma.LengthVec beta ell) (hb : 0 ≤ beta) {X Y : Fin n → Lau n}
    (hX : Slow sigma ell X) (hY : Slow sigma ell Y) : Slow sigma ell (X+Y) := by
  intro k Q
  obtain ⟨j, R, l, cx⟩ := hX k Q
  obtain ⟨i, S, m, cy⟩ := hY (k+j) R
  refine ⟨j+i, S, below_trans l m, ?_⟩
  rw [infl_add, ← add_assoc]
  obtain ⟨s₁, s₂⟩ := below_inside lengths m
  exact (cx.infl lengths hb i).mono s₁ (by simpa only [rgt] using s₂) |>.add cy

theorem Slow.zsmul {X : Fin n → Lau n} (c : ℤ) (h : Slow sigma ell X) : Slow sigma ell (c • X) := by
  intro k Q
  obtain ⟨j, R, l, cx⟩ := h k Q
  refine ⟨j, R, l, ?_⟩
  have e : infl sigma (k+j) (c • X) = c • infl sigma (k+j) X := by
    rw [← smul_one_smul (Lau n) c X, infl_smul, map_zsmul, map_one, smul_one_smul]
  rw [e]
  exact cx.zsmul c

theorem Slow.neg {X : Fin n → Lau n} (h : Slow sigma ell X) : Slow sigma ell (-X) := by
  simpa using h.zsmul (-1)

theorem Slow.sub (lengths : sigma.LengthVec beta ell) (hb : 0 ≤ beta) {X Y : Fin n → Lau n}
    (hX : Slow sigma ell X) (hY : Slow sigma ell Y) : Slow sigma ell (X-Y) := by
  rw [sub_eq_add_neg]; exact hX.add lengths hb hY.neg

theorem Slow.sum {ι : Type*} (lengths : sigma.LengthVec beta ell) (hb : 0 ≤ beta) (s : Finset ι)
    (f : ι → Fin n → Lau n) (h : ∀ i ∈ s, Slow sigma ell (f i)) : Slow sigma ell (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (slow_zero : Slow sigma ell 0)
  | insert a s hs ih =>
    rw [Finset.sum_insert hs]
    exact (h a (Finset.mem_insert_self _ _)).add lengths hb (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem Slow.mon_smul {X : Fin n → Lau n} (w : Fin n → ℤ) (h : Slow sigma ell X) :
    Slow sigma ell (mon w • X) := by
  intro k Q
  obtain ⟨j, R, l, cx⟩ := h k (shift (-((sigma.mat^k) *ᵥ w)) Q)
  refine ⟨j, shift ((sigma.mat^(k+j)) *ᵥ w) R, ?_, ?_⟩
  · have := below_shift ((sigma.mat^k) *ᵥ w) l
    simp only [shift, neg_add_cancel_right, Matrix.mulVec_mulVec, ← pow_add] at this
    simpa only [shift, add_comm j k] using this
  · rw [infl_smul, mu_mon, lft_shift, rgt_shift]
    exact cx.mon_smul _

theorem Slow.smul (lengths : sigma.LengthVec beta ell) (hb : 0 ≤ beta) {X : Fin n → Lau n}
    (h : Slow sigma ell X) (f : Lau n) : Slow sigma ell (f • X) := by
  have e : f • X = ∑ v ∈ f.coeff.support, f.coeff v • (mon v • X) := by
    conv_lhs => rw [expand f, Finset.sum_smul]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [single_eq_zsmul_mon, smul_assoc]
  rw [e]
  exact Slow.sum lengths hb _ _ fun v _ => (h.mon_smul v).zsmul _

theorem Slow.inflate {X : Fin n → Lau n} (h : Slow sigma ell X) (i : ℕ) :
    Slow sigma ell (infl sigma i X) := by
  intro k Q
  obtain ⟨j, R, l, c⟩ := h (i+k) Q
  refine ⟨j, R, l, ?_⟩
  rw [infl_comp, show i + (k+j) = i+k+j by omega]
  exact c

theorem Slow.of_infl (lengths : sigma.LengthVec beta ell) (hb : 0 < beta) {X : Fin n → Lau n} (K : ℕ)
    (h : Slow sigma ell (infl sigma K X)) : Slow sigma ell X := by
  intro k Q
  obtain ⟨Q₁, l₁, -, -⟩ := below_exists (m := K) (t := beta^K * lft ell Q) lengths (P := Q) le_rfl
    (mul_lt_mul_of_pos_left (lft_lt_rgt lengths Q) (pow_pos hb K))
  obtain ⟨j, R, l, c⟩ := h k Q₁
  refine ⟨K+j, R, below_trans l₁ l, ?_⟩
  rw [infl_comp, show K + (k+j) = k+(K+j) by omega] at c
  exact c

end Definition

section Saturation

variable {sigma : Subst n} {beta : ℝ} {ell : Fin n → ℝ}

/-- The support radius of a chain: `∑ₐ ∑_{v ∈ supp Xₐ} |ℓ(v)|`. -/
noncomputable def suppRad (ell : Fin n → ℝ) (X : Fin n → Lau n) : ℝ :=
  ∑ a, ∑ v ∈ (X a).coeff.support, |observedLength ell v|

theorem suppRad_nonneg (ell : Fin n → ℝ) (X : Fin n → Lau n) : 0 ≤ suppRad ell X :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

/-- Every tile of the `k`-th inflation of a chain lies within `(suppRad X + Λ) βᵏ`, `Λ = ∑ ℓ`. -/
theorem support_bound (lengths : sigma.LengthVec beta ell) (hb : 0 < beta) (X : Fin n → Lau n) :
    ∀ k b v, v ∈ (infl sigma k X b).coeff.support →
      |observedLength ell v| ≤ (suppRad ell X + ∑ a, ell a) * beta^k := by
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
  intro k b v hv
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
  show |observedLength ell v| ≤ (r + roof) * beta^k
  linarith

/-- The inflated multiplier is supported on `M^K ℤⁿ`. -/
theorem mu_support {K : ℕ} {f : Lau n} {w : Fin n → ℤ} (hw : (mu sigma K f).coeff w ≠ 0) :
    ∃ v, w = (sigma.mat^K) *ᵥ v := by
  classical
  by_contra hno
  push Not at hno
  apply hw
  rw [expand f, map_sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun v _ => ?_
  rw [mu_single, AddMonoidAlgebra.coeff_single, Finsupp.single_apply, if_neg (fun h => hno v h.symm)]

end Saturation

section Division

variable {sigma : Subst n} {beta : ℝ} {ell : Fin n → ℝ}

theorem shift_shift (a b : Fin n → ℤ) (Q : Tile n) : shift a (shift b Q) = shift (b + a) Q := by
  simp only [shift, add_assoc]

theorem shift_zero' (Q : Tile n) : shift 0 Q = Q := by simp [shift]

theorem coef_sum {ι : Type*} (s : Finset ι) (f : ι → Fin n → Lau n) (T : Tile n) :
    coef (∑ i ∈ s, f i) T = ∑ i ∈ s, coef (f i) T := by
  unfold coef
  rw [Finset.sum_apply, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]

/-- Coefficients of an inflated multiple: a signed sum of shifted coefficients. -/
theorem coef_infl_smul (D : ℕ) (f : Lau n) (Y : Fin n → Lau n) (T : Tile n) :
    coef (infl sigma D (f • Y)) T =
      ∑ v ∈ f.coeff.support, f.coeff v * coef (infl sigma D Y) (shift (-((sigma.mat^D) *ᵥ v)) T) := by
  rw [infl_smul]
  conv_lhs => rw [expand f, map_sum, Finset.sum_smul]
  rw [coef_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [mu_single, single_eq_zsmul_mon, smul_assoc, coef_zsmul, coef_mon_smul]

/-- The first tile of an inflated letter starts at the inflated start. -/
theorem below_first (lengths : sigma.LengthVec beta ell) (hb : 0 < beta) (i : ℕ) (Q : Tile n) :
    ∃ Q₁, Below sigma i Q Q₁ ∧ lft ell Q₁ = beta^i * lft ell Q := by
  obtain ⟨Q₁, l, a, -⟩ := below_exists (m := i) (t := beta^i * lft ell Q) lengths (P := Q) le_rfl
    (mul_lt_mul_of_pos_left (lft_lt_rgt lengths Q) (pow_pos hb i))
  exact ⟨Q₁, l, le_antisymm a (below_inside lengths l).1⟩

/-- Shifting a descendant pair by an inflated vector. -/
theorem below_shift_pow {m k : ℕ} {P Q : Tile n} (u : Fin n → ℤ) (h : Below sigma m P Q) :
    Below sigma m (shift ((sigma.mat^k) *ᵥ u) P) (shift ((sigma.mat^(k+m)) *ᵥ u) Q) := by
  have := below_shift ((sigma.mat^k) *ᵥ u) h
  rwa [Matrix.mulVec_mulVec, ← pow_add, add_comm m k] at this

theorem overlap_shift {T R : Tile n} (w : Fin n → ℤ) (h : ¬ (rgt ell T ≤ lft ell R ∨ rgt ell R ≤ lft ell T)) :
    ¬ (rgt ell (shift w T) ≤ lft ell (shift w R) ∨ rgt ell (shift w R) ≤ lft ell (shift w T)) := by
  rw [lft_shift, lft_shift, rgt_shift, rgt_shift]
  intro c; apply h
  rcases c with c | c
  · left; linarith
  · right; linarith

theorem persistent_infl_iff {Y : Fin n → Lau n} {i L : ℕ} {Q : Tile n} :
    Persistent sigma ell (infl sigma i Y) L Q ↔ Persistent sigma ell Y (i+L) Q := by
  unfold Persistent
  simp only [infl_comp, add_assoc]

theorem Persistent.not_slow {X : Fin n → Lau n} {L : ℕ} {W : Tile n} (p : Persistent sigma ell X L W) :
    ¬ Slow sigma ell X := fun s => by
  obtain ⟨j, R, l, c⟩ := s L W
  exact p j R l c

/-- A word is at least as long as its number of letters times the shortest letter. -/
theorem length_mul_le_len {m : ℝ} (hm : ∀ a, m ≤ ell a) (w : List (Fin n)) :
    (w.length : ℝ) * m ≤ len ell w := by
  induction w with
  | nil => simp [len_nil]
  | cons a w ih => rw [len_cons, List.length_cons]; push_cast; linarith [hm a]

/-- With positive lengths and a positive eigenvalue, the eigenvalue is at least `1`. -/
theorem one_le_beta (lengths : sigma.LengthVec beta ell) (hb : 0 < beta) (a : Fin n) : 1 ≤ beta := by
  obtain ⟨b, -, least⟩ := Finset.exists_min_image Finset.univ ell ⟨a, Finset.mem_univ a⟩
  have e := sigma.len_img lengths b
  have lb := lengths.1 b
  cases h : sigma.img b with
  | nil =>
    rw [h, len_nil] at e
    exact absurd e (mul_pos hb lb).ne
  | cons c w =>
    rw [h, len_cons] at e
    have hw : 0 ≤ len ell w := List.sum_nonneg fun x hx => by
      obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx; exact (lengths.1 y).le
    have hbc := least c (Finset.mem_univ c)
    by_contra lt
    push Not at lt
    exact (mul_lt_of_lt_one_left lb lt).not_ge (hbc.trans ((le_add_of_nonneg_right hw).trans e.le))

/-- Equal iterated images give equal matrix powers. -/
theorem mat_pow_eq_of_iter {k l : ℕ} (h : ∀ a, sigma.iter k a = sigma.iter l a) :
    sigma.mat^k = sigma.mat^l := by
  have col (M : Matrix (Fin n) (Fin n) ℤ) (b : Fin n) : M *ᵥ Pi.single b 1 = fun a => M a b := by
    funext a; simp [Matrix.mulVec_single]
  have e (m : ℕ) (b : Fin n) : (sigma.mat^m) *ᵥ Pi.single b 1 = ab (sigma.iter m b) := by
    have := ab_flatMap_iter sigma m [b]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, ab_cons, ab_nil, add_zero] at this
    exact this.symm
  ext a b
  have := congrFun ((col _ b).symm.trans ((e k b).trans ((congrArg ab (h b)).trans ((e l b).symm.trans (col _ b))))) a
  exact this

theorem infl_eq_of_iter {k l : ℕ} (h : ∀ a, sigma.iter k a = sigma.iter l a) (X : Fin n → Lau n) :
    infl sigma k X = infl sigma l X := by
  have hm : mu sigma k = mu sigma l := by unfold mu; rw [mat_pow_eq_of_iter h]
  unfold infl
  simp only [hm, h]

/-- **Neutral inflation is eventually idempotent**: for `β = 1` the iterated images keep their
lengths, so they repeat, and some `infl N` with `N ≥ 1` is idempotent. -/
theorem neutral_idempotent (lengths : sigma.LengthVec beta ell) (one : beta = 1) :
    ∃ N, 1 ≤ N ∧ ∀ X : Fin n → Lau n, infl sigma N (infl sigma N X) = infl sigma N X := by
  classical
  by_cases hn : Nonempty (Fin n)
  · obtain ⟨a₀⟩ := hn
    obtain ⟨b, -, least⟩ := Finset.exists_min_image Finset.univ ell ⟨a₀, Finset.mem_univ a₀⟩
    have mb := lengths.1 b
    let C : ℕ := ⌊(∑ c, ell c) / ell b⌋₊
    have bound (k : ℕ) (a : Fin n) : (sigma.iter k a).length ≤ C := by
      have l1 := length_mul_le_len (fun c => least c (Finset.mem_univ c)) (sigma.iter k a)
      rw [sigma.len_iter lengths, one, one_pow, one_mul] at l1
      have l2 : ell a ≤ ∑ c, ell c := Finset.single_le_sum (fun c _ => (lengths.1 c).le) (Finset.mem_univ a)
      refine Nat.le_floor ?_
      rw [le_div_iff₀ mb]
      linarith
    have fin : (Set.pi Set.univ (fun _ : Fin n => {l : List (Fin n) | l.length ≤ C})).Finite :=
      Set.Finite.pi fun _ => List.finite_length_le _ _
    obtain ⟨k₀, k₁, lt, eq⟩ := fin.exists_lt_map_eq_of_forall_mem (f := fun k => sigma.iter k)
      fun k => Set.mem_univ_pi.mpr fun a => bound k a
    obtain ⟨p, rfl⟩ : ∃ p, k₁ = k₀ + (p+1) := ⟨k₁ - k₀ - 1, by omega⟩
    have per (m r : ℕ) (a : Fin n) : sigma.iter (k₀ + m * (p+1) + r) a = sigma.iter (k₀ + r) a := by
      induction m generalizing r with
      | zero => simp
      | succ m ih =>
        rw [show k₀ + (m+1) * (p+1) + r = (k₀ + (p+1)) + (m * (p+1) + r) by ring, sigma.iter_add,
          ← congrFun eq a, ← sigma.iter_add, ← add_assoc, ih]
    set N := (k₀ + 1) * (p+1)
    refine ⟨N, Nat.one_le_iff_ne_zero.mpr (by positivity), fun X => ?_⟩
    rw [infl_comp]
    refine infl_eq_of_iter (fun a => ?_) X
    have hk : k₀ + 1 ≤ N := Nat.le_mul_of_pos_right _ (Nat.succ_pos p)
    have := per (k₀ + 1) (N - k₀) a
    rwa [show k₀ + (k₀+1) * (p+1) + (N - k₀) = N + N by omega, show k₀ + (N - k₀) = N by omega] at this
  · refine ⟨1, le_rfl, fun X => ?_⟩
    funext a
    exact (hn ⟨a⟩).elim

/-- **Fixed points of a neutral inflation persist**: a nonzero tile of `Z = infl N Z` is persistent. -/
theorem persistent_of_fixed (lengths : sigma.LengthVec beta ell) (one : beta = 1) {N : ℕ} (hN : 1 ≤ N)
    {Z : Fin n → Lau n} (fix : infl sigma N Z = Z) {T : Tile n} (hT : coef Z T ≠ 0) :
    Persistent sigma ell Z 0 T := by
  have iter (m : ℕ) : infl sigma (N * (m+1)) Z = Z := by
    induction m with
    | zero => rw [zero_add, mul_one, fix]
    | succ m ih => rw [show N * (m+1+1) = N * (m+1) + N by ring, ← infl_comp, ih, fix]
  intro j R r c
  have c' := c.infl lengths (by rw [one]; exact zero_le_one) (N * (j+1) - j)
  rw [zero_add, show j + (N * (j+1) - j) = N * (j+1) by
    have : j ≤ N * (j+1) := (Nat.le_succ j).trans (Nat.le_mul_of_pos_left (j+1) hN)
    omega, iter, one, one_pow, one_mul, one_mul] at c'
  obtain ⟨i₁, i₂⟩ := below_inside lengths r
  simp only [one, one_pow, one_mul] at i₁ i₂
  have lR := lft_lt_rgt lengths R
  have lT := lft_lt_rgt lengths T
  rcases c' T hT with h | h <;> linarith

/-- Coefficients of an inflated multiplier along an injective-on-support level. -/
theorem mu_coeff_of_separated (lengths : sigma.LengthVec beta ell) (hb : 0 < beta) {f : Lau n}
    (separated : ∀ v ∈ f.coeff.support, ∀ z ∈ f.coeff.support, observedLength ell v = observedLength ell z → v = z)
    (k : ℕ) {v : Fin n → ℤ} (hv : v ∈ f.coeff.support) :
    (mu sigma k f).coeff ((sigma.mat^k) *ᵥ v) = f.coeff v := by
  classical
  conv_lhs => rw [expand f, map_sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  rw [Finset.sum_eq_single v]
  · rw [mu_single, AddMonoidAlgebra.coeff_single, Finsupp.single_apply, if_pos rfl]
  · intro u hu ne
    rw [mu_single, AddMonoidAlgebra.coeff_single, Finsupp.single_apply, if_neg]
    intro e
    refine ne (separated u hu v hv ?_)
    have := congrArg (observedLength ell) e
    rw [length_pow lengths, length_pow lengths] at this
    exact mul_left_cancel₀ (pow_pos hb k).ne' this
  · intro h; exact absurd hv h

/-- **Neutral division**: for `β = 1`, a separated nonzero multiplier cancels from a slow chain. -/
theorem Slow.of_smul_neutral (lengths : sigma.LengthVec beta ell) (one : beta = 1) {f : Lau n} (ne : f ≠ 0)
    (separated : ∀ v ∈ f.coeff.support, ∀ z ∈ f.coeff.support, observedLength ell v = observedLength ell z → v = z)
    {X : Fin n → Lau n} (h : Slow sigma ell (f • X)) : Slow sigma ell X := by
  classical
  obtain ⟨N, hN, idem⟩ := neutral_idempotent lengths one (sigma := sigma)
  have hb : (0:ℝ) < beta := by rw [one]; exact one_pos
  by_cases hY : infl sigma N X = 0
  · intro k Q
    obtain ⟨R, l, -⟩ := below_first lengths hb N Q
    refine ⟨N, R, l, ?_⟩
    rw [add_comm, ← infl_comp, hY, infl_zero]
    exact cleared_zero _ _
  · exfalso
    obtain ⟨a, ha⟩ : ∃ a, infl sigma N X a ≠ 0 := by
      by_contra no; push Not at no; exact hY (funext no)
    obtain ⟨v₀, hv₀⟩ : ∃ v, f.coeff v ≠ 0 := by
      by_contra no; push Not at no; exact ne (by ext v; simpa using no v)
    have hmu : mu sigma N f ≠ 0 := by
      intro z
      have := mu_coeff_of_separated lengths hb separated N (Finsupp.mem_support_iff.mpr hv₀)
      rw [z] at this
      exact hv₀ (by simpa using this.symm)
    have nz : infl sigma N (f • X) a ≠ 0 := by
      rw [infl_smul, Pi.smul_apply, smul_eq_mul]
      exact mul_ne_zero hmu ha
    obtain ⟨w, hw⟩ : ∃ w, (infl sigma N (f • X) a).coeff w ≠ 0 := by
      by_contra no; push Not at no; exact nz (by ext v; simpa using no v)
    have p := persistent_of_fixed lengths one hN (idem (f • X)) (T := (a, w)) hw
    exact (persistent_infl_iff.mp p).not_slow h

/-- **Division.** A multiplier whose monomials have pairwise distinct lengths cannot turn a dense
letter into a slow chain: the leftmost dense letter, carried by the leftmost monomial, stays dense. -/
theorem persistent_smul (lengths : sigma.LengthVec beta ell) (expands : 1 < beta) {f : Lau n} (ne : f ≠ 0)
    (separated : ∀ v ∈ f.coeff.support, ∀ z ∈ f.coeff.support, observedLength ell v = observedLength ell z → v = z)
    {X : Fin n → Lau n} {k : ℕ} {Q : Tile n} (h : Persistent sigma ell X k Q) :
    ∃ k' Q', Persistent sigma ell (f • X) k' Q' := by
  classical
  have hb : 0 < beta := zero_lt_one.trans expands
  set V := f.coeff.support with hV
  have some : V.Nonempty := by
    rw [hV, Finsupp.support_nonempty_iff]
    intro z; exact ne (by ext v; rw [z]; rfl)
  obtain ⟨v₀, hv₀, least⟩ := Finset.exists_min_image V (observedLength ell) some
  have sep (v : Fin n → ℤ) (hv : v ∈ V.erase v₀) : observedLength ell v₀ < observedLength ell v := by
    rcases (least v (Finset.mem_of_mem_erase hv)).lt_or_eq with x | x
    · exact x
    · exact absurd (separated _ hv₀ _ (Finset.mem_of_mem_erase hv) x).symm (Finset.ne_of_mem_erase hv)
  obtain ⟨δ, δ0, gap⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ v ∈ V.erase v₀, δ ≤ observedLength ell v - observedLength ell v₀ := by
    by_cases hE : (V.erase v₀).Nonempty
    · refine ⟨(V.erase v₀).inf' hE (fun v => observedLength ell v - observedLength ell v₀), ?_,
        fun v hv => Finset.inf'_le _ hv⟩
      exact (Finset.lt_inf'_iff hE).mpr fun v hv => sub_pos.mpr (sep v hv)
    · exact ⟨1, one_pos, fun v hv => absurd ⟨v, hv⟩ hE⟩
  have sup := support_bound lengths hb X
  set L := suppRad ell X + ∑ a : Fin n, ell a with hL
  have L0 : 0 ≤ L := add_nonneg (suppRad_nonneg ell X) (Finset.sum_nonneg fun a _ => (lengths.1 a).le)
  set Λ := ∑ a : Fin n, ell a with hΛ
  have cap (a : Fin n) : ell a ≤ Λ := Finset.single_le_sum (fun b _ => (lengths.1 b).le) (Finset.mem_univ a)
  have Λ0 : 0 ≤ Λ := Finset.sum_nonneg fun b _ => (lengths.1 b).le
  set c := -L - Λ with hc
  have lower (k : ℕ) (Q : Tile n) (d : Persistent sigma ell X k Q) : beta^k * c < lft ell Q := by
    have nd := d 0 Q (below_refl sigma Q)
    simp only [Cleared, add_zero, not_forall, not_or, not_le] at nd
    obtain ⟨T, hT, x, y⟩ := nd
    have hv : T.2 ∈ (infl sigma k X T.1).coeff.support := Finsupp.mem_support_iff.mpr hT
    have s := abs_le.mp (sup k T.1 T.2 hv)
    have p1 : 1 ≤ beta^k := one_le_pow₀ expands.le
    have : lft ell T = observedLength ell T.2 := rfl
    have r : rgt ell Q = lft ell Q + ell Q.1 := rfl
    have := cap Q.1
    rw [hc]
    linarith [mul_nonneg (sub_nonneg.mpr p1) Λ0]
  -- the descent, measured in steps of `δ/2`
  have main : ∀ N : ℕ, ∀ k Q, Persistent sigma ell X k Q → lft ell Q < beta^k * (c + N * (δ/2)) →
      ∃ k' Q', Persistent sigma ell (f • X) k' Q' := by
    intro N
    induction N with
    | zero =>
      intro k Q d hQ
      have := lower k Q d
      simp only [Nat.cast_zero, zero_mul, add_zero] at hQ
      linarith
    | succ N ih =>
      intro k Q d hQ
      obtain ⟨i, hi⟩ := pow_unbounded_of_one_lt (Λ / (δ/4)) expands
      have pk : 1 ≤ beta^k := one_le_pow₀ expands.le
      have big : Λ < beta^(k+i) * (δ/4) := by
        rw [div_lt_iff₀ (by positivity)] at hi
        rw [pow_add]
        linarith [mul_nonneg (sub_nonneg.mpr pk) (mul_pos (pow_pos hb i) (by positivity : (0:ℝ) < δ/4)).le]
      obtain ⟨Q₁, l₁, e₁⟩ := below_first lengths hb i Q
      have d₁ : Persistent sigma ell X (k+i) Q₁ := d.below l₁
      set k₁ := k+i with hk₁
      let Qv : (Fin n → ℤ) → Tile n := fun v => shift ((sigma.mat^k₁) *ᵥ (v₀ - v)) Q₁
      by_cases B : ∃ v ∈ V.erase v₀, ∃ m R, Below sigma m (Qv v) R ∧ Persistent sigma ell X (k₁+m) R
      · obtain ⟨v, hv, m, R, lR, dR⟩ := B
        refine ih (k₁+m) R dR ?_
        have pk₁ : 0 < beta^k₁ := pow_pos hb _
        have pm : 0 < beta^m := pow_pos hb _
        have r₁ : rgt ell (Qv v) = lft ell Q₁ + ell Q₁.1 +
            beta^k₁ * (observedLength ell v₀ - observedLength ell v) := by
          simp only [Qv, rgt_shift, length_pow lengths, length_sub]
          rfl
        have g := gap v hv
        have hQ₁ : lft ell Q₁ < beta^k₁ * (c + (N+1) * (δ/2)) := by
          rw [e₁, hk₁, pow_add, mul_comm (beta^k) (beta^i), mul_assoc]
          push_cast at hQ
          exact mul_lt_mul_of_pos_left hQ (pow_pos hb i)
        have top : rgt ell (Qv v) ≤ beta^k₁ * (c + N * (δ/2)) := by
          rw [r₁]
          have := cap Q₁.1
          linarith [mul_le_mul_of_nonneg_left g pk₁.le]
        have := (below_inside lengths lR).2
        have := lft_lt_rgt lengths R
        rw [pow_add]
        linarith [mul_le_mul_of_nonneg_left top pm.le]
      · push Not at B
        -- clear every other translate on a common descendant of `Q₁`
        have nest : ∀ W : Finset (Fin n → ℤ), W ⊆ V.erase v₀ → ∃ d S, Below sigma d Q₁ S ∧
            ∀ v ∈ W, Cleared ell (infl sigma (k₁+d) X)
              (lft ell (shift ((sigma.mat^(k₁+d)) *ᵥ (v₀ - v)) S))
              (rgt ell (shift ((sigma.mat^(k₁+d)) *ᵥ (v₀ - v)) S)) := by
          intro W
          induction W using Finset.induction_on with
          | empty => exact fun _ => ⟨0, Q₁, below_refl sigma Q₁, fun v hv => absurd hv (Finset.notMem_empty v)⟩
          | insert w W hw ihW =>
            intro sub
            obtain ⟨d, S, lS, cS⟩ := ihW ((Finset.subset_insert w W).trans sub)
            have lw : Below sigma d (Qv w) (shift ((sigma.mat^(k₁+d)) *ᵥ (v₀ - w)) S) :=
              below_shift_pow (v₀ - w) lS
            have nd := B w (sub (Finset.mem_insert_self w W)) d _ lw
            simp only [Persistent, not_forall, not_not, exists_prop] at nd
            obtain ⟨j, R', lR', cR'⟩ := nd
            refine ⟨d+j, shift ((sigma.mat^(k₁+d+j)) *ᵥ (w - v₀)) R', ?_, ?_⟩
            · refine below_trans lS ?_
              have := below_shift_pow (k := k₁+d) (w - v₀) lR'
              rwa [shift_shift, show (sigma.mat^(k₁+d)) *ᵥ (v₀ - w) + (sigma.mat^(k₁+d)) *ᵥ (w - v₀) = 0 by
                rw [← Matrix.mulVec_add]; simp, shift_zero'] at this
            · intro v hv
              rw [← add_assoc]
              rcases Finset.mem_insert.mp hv with rfl | hv
              · rw [shift_shift, ← Matrix.mulVec_add, show v - v₀ + (v₀ - v) = 0 by abel,
                  Matrix.mulVec_zero, shift_zero']
                exact cR'
              · have c₀ := (cS v hv).infl lengths hb.le j
                have l' : Below sigma j (shift ((sigma.mat^(k₁+d)) *ᵥ (v₀ - v)) S)
                    (shift ((sigma.mat^(k₁+d+j)) *ᵥ (v₀ - v))
                      (shift ((sigma.mat^(k₁+d+j)) *ᵥ (w - v₀)) R')) := by
                  refine below_shift_pow (v₀ - v) ?_
                  have := below_shift_pow (k := k₁+d) (w - v₀) lR'
                  rwa [shift_shift, show (sigma.mat^(k₁+d)) *ᵥ (v₀ - w) + (sigma.mat^(k₁+d)) *ᵥ (w - v₀) = 0 by
                    rw [← Matrix.mulVec_add]; simp, shift_zero'] at this
                obtain ⟨i₁, i₂⟩ := below_inside lengths l'
                exact c₀.mono i₁ (by simpa only [rgt] using i₂)
        obtain ⟨d, S, lS, cS⟩ := nest (V.erase v₀) le_rfl
        refine ⟨k₁+d, shift ((sigma.mat^(k₁+d)) *ᵥ v₀) S, fun j R lR cR => ?_⟩
        set D := k₁+d+j with hD
        have l₀ : Below sigma j S (shift (-((sigma.mat^D) *ᵥ v₀)) R) := by
          have := below_shift_pow (k := k₁+d) (-v₀) lR
          rwa [shift_shift, show (sigma.mat^(k₁+d)) *ᵥ v₀ + (sigma.mat^(k₁+d)) *ᵥ (-v₀) = 0 by
            rw [← Matrix.mulVec_add]; simp, shift_zero', Matrix.mulVec_neg] at this
        have nd := d₁.below lS j _ l₀
        simp only [Cleared, not_forall, exists_prop] at nd
        obtain ⟨T, hT, ov⟩ := nd
        have ov' := overlap_shift ((sigma.mat^D) *ᵥ v₀) ov
        rw [shift_shift, show -((sigma.mat^D) *ᵥ v₀) + (sigma.mat^D) *ᵥ v₀ = 0 by abel, shift_zero'] at ov'
        have val : coef (infl sigma D (f • X)) (shift ((sigma.mat^D) *ᵥ v₀) T) =
            f.coeff v₀ * coef (infl sigma D X) T := by
          rw [coef_infl_smul, Finset.sum_eq_single_of_mem v₀ hv₀]
          · rw [shift_shift, show (sigma.mat^D) *ᵥ v₀ + -((sigma.mat^D) *ᵥ v₀) = 0 by abel, shift_zero']
          · intro v hv hne
            have hv' : v ∈ V.erase v₀ := Finset.mem_erase.mpr ⟨hne, hv⟩
            have zero : coef (infl sigma D X) (shift (-((sigma.mat^D) *ᵥ v)) (shift ((sigma.mat^D) *ᵥ v₀) T)) = 0 := by
              by_contra nz
              have c₀ := (cS v hv').infl lengths hb.le j
              have l' := below_shift_pow (k := k₁+d) (v₀ - v) l₀
              obtain ⟨i₁, i₂⟩ := below_inside lengths l'
              have ov'' := overlap_shift ((sigma.mat^D) *ᵥ (v₀ - v)) ov
              rw [shift_shift, show (sigma.mat^D) *ᵥ v₀ + -((sigma.mat^D) *ᵥ v) = (sigma.mat^D) *ᵥ (v₀ - v) by
                rw [Matrix.mulVec_sub]; abel] at nz
              rw [← hD] at c₀ l' i₁ i₂
              rcases c₀ _ nz with x | x
              · exact ov'' (Or.inl (x.trans i₁))
              · exact ov'' (Or.inr ((by simpa only [rgt] using i₂ : _ ≤ _).trans x))
            rw [zero, mul_zero]
        have nz : coef (infl sigma D (f • X)) (shift ((sigma.mat^D) *ᵥ v₀) T) ≠ 0 := by
          rw [val]
          exact mul_ne_zero (Finsupp.mem_support_iff.mp hv₀) hT
        exact ov' (cR _ nz)
  obtain ⟨N, hN⟩ := exists_nat_gt ((lft ell Q / beta^k - c) / (δ/2))
  refine main N k Q h ?_
  have pk := pow_pos hb k
  rw [div_lt_iff₀ (by positivity), sub_lt_iff_lt_add, div_lt_iff₀ pk] at hN
  linarith [mul_comm (beta^k) (c + N * (δ/2))]

theorem Slow.of_smul_local (lengths : sigma.LengthVec beta ell) (hb : 0 < beta) {f : Lau n} (ne : f ≠ 0)
    (separated : ∀ v ∈ f.coeff.support, ∀ z ∈ f.coeff.support, observedLength ell v = observedLength ell z → v = z)
    {X : Fin n → Lau n} (h : Slow sigma ell (f • X)) : Slow sigma ell X := by
  by_contra hX
  obtain ⟨k, Q, d⟩ := not_slow_iff.mp hX
  rcases (one_le_beta lengths hb Q.1).eq_or_lt with e | expands
  · exact hX (Slow.of_smul_neutral lengths e.symm ne separated h)
  · exact not_slow_iff.mpr (persistent_smul lengths expands ne separated d) h

/-- Division with dying ghosts: if a vector of length zero is killed by `M^K`, a multiplier
whose `K`-fold inflation is nonzero can be cancelled from a slow chain. -/
theorem Slow.of_smul (lengths : sigma.LengthVec beta ell) (hb : 0 < beta) {K : ℕ}
    (nil : ∀ D, observedLength ell D = 0 → (sigma.mat^K) *ᵥ D = 0) {f : Lau n} (ne : mu sigma K f ≠ 0)
    {X : Fin n → Lau n} (h : Slow sigma ell (f • X)) : Slow sigma ell X := by
  refine Slow.of_infl lengths hb K ?_
  have h' := h.inflate K
  rw [infl_smul] at h'
  refine Slow.of_smul_local lengths hb ne ?_ h'
  intro v hv z hz e
  obtain ⟨v',rfl⟩ := mu_support (Finsupp.mem_support_iff.mp hv)
  obtain ⟨z',rfl⟩ := mu_support (Finsupp.mem_support_iff.mp hz)
  have l : observedLength ell (v' - z') = 0 := by
    rw [length_pow lengths, length_pow lengths] at e
    rw [length_sub]
    have := mul_left_cancel₀ (pow_pos hb K).ne' e
    linarith
  have := nil _ l
  rw [Matrix.mulVec_sub, sub_eq_zero] at this
  exact this

end Division

section PersistentTops

variable {n : ℕ} {sigma : Subst n} {beta : ℝ} {ell : Fin n → ℝ}

theorem not_persistent {X : Fin n → Lau n} {k : ℕ} {Q : Tile n} :
    ¬ Persistent sigma ell X k Q ↔
      ∃ j R, Below sigma j Q R ∧ Cleared ell (infl sigma (k+j) X) (lft ell R) (rgt ell R) := by
  unfold Persistent; push Not; rfl

theorem Cleared.sub {Y Z : Fin n → Lau n} {a b : ℝ} (hY : Cleared ell Y a b) (hZ : Cleared ell Z a b) :
    Cleared ell (Y - Z) a b := by
  rw [sub_eq_add_neg, ← neg_one_zsmul]
  exact hY.add (hZ.zsmul (-1))

theorem infl_zsmul (k : ℕ) (c : ℤ) (X : Fin n → Lau n) : infl sigma k (c • X) = c • infl sigma k X := by
  rw [← smul_one_smul (Lau n) c X, infl_smul, map_zsmul, map_one, smul_one_smul]

theorem infl_mon_smul (k : ℕ) (w : Fin n → ℤ) (X : Fin n → Lau n) :
    infl sigma k (mon w • X) = mon ((sigma.mat^k) *ᵥ w) • infl sigma k X := by
  rw [infl_smul, mu_mon]

/-- `E` has no persistent tile below `W`. -/
def Shed (sigma : Subst n) (ell : Fin n → ℝ) (E : Fin n → Lau n) (L : ℕ) (W : Tile n) : Prop :=
  ∀ j R, Below sigma j W R → ¬ Persistent sigma ell E (L+j) R

theorem shed_zero {L : ℕ} {W : Tile n} : Shed sigma ell 0 L W := fun _ R _ p =>
  p 0 R (below_refl sigma R) (by rw [infl_zero]; exact cleared_zero _ _)

theorem Shed.add (lengths : sigma.LengthVec beta ell) (hb : 0 ≤ beta) {E F : Fin n → Lau n} {L : ℕ}
    {W : Tile n} (hE : Shed sigma ell E L W) (hF : Shed sigma ell F L W) : Shed sigma ell (E+F) L W := by
  intro j R r p
  obtain ⟨j₁, R₁, l₁, c₁⟩ := not_persistent.mp (hE j R r)
  obtain ⟨j₂, R₂, l₂, c₂⟩ := not_persistent.mp (hF (j+j₁) R₁ (below_trans r l₁))
  obtain ⟨s₁, s₂⟩ := below_inside lengths l₂
  have e := (c₁.infl lengths hb j₂).mono s₁ s₂
  rw [show L + j + j₁ + j₂ = L + (j + j₁) + j₂ by omega] at e
  refine p (j₁+j₂) R₂ (below_trans l₁ l₂) ?_
  rw [infl_add, show L + j + (j₁ + j₂) = L + (j + j₁) + j₂ by omega]
  exact e.add c₂

theorem Shed.zsmul {E : Fin n → Lau n} {L : ℕ} {W : Tile n} (c : ℤ) (h : Shed sigma ell E L W) :
    Shed sigma ell (c • E) L W := by
  intro j R r p
  obtain ⟨j₁, R₁, l₁, c₁⟩ := not_persistent.mp (h j R r)
  refine p j₁ R₁ l₁ ?_
  rw [infl_zsmul]
  exact c₁.zsmul c

theorem Shed.neg {E : Fin n → Lau n} {L : ℕ} {W : Tile n} (h : Shed sigma ell E L W) :
    Shed sigma ell (-E) L W := by
  simpa using h.zsmul (-1)

theorem Shed.sum {ι : Type*} (lengths : sigma.LengthVec beta ell) (hb : 0 ≤ beta) {L : ℕ} {W : Tile n}
    (s : Finset ι) (f : ι → Fin n → Lau n) (h : ∀ i ∈ s, Shed sigma ell (f i) L W) :
    Shed sigma ell (∑ i ∈ s, f i) L W := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (shed_zero : Shed sigma ell 0 L W)
  | insert a s hs ih =>
    rw [Finset.sum_insert hs]
    exact (h a (Finset.mem_insert_self _ _)).add lengths hb (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- A persistent tile stays persistent after adding a chain with no persistent tile below it. -/
theorem Persistent.add_shed (lengths : sigma.LengthVec beta ell) (hb : 0 ≤ beta) {A E : Fin n → Lau n}
    {L : ℕ} {W : Tile n} (hA : Persistent sigma ell A L W) (hE : Shed sigma ell E L W) :
    Persistent sigma ell (A+E) L W := by
  intro j R r c
  obtain ⟨j₁, R₁, l₁, c₁⟩ := not_persistent.mp (hE j R r)
  obtain ⟨s₁, s₂⟩ := below_inside lengths l₁
  have e := (c.infl lengths hb j₁).mono s₁ s₂
  refine hA (j+j₁) R₁ (below_trans r l₁) ?_
  have d := e.sub c₁
  rw [infl_add, add_sub_cancel_right] at d
  rw [← add_assoc]; exact d

theorem Persistent.zsmul {A : Fin n → Lau n} {L : ℕ} {W : Tile n} {c : ℤ} (hc : c ≠ 0)
    (h : Persistent sigma ell A L W) : Persistent sigma ell (c • A) L W := by
  intro j R r cl
  refine h j R r fun T hT => cl T ?_
  rw [infl_zsmul, coef_zsmul]
  exact mul_ne_zero hc hT

theorem Persistent.of_zsmul {A : Fin n → Lau n} {L : ℕ} {W : Tile n} (c : ℤ)
    (h : Persistent sigma ell (c • A) L W) : Persistent sigma ell A L W := by
  intro j R r cl
  refine h j R r ?_
  rw [infl_zsmul]
  exact cl.zsmul c

/-- Shifting a chain by `w` shifts its persistent tiles at level `L` by `M^L w`. -/
theorem Persistent.mon_smul {Y : Fin n → Lau n} {L : ℕ} {Q : Tile n} (w : Fin n → ℤ)
    (h : Persistent sigma ell Y L Q) :
    Persistent sigma ell (mon w • Y) L (shift ((sigma.mat^L) *ᵥ w) Q) := by
  intro j R r cl
  have r' : Below sigma j Q (shift (-((sigma.mat^(L+j)) *ᵥ w)) R) := by
    have := below_shift (-((sigma.mat^L) *ᵥ w)) r
    rwa [shift_shift, add_neg_cancel, shift_zero', Matrix.mulVec_neg, Matrix.mulVec_mulVec, ← pow_add,
      add_comm j L] at this
  refine h j _ r' ?_
  rw [infl_mon_smul] at cl
  have c := cl.mon_smul (-((sigma.mat^(L+j)) *ᵥ w))
  rwa [smul_smul, mon_mul, neg_add_cancel, mon_zero, one_smul, ← lft_shift, ← rgt_shift] at c

theorem persistent_mon_smul_iff {Y : Fin n → Lau n} {L : ℕ} {Q : Tile n} (w : Fin n → ℤ) :
    Persistent sigma ell (mon w • Y) L Q ↔ Persistent sigma ell Y L (shift (-((sigma.mat^L) *ᵥ w)) Q) := by
  constructor
  · intro h
    have := h.mon_smul (-w)
    rwa [smul_smul, mon_mul, neg_add_cancel, mon_zero, one_smul, Matrix.mulVec_neg] at this
  · intro h
    have := h.mon_smul w
    rwa [shift_shift, neg_add_cancel, shift_zero'] at this

/-- A persistent tile is not itself cleared: some nonzero tile meets it. -/
theorem Persistent.meets {X : Fin n → Lau n} {k : ℕ} {Q : Tile n} (h : Persistent sigma ell X k Q) :
    ∃ T, coef (infl sigma k X) T ≠ 0 ∧ lft ell Q < rgt ell T ∧ lft ell T < rgt ell Q := by
  have c := h 0 Q (below_refl sigma Q)
  unfold Cleared at c
  push Not at c
  obtain ⟨T, hT, a, b⟩ := c
  exact ⟨T, hT, a, b⟩

theorem int_comb_ne {c d a b : ℤ} (hc : c ≠ 0) (hcd : |c| ≠ |d|) (ha : a ≠ 0) (ua : |a| ≤ 1) (ub : |b| ≤ 1) :
    c * a - d * b ≠ 0 := by
  intro e
  have a1 : |a| = 1 := le_antisymm ua (Int.one_le_abs ha)
  have e' : |c| * |a| = |d| * |b| := by rw [← abs_mul, ← abs_mul, sub_eq_zero.mp e]
  rw [a1, mul_one] at e'
  rcases (abs_nonneg b).lt_or_eq with p | z
  · have b1 : |b| = 1 := le_antisymm ub (by omega)
    rw [b1, mul_one] at e'
    exact hcd e'
  · rw [← z, mul_zero, abs_eq_zero] at e'
    exact hc e'

/-- Two top copies with distinct absolute coefficients cannot cancel a persistent tile. -/
theorem Persistent.comb {A B : Fin n → Lau n} {L : ℕ} {W : Tile n} {c d : ℤ} (hc : c ≠ 0) (hcd : |c| ≠ |d|)
    (unitA : ∀ m T, |coef (infl sigma m A) T| ≤ 1) (unitB : ∀ m T, |coef (infl sigma m B) T| ≤ 1)
    (h : Persistent sigma ell A L W) : Persistent sigma ell (c • A - d • B) L W := by
  intro j R r cl
  refine h j R r fun T hT => cl T ?_
  rw [infl_sub, infl_zsmul, infl_zsmul, sub_eq_add_neg, coef_add, coef_neg, coef_zsmul, coef_zsmul,
    ← sub_eq_add_neg]
  exact int_comb_ne hc hcd hT (unitA _ T) (unitB _ T)

theorem unit_mon_smul {X : Fin n → Lau n} (unit : ∀ m T, |coef (infl sigma m X) T| ≤ 1) (w : Fin n → ℤ) :
    ∀ m T, |coef (infl sigma m (mon w • X)) T| ≤ 1 := fun m T => by
  rw [infl_mon_smul, coef_mon_smul]; exact unit m _

theorem unit_infl {X : Fin n → Lau n} (unit : ∀ m T, |coef (infl sigma m X) T| ≤ 1) (i : ℕ) :
    ∀ m T, |coef (infl sigma m (infl sigma i X)) T| ≤ 1 := fun m T => by
  rw [infl_comp]; exact unit _ T

/-! ### The persistent top and bottom -/

/-- The top of the persistent tiles of `X`, in Perron-normalized position. -/
noncomputable def topP (sigma : Subst n) (beta : ℝ) (ell : Fin n → ℝ) (X : Fin n → Lau n) : ℝ :=
  sSup {x | ∃ k Q, Persistent sigma ell X k Q ∧ x = rgt ell Q / beta^k}

/-- The bottom of the persistent tiles of `X`, in Perron-normalized position. -/
noncomputable def botP (sigma : Subst n) (beta : ℝ) (ell : Fin n → ℝ) (X : Fin n → Lau n) : ℝ :=
  sInf {x | ∃ k Q, Persistent sigma ell X k Q ∧ x = lft ell Q / beta^k}

/-- The persistent tiles of `X` lie in the Perron-normalized window `[-(suppRad X + 3Λ), suppRad X + 3Λ]`,
`Λ = ∑ ℓ`, at every level. -/
theorem persistent_bounds (lengths : sigma.LengthVec beta ell) (hb : 0 < beta) (X : Fin n → Lau n) :
    ∀ k Q, Persistent sigma ell X k Q →
      rgt ell Q / beta^k ≤ suppRad ell X + 3 * ∑ c, ell c ∧
        -(suppRad ell X + 3 * ∑ c, ell c) ≤ lft ell Q / beta^k := by
  intro k Q p
  have hS := support_bound lengths hb X
  set Λ := ∑ c : Fin n, ell c with hΛ
  set S := suppRad ell X + Λ with hSd
  have cap (c : Fin n) : ell c ≤ Λ := Finset.single_le_sum (fun c _ => (lengths.1 c).le) (Finset.mem_univ c)
  have Λ0 : 0 ≤ Λ := Finset.sum_nonneg fun c _ => (lengths.1 c).le
  have e : suppRad ell X + 3 * Λ = S + 2 * Λ := by rw [hSd]; ring
  rw [e]
  obtain ⟨T, hT, a, b⟩ := p.meets
  have pk := pow_pos hb k
  have one : 1 ≤ beta^k := one_le_pow₀ (one_le_beta lengths hb Q.1)
  have sT := hS k T.1 T.2 (Finsupp.mem_support_iff.mpr hT)
  rw [abs_le] at sT
  have rT : rgt ell T = lft ell T + ell T.1 := rfl
  have rQ : rgt ell Q = lft ell Q + ell Q.1 := rfl
  have lT : lft ell T = observedLength ell T.2 := rfl
  constructor
  · rw [div_le_iff₀ pk]
    linear_combination rQ + a + rT + lT + sT.2 + cap T.1 + cap Q.1 + 2 * mul_le_mul_of_nonneg_left one Λ0
  · rw [le_div_iff₀ pk]
    linear_combination sT.1 - lT + b + rQ + cap Q.1 + 2 * mul_le_mul_of_nonneg_left one Λ0 + Λ0

theorem rgt_le_topP (lengths : sigma.LengthVec beta ell) (expands : 1 < beta) {X : Fin n → Lau n} {k : ℕ}
    {Q : Tile n} (p : Persistent sigma ell X k Q) : rgt ell Q ≤ beta^k * topP sigma beta ell X := by
  have hU := persistent_bounds lengths (zero_lt_one.trans expands) X
  set U := suppRad ell X + 3 * ∑ c : Fin n, ell c with hU_def
  have pk := pow_pos (zero_lt_one.trans expands) k
  have le : rgt ell Q / beta^k ≤ topP sigma beta ell X :=
    le_csSup ⟨U, fun x ⟨k', Q', p', e⟩ => e ▸ (hU k' Q' p').1⟩ ⟨k, Q, p, rfl⟩
  rwa [div_le_iff₀ pk, mul_comm] at le

theorem botP_le_lft (lengths : sigma.LengthVec beta ell) (expands : 1 < beta) {X : Fin n → Lau n} {k : ℕ}
    {Q : Tile n} (p : Persistent sigma ell X k Q) : beta^k * botP sigma beta ell X ≤ lft ell Q := by
  have hU := persistent_bounds lengths (zero_lt_one.trans expands) X
  set U := suppRad ell X + 3 * ∑ c : Fin n, ell c with hU_def
  have pk := pow_pos (zero_lt_one.trans expands) k
  have le : botP sigma beta ell X ≤ lft ell Q / beta^k :=
    csInf_le ⟨-U, fun x ⟨k', Q', p', e⟩ => e ▸ (hU k' Q' p').2⟩ ⟨k, Q, p, rfl⟩
  rwa [le_div_iff₀ pk, mul_comm] at le

/-- Near the top there are persistent tiles, at every depth from `L₀` on. -/
theorem near_topP (lengths : sigma.LengthVec beta ell) (expands : 1 < beta) {X : Fin n → Lau n}
    (notSlow : ¬ Slow sigma ell X) {η : ℝ} (η0 : 0 < η) (L₀ : ℕ) :
    ∃ L, L₀ ≤ L ∧ ∃ R, Persistent sigma ell X L R ∧ beta^L * (topP sigma beta ell X - η) < lft ell R := by
  have hb := zero_lt_one.trans expands
  have hU := persistent_bounds lengths (zero_lt_one.trans expands) X
  set U := suppRad ell X + 3 * ∑ c : Fin n, ell c with hU_def
  obtain ⟨k₀, Q₀, p₀⟩ := not_slow_iff.mp notSlow
  obtain ⟨x, ⟨k, Q, p, rfl⟩, lt⟩ := exists_lt_of_lt_csSup (s := {x | ∃ k Q, Persistent sigma ell X k Q ∧
    x = rgt ell Q / beta^k}) ⟨_, k₀, Q₀, p₀, rfl⟩ (show topP sigma beta ell X - η/2 < topP sigma beta ell X by
      linarith)
  let Λ := ∑ c : Fin n, ell c
  have cap (c : Fin n) : ell c ≤ Λ := Finset.single_le_sum (fun c _ => (lengths.1 c).le) (Finset.mem_univ c)
  have Λ0 : 0 < Λ := (lengths.1 Q.1).trans_le (cap _)
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (4*Λ/η) expands
  rw [div_lt_iff₀ η0] at hN
  let j := N + L₀
  have pk := pow_pos hb k
  have pj := pow_pos hb j
  have big : 4*Λ < beta^(k+j) * η := by
    have : beta^N ≤ beta^(k+j) := pow_le_pow_right₀ expands.le (by omega)
    exact hN.trans_le (mul_le_mul_of_nonneg_right this η0.le)
  obtain ⟨R, l, x₁, x₂⟩ := below_exists (m := j) (t := max (beta^j * lft ell Q) (beta^j * rgt ell Q - Λ))
    lengths (P := Q) (le_max_left _ _)
    (max_lt (mul_lt_mul_of_pos_left (lft_lt_rgt lengths Q) pj) (by linarith))
  refine ⟨k+j, by omega, R, p.below l, ?_⟩
  have rR : rgt ell R = lft ell R + ell R.1 := rfl
  have e : beta^(k+j) * (rgt ell Q / beta^k) = beta^j * rgt ell Q := by
    rw [pow_add]; field_simp
  have m := le_max_right (beta^j * lft ell Q) (beta^j * rgt ell Q - Λ)
  have : beta^(k+j) * (topP sigma beta ell X - η) < beta^(k+j) * (rgt ell Q / beta^k) - beta^(k+j) * η / 2 := by
    linear_combination mul_lt_mul_of_pos_left lt (pow_pos hb (k+j))
  linarith [cap R.1]

/-- Near the bottom there are persistent tiles, at every depth from `L₀` on. -/
theorem near_botP (lengths : sigma.LengthVec beta ell) (expands : 1 < beta) {X : Fin n → Lau n}
    (notSlow : ¬ Slow sigma ell X) {η : ℝ} (η0 : 0 < η) (L₀ : ℕ) :
    ∃ L, L₀ ≤ L ∧ ∃ R, Persistent sigma ell X L R ∧ rgt ell R < beta^L * (botP sigma beta ell X + η) := by
  have hb := zero_lt_one.trans expands
  have hU := persistent_bounds lengths (zero_lt_one.trans expands) X
  set U := suppRad ell X + 3 * ∑ c : Fin n, ell c with hU_def
  obtain ⟨k₀, Q₀, p₀⟩ := not_slow_iff.mp notSlow
  obtain ⟨x, ⟨k, Q, p, rfl⟩, lt⟩ := exists_lt_of_csInf_lt (s := {x | ∃ k Q, Persistent sigma ell X k Q ∧
    x = lft ell Q / beta^k}) ⟨_, k₀, Q₀, p₀, rfl⟩ (show botP sigma beta ell X < botP sigma beta ell X + η/2 by
      linarith)
  let Λ := ∑ c : Fin n, ell c
  have cap (c : Fin n) : ell c ≤ Λ := Finset.single_le_sum (fun c _ => (lengths.1 c).le) (Finset.mem_univ c)
  have Λ0 : 0 < Λ := (lengths.1 Q.1).trans_le (cap _)
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (4*Λ/η) expands
  rw [div_lt_iff₀ η0] at hN
  let j := N + L₀
  have pk := pow_pos hb k
  have big : 4*Λ < beta^(k+j) * η := by
    have : beta^N ≤ beta^(k+j) := pow_le_pow_right₀ expands.le (by omega)
    exact hN.trans_le (mul_le_mul_of_nonneg_right this η0.le)
  obtain ⟨R, l, e₁⟩ := below_first lengths hb j Q
  refine ⟨k+j, by omega, R, p.below l, ?_⟩
  have rR : rgt ell R = lft ell R + ell R.1 := rfl
  have e : beta^(k+j) * (lft ell Q / beta^k) = beta^j * lft ell Q := by
    rw [pow_add]; field_simp
  have : beta^(k+j) * (lft ell Q / beta^k) + beta^(k+j) * η / 2 < beta^(k+j) * (botP sigma beta ell X + η) := by
    linear_combination mul_lt_mul_of_pos_left lt (pow_pos hb (k+j))
  linarith [cap R.1]


theorem smul_expand (f : Lau n) (Y : Fin n → Lau n) :
    f • Y = ∑ v ∈ f.coeff.support, f.coeff v • (mon v • Y) := by
  conv_lhs => rw [expand f, Finset.sum_smul]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [single_eq_zsmul_mon, smul_assoc]

/-- Above a top bound for the persistent tiles of `Y`, a shifted copy `c • mon v • Y` has none. -/
theorem shed_above (lengths : sigma.LengthVec beta ell) (hb : 0 < beta) {Y : Fin n → Lau n} {t : ℝ}
    (hY : ∀ k Q, Persistent sigma ell Y k Q → rgt ell Q ≤ beta^k * t)
    (c : ℤ) (v : Fin n → ℤ) {L : ℕ} {W : Tile n} {x : ℝ}
    (top : t + observedLength ell v ≤ x) (hW : beta^L * x ≤ lft ell W) :
    Shed sigma ell (c • (mon v • Y)) L W := by
  intro j R r p
  have le := hY _ _ ((persistent_mon_smul_iff v).mp (p.of_zsmul c))
  rw [rgt_shift, length_neg, length_pow lengths] at le
  obtain ⟨i₁, -⟩ := below_inside lengths r
  have lr := lft_lt_rgt lengths R
  have pj := pow_pos hb j
  have pL := pow_pos hb (L+j)
  have h₁ : beta^(L+j) * x ≤ lft ell R := by
    calc beta^(L+j) * x = beta^j * (beta^L * x) := by ring
      _ ≤ beta^j * lft ell W := mul_le_mul_of_nonneg_left hW pj.le
      _ ≤ lft ell R := i₁
  have h₂ : beta^(L+j) * (t + observedLength ell v) ≤ beta^(L+j) * x :=
    mul_le_mul_of_nonneg_left top pL.le
  exact lr.not_ge (by linear_combination le + h₂ + h₁)

/-- Below a bottom bound for the persistent tiles of `Y`, a shifted copy `c • mon v • Y` has none. -/
theorem shed_below (lengths : sigma.LengthVec beta ell) (hb : 0 < beta) {Y : Fin n → Lau n} {t : ℝ}
    (hY : ∀ k Q, Persistent sigma ell Y k Q → beta^k * t ≤ lft ell Q)
    (c : ℤ) (v : Fin n → ℤ) {L : ℕ} {W : Tile n} {x : ℝ}
    (bot : x ≤ t + observedLength ell v) (hW : rgt ell W ≤ beta^L * x) :
    Shed sigma ell (c • (mon v • Y)) L W := by
  intro j R r p
  have le := hY _ _ ((persistent_mon_smul_iff v).mp (p.of_zsmul c))
  rw [lft_shift, length_neg, length_pow lengths] at le
  obtain ⟨-, i₂⟩ := below_inside lengths r
  have lr := lft_lt_rgt lengths R
  have pj := pow_pos hb j
  have pL := pow_pos hb (L+j)
  have h₁ : rgt ell R ≤ beta^(L+j) * x := by
    calc rgt ell R ≤ beta^j * rgt ell W := i₂
      _ ≤ beta^j * (beta^L * x) := mul_le_mul_of_nonneg_left hW pj.le
      _ = beta^(L+j) * x := by ring
  have h₂ : beta^(L+j) * x ≤ beta^(L+j) * (t + observedLength ell v) :=
    mul_le_mul_of_nonneg_left bot pL.le
  exact lr.not_ge (by linear_combination h₁ + h₂ + le)

theorem top_infl (lengths : sigma.LengthVec beta ell) (expands : 1 < beta) (X : Fin n → Lau n) (i : ℕ) :
    ∀ k Q, Persistent sigma ell (infl sigma i X) k Q → rgt ell Q ≤ beta^k * (beta^i * topP sigma beta ell X) :=
  fun k Q p => by
    have := rgt_le_topP lengths expands (persistent_infl_iff.mp p)
    rwa [pow_add, mul_comm (beta^i) (beta^k), mul_assoc] at this

theorem bot_infl (lengths : sigma.LengthVec beta ell) (expands : 1 < beta) (X : Fin n → Lau n) (i : ℕ) :
    ∀ k Q, Persistent sigma ell (infl sigma i X) k Q → beta^k * (beta^i * botP sigma beta ell X) ≤ lft ell Q :=
  fun k Q p => by
    have := botP_le_lft lengths expands (persistent_infl_iff.mp p)
    rwa [pow_add, mul_comm (beta^i) (beta^k), mul_assoc] at this

/-- The split of `g • Y₁ - h • Y₀` around one copy of each factor. -/
theorem relation_split (g h : Lau n) (Y₁ Y₀ : Fin n → Lau n) {vg vh : Fin n → ℤ}
    (hg : g.coeff vg ≠ 0) (hh : h.coeff vh ≠ 0) :
    g • Y₁ - h • Y₀ =
      (g.coeff vg • (mon vg • Y₁) - h.coeff vh • (mon vh • Y₀)) +
        ((∑ v ∈ g.coeff.support.erase vg, g.coeff v • (mon v • Y₁)) -
          ∑ v ∈ h.coeff.support.erase vh, h.coeff v • (mon v • Y₀)) := by
  rw [smul_expand g, smul_expand h,
    ← Finset.add_sum_erase _ _ (Finsupp.mem_support_iff.mpr hg),
    ← Finset.add_sum_erase _ _ (Finsupp.mem_support_iff.mpr hh)]
  abel


theorem shift_lft_pow (lengths : sigma.LengthVec beta ell) (L : ℕ) (v : Fin n → ℤ) (R : Tile n) :
    lft ell (shift ((sigma.mat^L) *ᵥ v) R) = lft ell R + beta^L * observedLength ell v := by
  rw [lft_shift, length_pow lengths]

theorem shift_rgt_pow (lengths : sigma.LengthVec beta ell) (L : ℕ) (v : Fin n → ℤ) (R : Tile n) :
    rgt ell (shift ((sigma.mat^L) *ᵥ v) R) = rgt ell R + beta^L * observedLength ell v := by
  rw [rgt_shift, length_pow lengths]

/-- **Exact top alignment.** In a slow relation `g • infl¹ X - h • X` whose factors have isolated top
exponents `vg`, `vh`, the top copies meet at the persistent top of `X`: `ℓ vh - ℓ vg = (β - 1) top`,
and they carry the same absolute coefficient. -/
theorem top_align (lengths : sigma.LengthVec beta ell) (expands : 1 < beta) {X : Fin n → Lau n}
    (notSlow : ¬ Slow sigma ell X) (unit : ∀ m T, |coef (infl sigma m X) T| ≤ 1)
    {g h : Lau n} {vg vh : Fin n → ℤ} {δg δh : ℝ}
    (hg : g.coeff vg ≠ 0) (δg0 : 0 < δg)
    (gg : ∀ u, g.coeff u ≠ 0 → u ≠ vg → observedLength ell u + δg ≤ observedLength ell vg)
    (hh : h.coeff vh ≠ 0) (δh0 : 0 < δh)
    (gh : ∀ u, h.coeff u ≠ 0 → u ≠ vh → observedLength ell u + δh ≤ observedLength ell vh)
    (slow : Slow sigma ell (g • infl sigma 1 X - h • X)) :
    observedLength ell vh - observedLength ell vg = (beta - 1) * topP sigma beta ell X ∧
      |h.coeff vh| = |g.coeff vg| := by
  have hb := zero_lt_one.trans expands
  set T := topP sigma beta ell X with hT
  set Y₁ := infl sigma 1 X with hY₁
  have t₁ : ∀ k Q, Persistent sigma ell Y₁ k Q → rgt ell Q ≤ beta^k * (beta * T) := by
    have := top_infl lengths expands X 1; simpa only [pow_one] using this
  have t₀ : ∀ k Q, Persistent sigma ell X k Q → rgt ell Q ≤ beta^k * T := fun k Q p => rgt_le_topP lengths expands p
  have split := relation_split g h Y₁ X hg hh
  have lvg (v : Fin n → ℤ) (hv : g.coeff v ≠ 0) : observedLength ell v ≤ observedLength ell vg := by
    by_cases e : v = vg
    · rw [e]
    · linarith [gg v hv e]
  have lvh (v : Fin n → ℤ) (hv : h.coeff v ≠ 0) : observedLength ell v ≤ observedLength ell vh := by
    by_cases e : v = vh
    · rw [e]
    · linarith [gh v hv e]
  have rest (L : ℕ) (W : Tile n) (x : ℝ) (hW : beta^L * x ≤ lft ell W)
      (xg : ∀ v, g.coeff v ≠ 0 → v ≠ vg → beta * T + observedLength ell v ≤ x)
      (xh : ∀ v, h.coeff v ≠ 0 → v ≠ vh → T + observedLength ell v ≤ x) :
      Shed sigma ell ((∑ v ∈ g.coeff.support.erase vg, g.coeff v • (mon v • Y₁)) -
          ∑ v ∈ h.coeff.support.erase vh, h.coeff v • (mon v • X)) L W := by
    rw [sub_eq_add_neg]
    refine Shed.add lengths hb.le (Shed.sum lengths hb.le _ _ fun v hv => ?_)
      (Shed.neg (Shed.sum lengths hb.le _ _ fun v hv => ?_))
    · obtain ⟨ne, mem⟩ := Finset.mem_erase.mp hv
      exact shed_above lengths hb t₁ _ v (xg v (Finsupp.mem_support_iff.mp mem) ne) hW
    · obtain ⟨ne, mem⟩ := Finset.mem_erase.mp hv
      exact shed_above lengths hb t₀ _ v (xh v (Finsupp.mem_support_iff.mp mem) ne) hW
  have close (L : ℕ) (W : Tile n) (x : ℝ)
      (pA : Persistent sigma ell (g.coeff vg • (mon vg • Y₁) - h.coeff vh • (mon vh • X)) L W)
      (hW : beta^L * x ≤ lft ell W)
      (xg : ∀ v, g.coeff v ≠ 0 → v ≠ vg → beta * T + observedLength ell v ≤ x)
      (xh : ∀ v, h.coeff v ≠ 0 → v ≠ vh → T + observedLength ell v ≤ x) : False := by
    have pZ := pA.add_shed lengths hb.le (rest L W x hW xg xh)
    rw [← split] at pZ
    exact pZ.not_slow slow
  have align : T + observedLength ell vh = beta * T + observedLength ell vg := by
    by_contra ne
    rcases lt_or_gt_of_ne ne with lt | gt
    · -- the top copy of `g` is higher
      set κ := beta * T + observedLength ell vg - (T + observedLength ell vh)
      have κ0 : 0 < κ := by simp only [κ]; linarith
      set η := min κ δg / beta
      have η0 : 0 < η := div_pos (lt_min κ0 δg0) hb
      have βη : beta * η = min κ δg := by simp only [η]; field_simp
      obtain ⟨L₁, L1, R, p, hR⟩ := near_topP lengths expands notSlow η0 1
      obtain ⟨L, rfl⟩ : ∃ L, L₁ = L + 1 := ⟨L₁ - 1, by omega⟩
      have pY : Persistent sigma ell Y₁ L R := persistent_infl_iff.mpr (by rwa [add_comm])
      have lW := shift_lft_pow lengths L vg R
      have pL := pow_pos hb L
      have hW : beta^L * (beta * T + observedLength ell vg - beta * η) ≤
          lft ell (shift ((sigma.mat^L) *ᵥ vg) R) := by
        rw [lW, pow_succ] at *
        linear_combination hR
      refine close L _ (beta * T + observedLength ell vg - beta * η) ?_ hW ?_ ?_
      · rw [sub_eq_add_neg]
        refine ((pY.mon_smul vg).zsmul hg).add_shed lengths hb.le
          (Shed.neg (shed_above lengths hb t₀ _ vh ?_ hW))
        linarith [min_le_left κ δg]
      · intro v hv e; linarith [gg v hv e, min_le_right κ δg]
      · intro v hv _; linarith [lvh v hv, min_le_left κ δg]
    · -- the top copy of `h` is higher
      set κ := T + observedLength ell vh - (beta * T + observedLength ell vg)
      have κ0 : 0 < κ := by simp only [κ]; linarith
      set η := min κ δh
      have η0 : 0 < η := lt_min κ0 δh0
      obtain ⟨L, -, R, p, hR⟩ := near_topP lengths expands notSlow η0 0
      have lW := shift_lft_pow lengths L vh R
      have pL := pow_pos hb L
      have hW : beta^L * (T + observedLength ell vh - η) ≤ lft ell (shift ((sigma.mat^L) *ᵥ vh) R) := by
        rw [lW]; linear_combination hR
      refine close L _ (T + observedLength ell vh - η) ?_ hW ?_ ?_
      · have e : g.coeff vg • (mon vg • Y₁) - h.coeff vh • (mon vh • X) =
            (-h.coeff vh) • (mon vh • X) + g.coeff vg • (mon vg • Y₁) := by rw [neg_zsmul]; abel
        rw [e]
        refine ((p.mon_smul vh).zsmul (neg_ne_zero.mpr hh)).add_shed lengths hb.le
          (shed_above lengths hb t₁ _ vg ?_ hW)
        linarith [min_le_left κ δh]
      · intro v hv _; linarith [lvg v hv, min_le_left κ δh]
      · intro v hv e; linarith [gh v hv e, min_le_right κ δh]
  refine ⟨by linarith, ?_⟩
  by_contra ne
  set η := min δg δh
  have η0 : 0 < η := lt_min δg0 δh0
  obtain ⟨L, -, R, p, hR⟩ := near_topP lengths expands notSlow η0 0
  have lW := shift_lft_pow lengths L vh R
  have pL := pow_pos hb L
  have hW : beta^L * (T + observedLength ell vh - η) ≤ lft ell (shift ((sigma.mat^L) *ᵥ vh) R) := by
    rw [lW]; linear_combination hR
  refine close L _ (T + observedLength ell vh - η) ?_ hW ?_ ?_
  · have pD := (Persistent.comb hh ne (unit_mon_smul unit vh) (unit_mon_smul (unit_infl unit 1) vg)
      (p.mon_smul vh)).zsmul (c := -1) (by norm_num)
    rwa [neg_one_zsmul, neg_sub] at pD
  · intro v hv e; linarith [gg v hv e, min_le_left δg δh]
  · intro v hv e; linarith [gh v hv e, min_le_right δg δh]

/-- **Exact bottom alignment**, the mirror of `top_align`: isolated bottom exponents `vg`, `vh` meet at
the persistent bottom of `X`, `ℓ vh - ℓ vg = (β - 1) bottom`, with the same absolute coefficient. -/
theorem bot_align (lengths : sigma.LengthVec beta ell) (expands : 1 < beta) {X : Fin n → Lau n}
    (notSlow : ¬ Slow sigma ell X) (unit : ∀ m T, |coef (infl sigma m X) T| ≤ 1)
    {g h : Lau n} {vg vh : Fin n → ℤ} {δg δh : ℝ}
    (hg : g.coeff vg ≠ 0) (δg0 : 0 < δg)
    (gg : ∀ u, g.coeff u ≠ 0 → u ≠ vg → observedLength ell vg + δg ≤ observedLength ell u)
    (hh : h.coeff vh ≠ 0) (δh0 : 0 < δh)
    (gh : ∀ u, h.coeff u ≠ 0 → u ≠ vh → observedLength ell vh + δh ≤ observedLength ell u)
    (slow : Slow sigma ell (g • infl sigma 1 X - h • X)) :
    observedLength ell vh - observedLength ell vg = (beta - 1) * botP sigma beta ell X ∧
      |h.coeff vh| = |g.coeff vg| := by
  have hb := zero_lt_one.trans expands
  set B := botP sigma beta ell X with hB
  set Y₁ := infl sigma 1 X with hY₁
  have b₁ : ∀ k Q, Persistent sigma ell Y₁ k Q → beta^k * (beta * B) ≤ lft ell Q := by
    have := bot_infl lengths expands X 1; simpa only [pow_one] using this
  have b₀ : ∀ k Q, Persistent sigma ell X k Q → beta^k * B ≤ lft ell Q := fun k Q p => botP_le_lft lengths expands p
  have split := relation_split g h Y₁ X hg hh
  have lvg (v : Fin n → ℤ) (hv : g.coeff v ≠ 0) : observedLength ell vg ≤ observedLength ell v := by
    by_cases e : v = vg
    · rw [e]
    · linarith [gg v hv e]
  have lvh (v : Fin n → ℤ) (hv : h.coeff v ≠ 0) : observedLength ell vh ≤ observedLength ell v := by
    by_cases e : v = vh
    · rw [e]
    · linarith [gh v hv e]
  have rest (L : ℕ) (W : Tile n) (x : ℝ) (hW : rgt ell W ≤ beta^L * x)
      (xg : ∀ v, g.coeff v ≠ 0 → v ≠ vg → x ≤ beta * B + observedLength ell v)
      (xh : ∀ v, h.coeff v ≠ 0 → v ≠ vh → x ≤ B + observedLength ell v) :
      Shed sigma ell ((∑ v ∈ g.coeff.support.erase vg, g.coeff v • (mon v • Y₁)) -
          ∑ v ∈ h.coeff.support.erase vh, h.coeff v • (mon v • X)) L W := by
    rw [sub_eq_add_neg]
    refine Shed.add lengths hb.le (Shed.sum lengths hb.le _ _ fun v hv => ?_)
      (Shed.neg (Shed.sum lengths hb.le _ _ fun v hv => ?_))
    · obtain ⟨ne, mem⟩ := Finset.mem_erase.mp hv
      exact shed_below lengths hb b₁ _ v (xg v (Finsupp.mem_support_iff.mp mem) ne) hW
    · obtain ⟨ne, mem⟩ := Finset.mem_erase.mp hv
      exact shed_below lengths hb b₀ _ v (xh v (Finsupp.mem_support_iff.mp mem) ne) hW
  have close (L : ℕ) (W : Tile n) (x : ℝ)
      (pA : Persistent sigma ell (g.coeff vg • (mon vg • Y₁) - h.coeff vh • (mon vh • X)) L W)
      (hW : rgt ell W ≤ beta^L * x)
      (xg : ∀ v, g.coeff v ≠ 0 → v ≠ vg → x ≤ beta * B + observedLength ell v)
      (xh : ∀ v, h.coeff v ≠ 0 → v ≠ vh → x ≤ B + observedLength ell v) : False := by
    have pZ := pA.add_shed lengths hb.le (rest L W x hW xg xh)
    rw [← split] at pZ
    exact pZ.not_slow slow
  have align : B + observedLength ell vh = beta * B + observedLength ell vg := by
    by_contra ne
    rcases lt_or_gt_of_ne ne with lt | gt
    · -- the bottom copy of `h` is lower
      set κ := beta * B + observedLength ell vg - (B + observedLength ell vh)
      have κ0 : 0 < κ := by simp only [κ]; linarith
      set η := min κ δh
      have η0 : 0 < η := lt_min κ0 δh0
      obtain ⟨L, -, R, p, hR⟩ := near_botP lengths expands notSlow η0 0
      have rW := shift_rgt_pow lengths L vh R
      have pL := pow_pos hb L
      have hW : rgt ell (shift ((sigma.mat^L) *ᵥ vh) R) ≤ beta^L * (B + observedLength ell vh + η) := by
        rw [rW]; linear_combination hR
      refine close L _ (B + observedLength ell vh + η) ?_ hW ?_ ?_
      · have e : g.coeff vg • (mon vg • Y₁) - h.coeff vh • (mon vh • X) =
            (-h.coeff vh) • (mon vh • X) + g.coeff vg • (mon vg • Y₁) := by rw [neg_zsmul]; abel
        rw [e]
        refine ((p.mon_smul vh).zsmul (neg_ne_zero.mpr hh)).add_shed lengths hb.le
          (shed_below lengths hb b₁ _ vg ?_ hW)
        linarith [min_le_left κ δh]
      · intro v hv _; linarith [lvg v hv, min_le_left κ δh]
      · intro v hv e; linarith [gh v hv e, min_le_right κ δh]
    · -- the bottom copy of `g` is lower
      set κ := B + observedLength ell vh - (beta * B + observedLength ell vg)
      have κ0 : 0 < κ := by simp only [κ]; linarith
      set η := min κ δg / beta
      have η0 : 0 < η := div_pos (lt_min κ0 δg0) hb
      have βη : beta * η = min κ δg := by simp only [η]; field_simp
      obtain ⟨L₁, L1, R, p, hR⟩ := near_botP lengths expands notSlow η0 1
      obtain ⟨L, rfl⟩ : ∃ L, L₁ = L + 1 := ⟨L₁ - 1, by omega⟩
      have pY : Persistent sigma ell Y₁ L R := persistent_infl_iff.mpr (by rwa [add_comm])
      have rW := shift_rgt_pow lengths L vg R
      have pL := pow_pos hb L
      have hW : rgt ell (shift ((sigma.mat^L) *ᵥ vg) R) ≤
          beta^L * (beta * B + observedLength ell vg + beta * η) := by
        rw [rW, pow_succ] at *
        linear_combination hR
      refine close L _ (beta * B + observedLength ell vg + beta * η) ?_ hW ?_ ?_
      · rw [sub_eq_add_neg]
        refine ((pY.mon_smul vg).zsmul hg).add_shed lengths hb.le
          (Shed.neg (shed_below lengths hb b₀ _ vh ?_ hW))
        linarith [min_le_left κ δg]
      · intro v hv e; linarith [gg v hv e, min_le_right κ δg]
      · intro v hv _; linarith [lvh v hv, min_le_left κ δg]
  refine ⟨by linarith, ?_⟩
  by_contra ne
  set η := min δg δh
  have η0 : 0 < η := lt_min δg0 δh0
  obtain ⟨L, -, R, p, hR⟩ := near_botP lengths expands notSlow η0 0
  have rW := shift_rgt_pow lengths L vh R
  have pL := pow_pos hb L
  have hW : rgt ell (shift ((sigma.mat^L) *ᵥ vh) R) ≤ beta^L * (B + observedLength ell vh + η) := by
    rw [rW]; linear_combination hR
  refine close L _ (B + observedLength ell vh + η) ?_ hW ?_ ?_
  · have pD := (Persistent.comb hh ne (unit_mon_smul unit vh) (unit_mon_smul (unit_infl unit 1) vg)
      (p.mon_smul vh)).zsmul (c := -1) (by norm_num)
    rwa [neg_one_zsmul, neg_sub] at pD
  · intro v hv e; linarith [gg v hv e, min_le_left δg δh]
  · intro v hv e; linarith [gh v hv e, min_le_right δg δh]


/-! ### Exact carrying capacity -/

theorem card_le_wt (f : Lau n) : (f.coeff.support.card : ℝ) ≤ wt (fun _ => 1) f := by
  unfold wt
  rw [Finset.card_eq_sum_ones, Nat.cast_sum]
  refine Finset.sum_le_sum fun v hv => ?_
  rw [mul_one, Nat.cast_one]
  exact_mod_cast Int.one_le_abs (Finsupp.mem_support_iff.mp hv)

/-- Below every descendant of a persistent tile of `B • C₀`, a slow `k`-step relation
`μₖ B • inflᵏ C₀ - H • C₀` puts a persistent tile of a shifted copy `mon v • C₀`, `v ∈ supp H`. -/
theorem capacity_hit {C₀ : Fin n → Lau n} {B H : Lau n} {k₀ k : ℕ} {W₀ D : Tile n}
    (lengths : sigma.LengthVec beta ell) (hb : 0 ≤ beta)
    (p₀ : Persistent sigma ell (B • C₀) k₀ W₀) (l : Below sigma k W₀ D)
    (slow : Slow sigma ell (mu sigma k B • infl sigma k C₀ - H • C₀)) :
    ∃ v ∈ H.coeff.support, ∃ i R, Below sigma i D R ∧
      Persistent sigma ell C₀ (k₀+i) (shift (-((sigma.mat^(k₀+i)) *ᵥ v)) R) := by
  classical
  by_contra no
  push Not at no
  have sh : Shed sigma ell (H • C₀) k₀ D := by
    rw [smul_expand]
    refine Shed.sum lengths hb _ _ fun v hv i R r p => ?_
    exact no v hv i R r ((persistent_mon_smul_iff v).mp (p.of_zsmul _))
  have pI : Persistent sigma ell (infl sigma k (B • C₀)) k₀ D :=
    persistent_infl_iff.mpr (by rw [add_comm]; exact p₀.below l)
  have pZ := pI.add_shed lengths hb sh.neg
  rw [infl_smul, ← sub_eq_add_neg] at pZ
  exact pZ.not_slow slow

/-- The carrying constant of a tile `W₀` at level `k₀` against the copies of `C₀`:
`ℓ(W₀) / (2 βᵏ⁰ (suppRad C₀ + 3Λ) + 2Λ + 1)`, `Λ = ∑ ℓ`. -/
noncomputable def capConst (beta : ℝ) (ell : Fin n → ℝ) (C₀ : Fin n → Lau n) (k₀ : ℕ)
    (W₀ : Tile n) : ℝ :=
  ell W₀.1 / (2 * beta^k₀ * (suppRad ell C₀ + 3 * ∑ c, ell c) + 2 * ∑ c, ell c + 1)

theorem capConst_pos (lengths : sigma.LengthVec beta ell) (hb : 0 < beta) (C₀ : Fin n → Lau n)
    (k₀ : ℕ) (W₀ : Tile n) : 0 < capConst beta ell C₀ k₀ W₀ := by
  have Λ0 : 0 ≤ ∑ c, ell c := Finset.sum_nonneg fun c _ => (lengths.1 c).le
  have R0 := suppRad_nonneg ell C₀
  have pk₀ := pow_pos hb k₀
  have U0 : 0 ≤ suppRad ell C₀ + 3 * ∑ c, ell c := by positivity
  unfold capConst
  exact div_pos (lengths.1 W₀.1) (by positivity)

/-- **Exact carrying capacity.** Let `W₀` be persistent for `B • C₀` at level `k₀`. At every level
`k`, every `H` with `μₖ B • inflᵏ C₀ - H • C₀` slow has at least `capConst C₀ k₀ W₀ · βᵏ` monomials:
the `k`-th inflation of `W₀` is covered by the persistent hulls of the copies `mon v • C₀`,
`v ∈ supp H`, each of bounded length. -/
theorem capacity (lengths : sigma.LengthVec beta ell) (hb : 0 < beta) {C₀ : Fin n → Lau n} {B : Lau n}
    {k₀ : ℕ} {W₀ : Tile n} (p₀ : Persistent sigma ell (B • C₀) k₀ W₀) (k : ℕ) (H : Lau n)
    (slow : Slow sigma ell (mu sigma k B • infl sigma k C₀ - H • C₀)) :
    capConst beta ell C₀ k₀ W₀ * beta^k ≤ (H.coeff.support.card : ℝ) := by
  classical
  have hU := persistent_bounds lengths hb C₀
  set Λ := ∑ c : Fin n, ell c with hΛ
  set U := suppRad ell C₀ + 3 * Λ with hU_def
  have cap (c : Fin n) : ell c ≤ Λ := Finset.single_le_sum (fun c _ => (lengths.1 c).le) (Finset.mem_univ c)
  have Λ0 : 0 ≤ Λ := Finset.sum_nonneg fun c _ => (lengths.1 c).le
  have U0 : 0 ≤ U := add_nonneg (suppRad_nonneg ell C₀) (mul_nonneg (by norm_num) Λ0)
  set s := 2 * beta^k₀ * |U| + 2 * Λ + 1 with hs
  have pk₀ := pow_pos hb k₀
  have s0 : 0 < s := by have := abs_nonneg U; positivity
  have w0 := lengths.1 W₀.1
  have hc : capConst beta ell C₀ k₀ W₀ = ell W₀.1 / s := by
    rw [hs, abs_of_nonneg U0]; rfl
  rw [hc]
  have pk := pow_pos hb k
  -- the sample points
  let t (i : ℕ) : ℝ := beta^k * lft ell W₀ + i * s
  set N := ⌈beta^k * ell W₀.1 / s⌉₊ with hN
  have hit (i : ℕ) (hi : i < N) : ∃ v ∈ H.coeff.support,
      beta^k₀ * (observedLength ell v - |U|) - Λ < t i ∧ t i < beta^k₀ * (observedLength ell v + |U|) + Λ := by
    have lt : (i : ℝ) * s < beta^k * ell W₀.1 := by
      have := (Nat.lt_ceil.mp hi)
      rwa [lt_div_iff₀ s0] at this
    have rW : rgt ell W₀ = lft ell W₀ + ell W₀.1 := rfl
    obtain ⟨D, l, x₁, x₂⟩ := below_exists (m := k) (t := t i) lengths (P := W₀)
      (by simp only [t]; exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg i) s0.le))
      (by simp only [t]; rw [rW]; linarith)
    obtain ⟨v, hv, j, R, r, p⟩ := capacity_hit lengths hb.le p₀ l slow
    refine ⟨v, hv, ?_⟩
    obtain ⟨b₁, b₂⟩ := hU _ _ p
    have pj := pow_pos hb (k₀ + j)
    rw [le_div_iff₀ pj, lft_shift, length_neg, length_pow lengths] at b₂
    rw [div_le_iff₀ pj, rgt_shift, length_neg, length_pow lengths] at b₁
    obtain ⟨i₁, i₂⟩ := below_inside lengths r
    have lR := lft_lt_rgt lengths R
    have rD : rgt ell D = lft ell D + ell D.1 := rfl
    have e : beta^(k₀+j) = beta^j * beta^k₀ := by rw [pow_add, mul_comm]
    rw [e] at b₁ b₂
    have pj' := pow_pos hb j
    have aU := neg_abs_le U
    have aU' := le_abs_self U
    have q₁ : beta^k₀ * (observedLength ell v - |U|) < rgt ell D := by
      by_contra q; push Not at q
      have : beta^j * (beta^k₀ * (observedLength ell v - |U|)) ≥ beta^j * rgt ell D :=
        mul_le_mul_of_nonneg_left q pj'.le
      linarith [mul_le_mul_of_nonneg_left (show -|U| ≤ -U by linarith) (mul_pos pj' pk₀).le]
    have q₂ : lft ell D < beta^k₀ * (observedLength ell v + |U|) := by
      by_contra q; push Not at q
      have : beta^j * lft ell D ≥ beta^j * (beta^k₀ * (observedLength ell v + |U|)) :=
        mul_le_mul_of_nonneg_left q pj'.le
      linarith [mul_le_mul_of_nonneg_left aU' (mul_pos pj' pk₀).le]
    constructor <;> linarith [cap D.1]
  -- each copy catches at most one sample point
  let S (v : Fin n → ℤ) : Finset ℕ := (Finset.range N).filter fun i =>
    beta^k₀ * (observedLength ell v - |U|) - Λ < t i ∧ t i < beta^k₀ * (observedLength ell v + |U|) + Λ
  have one (v : Fin n → ℤ) : (S v).card ≤ 1 := by
    refine Finset.card_le_one.mpr fun i hi j hj => ?_
    obtain ⟨-, a₁, a₂⟩ := Finset.mem_filter.mp hi
    obtain ⟨-, b₁, b₂⟩ := Finset.mem_filter.mp hj
    simp only [t] at a₁ a₂ b₁ b₂
    have d : |((i : ℝ) - j) * s| < s := by
      rw [abs_lt]; constructor <;> linarith [abs_nonneg U]
    rw [abs_mul, abs_of_pos s0] at d
    have : |((i : ℝ) - j)| < 1 := lt_of_mul_lt_mul_right (by rwa [one_mul]) s0.le
    rw [abs_lt] at this
    have h1 : (i : ℝ) < j + 1 := by linarith
    have h2 : (j : ℝ) < i + 1 := by linarith
    exact_mod_cast le_antisymm (Nat.lt_succ_iff.mp (by exact_mod_cast h1)) (Nat.lt_succ_iff.mp (by exact_mod_cast h2))
  have cover : Finset.range N ⊆ H.coeff.support.biUnion S := by
    intro i hi
    obtain ⟨v, hv, h₁, h₂⟩ := hit i (Finset.mem_range.mp hi)
    exact Finset.mem_biUnion.mpr ⟨v, hv, Finset.mem_filter.mpr ⟨hi, h₁, h₂⟩⟩
  have count : N ≤ H.coeff.support.card := by
    have := (Finset.card_le_card cover).trans Finset.card_biUnion_le
    rw [Finset.card_range] at this
    refine this.trans ?_
    simpa using Finset.sum_le_sum fun v (_ : v ∈ H.coeff.support) => one v
  have ceil := Nat.le_ceil (beta^k * ell W₀.1 / s)
  rw [← hN] at ceil
  have : ell W₀.1 / s * beta^k = beta^k * ell W₀.1 / s := by ring
  rw [this]
  exact ceil.trans (by exact_mod_cast count)

/-- **Carrying capacity in weight**: `capConst C₀ k₀ W₀ · βᵏ ≤ |H|₁` at every level `k`. -/
theorem capacity_wt (lengths : sigma.LengthVec beta ell) (hb : 0 < beta) {C₀ : Fin n → Lau n} {B : Lau n}
    {k₀ : ℕ} {W₀ : Tile n} (p₀ : Persistent sigma ell (B • C₀) k₀ W₀) (k : ℕ) (H : Lau n)
    (slow : Slow sigma ell (mu sigma k B • infl sigma k C₀ - H • C₀)) :
    capConst beta ell C₀ k₀ W₀ * beta^k ≤ wt (fun _ => 1) H :=
  (capacity lengths hb p₀ k H slow).trans (card_le_wt _)

/-- The support tiles of a chain number at most its weight. -/
theorem card_tiles_le_nrm (X : Fin n → Lau n) :
    ((Finset.univ.biUnion fun a => (X a).coeff.support.image fun v => ((a, v) : Tile n)).card : ℝ) ≤
      nrm X := by
  classical
  have count : (Finset.univ.biUnion fun a => (X a).coeff.support.image fun v => ((a, v) : Tile n)).card ≤
      ∑ a, (X a).coeff.support.card :=
    Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ => Finset.card_image_le)
  refine (Nat.cast_le.mpr count).trans ?_
  rw [Nat.cast_sum]
  exact Finset.sum_le_sum fun a _ => card_le_wt _

/-- **Closed-form growth of a persistent tile.** If `W₀` is persistent at level `k₀`, then
`βʲ ℓ(W₀) ≤ 3Λ · |infl^{k₀+j} X|`, `Λ = ∑ ℓ`: sample points `3Λ` apart in `βʲ W₀` each sit in a
descendant of `W₀`, each descendant meets a support tile with left end in `(t - 2Λ, t + Λ)`, and
these windows are disjoint. -/
theorem Persistent.nrm_lower (lengths : sigma.LengthVec beta ell) (hb : 0 < beta)
    {X : Fin n → Lau n} {k₀ : ℕ} {W₀ : Tile n} (p₀ : Persistent sigma ell X k₀ W₀) (j : ℕ) :
    beta^j * ell W₀.1 ≤ 3 * (∑ c, ell c) * nrm (infl sigma (k₀+j) X) := by
  classical
  set Λ := ∑ c, ell c with hΛ
  have cap (c : Fin n) : ell c ≤ Λ :=
    Finset.single_le_sum (fun c _ => (lengths.1 c).le) (Finset.mem_univ c)
  have Λ0 : 0 < Λ := (lengths.1 W₀.1).trans_le (cap W₀.1)
  set s := 3 * Λ with hs
  have s0 : 0 < s := by positivity
  have pj := pow_pos hb j
  have w0 := lengths.1 W₀.1
  let t (i : ℕ) : ℝ := beta^j * lft ell W₀ + i * s
  set N := ⌈beta^j * ell W₀.1 / s⌉₊ with hN
  have hit (i : ℕ) (hi : i < N) : ∃ T, coef (infl sigma (k₀+j) X) T ≠ 0 ∧
      t i - 2 * Λ < lft ell T ∧ lft ell T < t i + Λ := by
    have lt : (i : ℝ) * s < beta^j * ell W₀.1 := by
      have := Nat.lt_ceil.mp hi
      rwa [lt_div_iff₀ s0] at this
    have rW : rgt ell W₀ = lft ell W₀ + ell W₀.1 := rfl
    obtain ⟨D, l, x₁, x₂⟩ := below_exists (m := j) (t := t i) lengths (P := W₀)
      (by simp only [t]; exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) s0.le))
      (by simp only [t]; rw [rW]; linear_combination lt)
    obtain ⟨T, hT, a, b⟩ := (p₀.below l).meets
    have rD : rgt ell D = lft ell D + ell D.1 := rfl
    have rT : rgt ell T = lft ell T + ell T.1 := rfl
    refine ⟨T, hT, ?_, ?_⟩ <;> linarith [cap D.1, cap T.1]
  have : Nonempty (Tile n) := ⟨W₀⟩
  choose! T hT using hit
  let S := Finset.univ.biUnion fun a =>
    (infl sigma (k₀+j) X a).coeff.support.image fun v => ((a, v) : Tile n)
  have mem (i : ℕ) (hi : i ∈ Finset.range N) : T i ∈ S := by
    have h := (hT i (Finset.mem_range.mp hi)).1
    exact Finset.mem_biUnion.mpr ⟨(T i).1, Finset.mem_univ _,
      Finset.mem_image.mpr ⟨(T i).2, Finsupp.mem_support_iff.mpr h, rfl⟩⟩
  have inj : Set.InjOn T (Finset.range N : Set ℕ) := by
    intro i hi i' hi' e
    obtain ⟨-, a₁, a₂⟩ := hT i (Finset.mem_range.mp hi)
    obtain ⟨-, b₁, b₂⟩ := hT i' (Finset.mem_range.mp hi')
    rw [e] at a₁ a₂
    simp only [t] at a₁ a₂ b₁ b₂
    have d : |((i : ℝ) - i') * s| < s := by
      rw [abs_lt]; exact ⟨by linear_combination b₁ + a₂ - hs, by linear_combination a₁ + b₂ - hs⟩
    rw [abs_mul, abs_of_pos s0] at d
    have : |((i : ℝ) - i')| < 1 := (mul_lt_iff_lt_one_left s0).mp d
    rw [abs_lt] at this
    have h1 : (i : ℝ) < i' + 1 := by linarith
    have h2 : (i' : ℝ) < i + 1 := by linarith
    exact le_antisymm (Nat.lt_succ_iff.mp (by exact_mod_cast h1)) (Nat.lt_succ_iff.mp (by exact_mod_cast h2))
  have count : N ≤ S.card := by
    simpa using Finset.card_le_card_of_injOn T mem inj
  have ceil := Nat.le_ceil (beta^j * ell W₀.1 / s)
  rw [← hN] at ceil
  have hc : (N : ℝ) ≤ nrm (infl sigma (k₀+j) X) :=
    (Nat.cast_le.mpr count).trans (card_tiles_le_nrm _)
  have := ceil.trans hc
  rw [div_le_iff₀ s0] at this
  linarith

end PersistentTops

end PisotSpec.TileChains
