import Foundations.Spectral.PrimLocalSum
import Foundations.Spectral.CompanionSolenoidHaar

/-! # The carry map from a solenoid

Let `A` be an integer matrix and `x = (x_k)` a point of its solenoid `lim← (ℝⁿ/ℤⁿ, A)`.  Real
lifts `y_k` of the coordinates have integer *carries* `c_k = A y_{k+1} - y_k`.  Given a target
group `G` with continuous homomorphisms `real : ℝⁿ → G` and `loc i : Prim (P i) A → G` (one per
prime of a finite family), and a subgroup `ret` containing the diagonal image of `ℤⁿ`, the class

  `ρ x = [real y₀ - ∑ᵢ loc i (∑ⱼ Aʲ cⱼ)]  ∈ G / ret`

does not depend on the lifts (telescoping), is additive, intertwines the solenoid translation
along an eigendirection with translation by `real (t • v)`, and is continuous (the local tails
are uniformly small).  No row, substitution, or tiling data enters. -/
namespace Foundations.Spectral.CompanionSolenoid

open Foundations BetaPrimary Filter Topology Metric

variable {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)

/-- `A` over the reals. -/
noncomputable abbrev Ar : Matrix (Fin n) (Fin n) ℝ := A.map (Int.castRingHom ℝ)

/-- Integer vectors in `ℝⁿ`. -/
def rv (m : Fin n → ℤ) : Fin n → ℝ := fun i => (m i : ℝ)

theorem rv_add (m m' : Fin n → ℤ) : rv (m + m') = rv m + rv m' := by funext i; simp [rv]
theorem rv_sub (m m' : Fin n → ℤ) : rv (m - m') = rv m - rv m' := by funext i; simp [rv]
theorem rv_zero : rv (0 : Fin n → ℤ) = 0 := by funext i; simp [rv]
theorem rv_injective : Function.Injective (rv (n := n)) := by
  intro m m' h; funext i; have := congrFun h i; simpa [rv] using this

theorem Ar_mulVec_rv (m : Fin n → ℤ) : (Ar A).mulVec (rv m) = rv (A.mulVec m) := by
  funext i
  simp [rv, Matrix.mulVec, dotProduct, Matrix.map_apply]

/-- Projection `ℝⁿ → 𝕋ⁿ`. -/
def proj (y : Fin n → ℝ) : Torus n := fun i => (y i : UnitAddCircle)

theorem proj_add (y y' : Fin n → ℝ) : proj (y + y') = proj y + proj y' := by
  funext i; simp [proj]
theorem proj_sub (y y' : Fin n → ℝ) : proj (y - y') = proj y - proj y' := by
  funext i; simp [proj]
theorem proj_zero : proj (0 : Fin n → ℝ) = 0 := by funext i; simp [proj]

theorem proj_eq_zero_iff (y : Fin n → ℝ) : proj y = 0 ↔ ∃ m : Fin n → ℤ, y = rv m := by
  constructor
  · intro h
    have hi : ∀ i, ∃ k : ℤ, k • (1 : ℝ) = y i := fun i =>
      (AddCircle.coe_eq_zero_iff (1 : ℝ)).1 (congrFun h i)
    choose m hm using hi
    exact ⟨m, funext fun i => by rw [← hm i]; simp [rv]⟩
  · rintro ⟨m, rfl⟩
    funext i
    exact (AddCircle.coe_eq_zero_iff (1 : ℝ)).2 ⟨m i, by simp [rv]⟩

theorem torusEnd_proj (y : Fin n → ℝ) : torusEnd A (proj y) = proj ((Ar A).mulVec y) :=
  torusEnd_real A y

theorem exists_proj_eq (t : Torus n) : ∃ y, proj y = t := by
  have h : ∀ i, ∃ r : ℝ, (r : UnitAddCircle) = t i := fun i => QuotientAddGroup.mk_surjective _
  choose y hy using h
  exact ⟨y, funext hy⟩

/-- A small lift of a torus point. -/
theorem exists_small_proj_eq (t : Torus n) {κ : ℝ} (hκ : ‖t‖ < κ) : ∃ y, proj y = t ∧ ‖y‖ < κ := by
  have hκ0 : 0 < κ := lt_of_le_of_lt (norm_nonneg _) hκ
  have h : ∀ i, ∃ r : ℝ, (r : UnitAddCircle) = t i ∧ |r| < κ := by
    intro i
    obtain ⟨r₀, hr₀⟩ := QuotientAddGroup.mk_surjective (t i)
    refine ⟨r₀ - round r₀, ?_, ?_⟩
    · have hz : ((round r₀ : ℝ) : UnitAddCircle) = 0 :=
        (AddCircle.coe_eq_zero_iff (1 : ℝ)).2 ⟨round r₀, by simp⟩
      change ((r₀ - round r₀ : ℝ) : UnitAddCircle) = t i
      rw [AddCircle.coe_sub, hz, sub_zero]; exact hr₀
    · have hn := AddCircle.norm_eq (1 : ℝ) (x := r₀)
      simp only [inv_one, one_mul, mul_one] at hn
      have hti : ‖t i‖ < κ := lt_of_le_of_lt (norm_le_pi_norm t i) hκ
      change ‖((r₀ : ℝ) : UnitAddCircle)‖ = _ at hn
      rw [← hn]
      change ‖((r₀ : ℝ) : UnitAddCircle)‖ < κ
      rw [show ((r₀ : ℝ) : UnitAddCircle) = t i from hr₀]; exact hti
  choose y hy using h
  refine ⟨y, funext fun i => (hy i).1, (pi_norm_lt_iff hκ0).2 fun i => ?_⟩
  rw [Real.norm_eq_abs]; exact (hy i).2

/-- A lift of a solenoid point: real lifts of the coordinates with their integer carries. -/
structure Lift (x : Solenoid A) where
  y : ℕ → Fin n → ℝ
  proj_y : ∀ k, proj (y k) = x.coord k
  c : ℕ → Fin n → ℤ
  carry : ∀ k, (Ar A).mulVec (y (k + 1)) - y k = rv (c k)

theorem carry_exists (x : Solenoid A) (y : ℕ → Fin n → ℝ) (hy : ∀ k, proj (y k) = x.coord k)
    (k : ℕ) : ∃ m : Fin n → ℤ, (Ar A).mulVec (y (k + 1)) - y k = rv m := by
  rw [← proj_eq_zero_iff, proj_sub, ← torusEnd_proj, hy, hy, x.bond, sub_self]

/-- Any choice of real lifts determines a lift. -/
noncomputable def Lift.ofReal (x : Solenoid A) (y : ℕ → Fin n → ℝ)
    (hy : ∀ k, proj (y k) = x.coord k) : Lift A x where
  y := y
  proj_y := hy
  c k := (carry_exists A x y hy k).choose
  carry k := (carry_exists A x y hy k).choose_spec

/-- Some lift. -/
noncomputable def Lift.some (x : Solenoid A) : Lift A x :=
  Lift.ofReal A x (fun k => (exists_proj_eq (x.coord k)).choose)
    (fun k => (exists_proj_eq (x.coord k)).choose_spec)

/-- Lifts add. -/
def Lift.add {x x' : Solenoid A} (L : Lift A x) (L' : Lift A x') : Lift A (x + x') where
  y := L.y + L'.y
  proj_y k := by
    change proj (L.y k + L'.y k) = x.coord k + x'.coord k
    rw [proj_add, L.proj_y, L'.proj_y]
  c := L.c + L'.c
  carry k := by
    change (Ar A).mulVec (L.y (k + 1) + L'.y (k + 1)) - (L.y k + L'.y k) = rv (L.c k + L'.c k)
    rw [Matrix.mulVec_add, rv_add, ← L.carry, ← L'.carry]; abel

/-- The zero lift of zero. -/
def Lift.zero : Lift A 0 where
  y := 0
  proj_y k := by change proj 0 = 0; exact proj_zero
  c := 0
  carry k := by simp [rv_zero]

section target

variable {m : ℕ} (P : Fin m → ℕ) [∀ i, Fact (P i).Prime]

/-- Target data for the carry map: a real and a local embedding into `G`, and a subgroup `ret`
containing the diagonal image of `ℤⁿ`. -/
structure CarryTarget (G : Type*) [AddCommGroup G] where
  real : (Fin n → ℝ) →+ G
  loc : (i : Fin m) → Prim (P i) A →+ G
  ret : AddSubgroup G
  integral : ∀ v : Fin n → ℤ, real (rv v) + ∑ i, loc i (BetaPrimary.mk (P i) A (intVec (P i) v)) ∈ ret

variable {A P} {G : Type*} [AddCommGroup G] (D : CarryTarget A P G)

/-- The value of a lift. -/
noncomputable def CarryTarget.value {x : Solenoid A} (L : Lift A x) : G :=
  D.real (L.y 0) - ∑ i, D.loc i (localSum (P i) A L.c)

theorem CarryTarget.value_add {x x' : Solenoid A} (L : Lift A x) (L' : Lift A x') :
    D.value (L.add A L') = D.value L + D.value L' := by
  simp only [CarryTarget.value, Lift.add, Pi.add_apply, map_add, localSum_add,
    Finset.sum_add_distrib]
  abel

theorem CarryTarget.value_zero : D.value (Lift.zero A) = 0 := by
  have h : ∀ i, localSum (P i) A (0 : ℕ → Fin n → ℤ) = 0 := fun i =>
    (localSumHom (P i) A).map_zero
  simp [CarryTarget.value, Lift.zero, h]

/-- **Independence of the lift.** -/
theorem CarryTarget.value_sub_mem {x : Solenoid A} (L L' : Lift A x) :
    D.value L' - D.value L ∈ D.ret := by
  have hm : ∀ k, ∃ v : Fin n → ℤ, L'.y k - L.y k = rv v := fun k => by
    rw [← proj_eq_zero_iff, proj_sub, L.proj_y, L'.proj_y, sub_self]
  choose v hv using hm
  have hc : L'.c = L.c + fun j => A.mulVec (v (j + 1)) - v j := by
    funext k
    apply rv_injective
    rw [Pi.add_apply, rv_add, rv_sub, ← Ar_mulVec_rv, ← hv, ← hv, ← L.carry, ← L'.carry,
      Matrix.mulVec_sub]
    abel
  have hy : L'.y 0 = L.y 0 + rv (v 0) := by rw [← hv]; abel
  have hval : D.value L' - D.value L =
      D.real (rv (v 0)) + ∑ i, D.loc i (BetaPrimary.mk (P i) A (intVec (P i) (v 0))) := by
    simp only [CarryTarget.value, hy, hc, localSum_add, localSum_telescope, map_add, map_neg,
      Finset.sum_add_distrib, Finset.sum_neg_distrib]
    abel
  rw [hval]; exact D.integral (v 0)

/-- The carry map, as a function. -/
noncomputable def CarryTarget.carry (x : Solenoid A) : G ⧸ D.ret :=
  QuotientAddGroup.mk (D.value (Lift.some A x))

theorem CarryTarget.carry_eq {x : Solenoid A} (L : Lift A x) :
    D.carry x = QuotientAddGroup.mk (D.value L) := by
  apply QuotientAddGroup.eq.2
  have := D.value_sub_mem (Lift.some A x) L
  rw [neg_add_eq_sub]; exact this

/-- The carry map, as an additive homomorphism. -/
noncomputable def CarryTarget.carryHom : Solenoid A →+ G ⧸ D.ret where
  toFun := D.carry
  map_zero' := by rw [D.carry_eq (Lift.zero A), D.value_zero]; rfl
  map_add' x x' := by
    rw [D.carry_eq ((Lift.some A x).add A (Lift.some A x')), D.value_add, QuotientAddGroup.mk_add,
      ← D.carry_eq, ← D.carry_eq]

theorem CarryTarget.carryHom_apply (x : Solenoid A) : D.carryHom x = D.carry x := rfl

/-- **Flow equivariance**: translation along an eigendirection becomes translation by
`real (t • v)`. -/
theorem CarryTarget.carry_shift (Dir : Direction A) (t : ℝ) (x : Solenoid A) :
    D.carry (shift A Dir t x) =
      D.carry x + QuotientAddGroup.mk (D.real (t • Dir.vector)) := by
  let L := Lift.some A x
  let w : ℕ → Fin n → ℝ := fun k => ((Dir.beta ^ k)⁻¹ * t) • Dir.vector
  have hw : ∀ k, (Ar A).mulVec (w (k + 1)) = w k := by
    intro k
    simp only [w, Matrix.mulVec_smul, Dir.eigen, smul_smul]
    congr 1
    rw [pow_succ]; field_simp [Dir.beta_ne_zero]
  let L' : Lift A (shift A Dir t x) :=
    { y := fun k => L.y k + w k
      proj_y := fun k => by
        rw [proj_add, L.proj_y]
        change x.coord k + proj (w k) = x.coord k + _
        congr 1
      c := L.c
      carry := fun k => by
        rw [Matrix.mulVec_add, hw, ← L.carry]; abel }
  rw [D.carry_eq L', D.carry_eq L, ← QuotientAddGroup.mk_add]
  congr 1
  simp only [CarryTarget.value, L', w, pow_zero, inv_one, one_mul, map_add]
  abel

end target

section continuity

variable {A} {m : ℕ} {P : Fin m → ℕ} [∀ i, Fact (P i).Prime]
  {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
  (D : CarryTarget A P G)

/-- **Continuity** of the carry map: lifts small at the first `K₀` levels have vanishing first
carries, and the remaining local tail is uniformly small. -/
theorem CarryTarget.carry_continuous (hreal : Continuous D.real)
    (hloc : ∀ i, Continuous (D.loc i)) : Continuous D.carryHom := by
  apply continuous_of_continuousAt_zero D.carryHom
  rw [ContinuousAt, map_zero]
  intro W hW
  have hV : (QuotientAddGroup.mk ⁻¹' W : Set G) ∈ 𝓝 (0 : G) :=
    (continuous_quotient_mk' : Continuous (QuotientAddGroup.mk : G → G ⧸ D.ret)).continuousAt
      |>.preimage_mem_nhds (by exact hW)
  let Φ : (Fin n → ℝ) × ((i : Fin m) → Prim (P i) A) → G :=
    fun q => D.real q.1 - ∑ i, D.loc i (q.2 i)
  have hΦ : Continuous Φ := (hreal.comp continuous_fst).sub
    (continuous_finsetSum _ fun i _ => (hloc i).comp ((continuous_apply i).comp continuous_snd))
  have hΦ0 : Φ 0 = 0 := by simp [Φ]
  have hpre : Φ ⁻¹' (QuotientAddGroup.mk ⁻¹' W) ∈ 𝓝 (0 : (Fin n → ℝ) × ((i : Fin m) → Prim (P i) A)) :=
    hΦ.continuousAt.preimage_mem_nhds (by rw [hΦ0]; exact hV)
  obtain ⟨η, hη, hball⟩ := Metric.mem_nhds_iff.1 hpre
  have hη2 : 0 < η / 2 := half_pos hη
  choose K hK using fun i => localSum_small (P i) A hη2
  set K₀ := Finset.univ.sup K
  have hKle : ∀ i, K i ≤ K₀ := fun i => Finset.le_sup (Finset.mem_univ i)
  obtain ⟨δ, hδ, hA⟩ : ∃ δ > 0, ∀ y : Fin n → ℝ, ‖y‖ < δ → ‖(Ar A).mulVec y‖ < 1 / 2 := by
    have hc : Continuous fun y : Fin n → ℝ => (Ar A).mulVec y :=
      (Matrix.mulVecLin (Ar A)).continuous_of_finiteDimensional
    obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.1 (hc.continuousAt (x := 0)) (1 / 2) (by norm_num)
    refine ⟨δ, hδ, fun y hy => ?_⟩
    have := h (x := y) (by rwa [dist_zero_right])
    rwa [Matrix.mulVec_zero, dist_zero_right] at this
  set κ := min (min δ (1 / 2)) (η / 2)
  have hκ : 0 < κ := lt_min (lt_min hδ (by norm_num)) hη2
  have hN : {x : Solenoid A | ∀ k ∈ Finset.range (K₀ + 1), x.coord k ∈ ball (0 : Torus n) κ} ∈
      𝓝 (0 : Solenoid A) := by
    have he : {x : Solenoid A | ∀ k ∈ Finset.range (K₀ + 1), x.coord k ∈ ball (0 : Torus n) κ} =
        ⋂ k ∈ Finset.range (K₀ + 1), (fun x : Solenoid A => x.coord k) ⁻¹' ball 0 κ := by
      ext x; simp
    rw [he, Filter.biInter_finset_mem]
    intro k _
    apply (coord_continuous A k).continuousAt.preimage_mem_nhds
    exact ball_mem_nhds _ hκ
  refine Filter.mem_map.2 (Filter.mem_of_superset hN fun x hx => ?_)
  have hsmall : ∀ k, ∃ y, proj y = x.coord k ∧ (k ≤ K₀ → ‖y‖ < κ) := by
    intro k
    by_cases hk : k ≤ K₀
    · have hxk := hx k (Finset.mem_range.2 (Nat.lt_succ_of_le hk))
      rw [mem_ball, dist_zero_right] at hxk
      obtain ⟨y, hy, hn⟩ := exists_small_proj_eq (x.coord k) hxk
      exact ⟨y, hy, fun _ => hn⟩
    · obtain ⟨y, hy⟩ := exists_proj_eq (x.coord k)
      exact ⟨y, hy, fun h => absurd h hk⟩
  choose y hy hyn using hsmall
  let L := Lift.ofReal A x y hy
  have hκδ : κ ≤ δ := (min_le_left _ _).trans (min_le_left _ _)
  have hκh : κ ≤ 1 / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hκη : κ ≤ η / 2 := min_le_right _ _
  have hc0 : ∀ j < K₀, L.c j = 0 := by
    intro j hj
    have h1 : ‖(Ar A).mulVec (y (j + 1))‖ < 1 / 2 := hA _ (lt_of_lt_of_le (hyn (j + 1) hj) hκδ)
    have h2 : ‖y j‖ < 1 / 2 := lt_of_lt_of_le (hyn j hj.le) hκh
    have h3 : ‖rv (L.c j)‖ < 1 := by
      rw [← L.carry]
      calc ‖(Ar A).mulVec (y (j + 1)) - y j‖ ≤ ‖(Ar A).mulVec (y (j + 1))‖ + ‖y j‖ :=
            norm_sub_le _ _
        _ < 1 := by linarith
    funext i
    have h4 : |(L.c j i : ℝ)| < 1 := by
      have := lt_of_le_of_lt (norm_le_pi_norm (rv (L.c j)) i) h3
      rwa [Real.norm_eq_abs] at this
    rw [abs_lt] at h4
    have a : -1 < L.c j i := by exact_mod_cast h4.1
    have b : L.c j i < 1 := by exact_mod_cast h4.2
    show L.c j i = 0
    omega
  have hls : ∀ i, ‖localSum (P i) A L.c‖ ≤ η / 2 := fun i =>
    hK i L.c (fun j hj => hc0 j (lt_of_lt_of_le hj (hKle i)))
  have hmem : ((y 0, fun i => localSum (P i) A L.c) :
      (Fin n → ℝ) × ((i : Fin m) → Prim (P i) A)) ∈ ball 0 η := by
    rw [mem_ball, dist_zero_right, Prod.norm_def]
    refine max_lt (lt_of_lt_of_le (hyn 0 (Nat.zero_le _)) (hκη.trans (half_le_self hη.le))) ?_
    exact lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg hη2.le).2 hls) (half_lt_self hη)
  have := hball hmem
  change D.carry x ∈ W
  rw [D.carry_eq L]
  exact this

end continuity

end Foundations.Spectral.CompanionSolenoid
