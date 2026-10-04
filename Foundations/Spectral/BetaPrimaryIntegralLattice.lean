import Foundations.Spectral.BetaPrimaryDenominators

/-! The integral lattice in the actual beta-primary quotient. Discarded unit
directions are allowed: the compact unit lattice is carried onto itself and
the action on its span preserves the ambient ultrametric norm. -/

namespace Foundations.Spectral.BetaPrimary
open Metric Filter Topology

theorem compact_ultra_surjective_isometry {X : Type*} [MetricSpace X]
    [IsUltrametricDist X] [CompactSpace X] (f : X → X)
    (hs : Function.Surjective f) (hl : ∀ x y, dist (f x) (f y) ≤ dist x y) : Isometry f := by
  classical
  apply Isometry.of_dist_eq
  intro x y
  apply le_antisymm (hl x y)
  by_contra hbad
  have hlt : dist (f x) (f y) < dist x y := lt_of_not_ge hbad
  let r := dist x y
  have hr : 0 < r := (dist_nonneg).trans_lt hlt
  let S : Setoid X :=
    { r := fun a b => dist a b < r
      iseqv := ⟨fun a => by simpa using hr,
        fun {a b} h => by simpa [dist_comm] using h,
        fun {a b c} hab hbc => (IsUltrametricDist.dist_triangle_max a b c).trans_lt
          (max_lt hab hbc)⟩ }
  let q : X → Quotient S := Quotient.mk S
  obtain ⟨T,hT,hcover⟩ := Metric.totallyBounded_iff.mp
    (show IsCompact (Set.univ : Set X) from isCompact_univ).totallyBounded r hr
  have hfin : (Set.univ : Set (Quotient S)).Finite := (hT.image q).subset (by
    intro z _
    obtain ⟨a,rfl⟩ := Quotient.mk_surjective z
    have ha := hcover (Set.mem_univ a)
    obtain ⟨b,hb,hab⟩ := Set.mem_iUnion₂.mp ha
    exact ⟨b,hb,(Quotient.sound hab).symm⟩)
  haveI : Finite (Quotient S) := Finite.of_finite_univ hfin
  let g : Quotient S → Quotient S := Quotient.map f (fun a b h => (hl a b).trans_lt h)
  have hg : Function.Surjective g := by
    intro z
    induction z using Quotient.inductionOn with
    | _ a =>
      obtain ⟨b,hb⟩ := hs a
      exact ⟨q b,congrArg q hb⟩
  have hgi := (Finite.injective_iff_surjective).mpr hg
  have he : g (q x) = g (q y) := Quotient.sound hlt
  have hxy : dist x y < r := Quotient.exact (hgi he)
  exact (lt_irrefl r) hxy

variable (p : ℕ) [Fact p.Prime] {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)

theorem unitLattice_action_isometry (hdet : A.det ≠ 0) :
    Isometry (fun x : unitLattice p A =>
      (⟨act p A x.val, by
        exact (act_image_unitLattice p A hdet).le ⟨x.val,x.property,rfl⟩⟩ : unitLattice p A)) := by
  haveI : CompactSpace (unitLattice p A) := isCompact_iff_compactSpace.mp (unitLattice_isCompact p A)
  apply compact_ultra_surjective_isometry
  · intro x
    obtain ⟨y,hy,he⟩ := (act_image_unitLattice p A hdet).symm.le x.property
    exact ⟨⟨y,hy⟩,Subtype.ext he⟩
  · intro x y
    change dist (act p A x.val) (act p A y.val) ≤ dist x.val y.val
    rw [dist_eq_norm,dist_eq_norm,← map_sub]
    exact norm_act_le_self p A _

theorem norm_act_unitPart_eq (hdet : A.det ≠ 0) (w : Fin n → ℚ_[p])
    (hw : w ∈ unitPart p A) : ‖act p A w‖ = ‖w‖ := by
  obtain ⟨r,hr,hball⟩ := exists_ball_subset_unitLattice p A
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt (‖w‖/r) hp
  let c : ℚ_[p] := (p : ℚ_[p])^j
  have hc0 : c ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  have hcn : ‖c‖ = ((p : ℝ)^j)⁻¹ := by simp [c,norm_pow,Padic.norm_p,inv_pow]
  have hz : c • w ∈ unitLattice p A := by
    apply hball
    · exact (unitPart p A).smul_mem _ hw
    · rw [norm_smul,hcn]
      have hwr : ‖w‖ ≤ (p : ℝ)^j*r := by
        rw [div_lt_iff₀ hr] at hj
        exact hj.le
      calc ((p : ℝ)^j)⁻¹*‖w‖ ≤ ((p : ℝ)^j)⁻¹*((p : ℝ)^j*r) :=
            mul_le_mul_of_nonneg_left hwr (by positivity)
        _ = r := by field_simp
  have he := (unitLattice_action_isometry p A hdet).dist_eq
    (⟨c • w,hz⟩ : unitLattice p A) ⟨0,zero_mem_unitLattice p A⟩
  change dist (act p A (c • w)) (act p A 0) = dist (c • w) 0 at he
  rw [map_zero,dist_zero_right,dist_zero_right,map_smul,norm_smul,norm_smul] at he
  exact (mul_left_cancel₀ (norm_ne_zero_iff.mpr hc0) he)

theorem norm_iterate_unitPart_eq (hdet : A.det ≠ 0) (k : ℕ)
    (w : Fin n → ℚ_[p]) (hw : w ∈ unitPart p A) :
    ‖(⇑(act p A))^[k] w‖ = ‖w‖ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply',norm_act_unitPart_eq p A hdet _
      (act_iterate_mem_unitPart p A hdet k hw),ih]

noncomputable def integralPrimary : Set (Prim p A) := mk p A '' lattice p

theorem integralPrimary_isCompact : IsCompact (integralPrimary p A) :=
  (lattice_isCompact p).image (LinearMap.continuous_of_finiteDimensional (mk p A))

theorem integralPrimary_sub_mem {x y : Prim p A}
    (hx : x ∈ integralPrimary p A) (hy : y ∈ integralPrimary p A) : x-y ∈ integralPrimary p A := by
  obtain ⟨a,ha,rfl⟩ := hx
  obtain ⟨b,hb,rfl⟩ := hy
  refine ⟨a-b,?_,map_sub _ _ _⟩
  rw [lattice,mem_closedBall_zero_iff] at ha hb ⊢
  have ht : ‖a-b‖ ≤ max ‖a‖ ‖b‖ := by
    simpa [sub_eq_add_neg] using IsUltrametricDist.norm_add_le_max a (-b)
  exact ht.trans (max_le ha hb)

/-- Integral membership in the quotient pulls back along any integral iterate.
No assumption that the discarded unit part vanishes is needed. -/
theorem mem_lattice_of_integralPrimary (hdet : A.det ≠ 0) (k : ℕ)
    (x : Fin n → ℚ_[p]) (hk : (⇑(act p A))^[k] x ∈ lattice p)
    (hx : mk p A x ∈ integralPrimary p A) : x ∈ lattice p := by
  obtain ⟨z,hz,he⟩ := hx
  have hw : x-z ∈ unitPart p A := by
    exact (Submodule.Quotient.eq (unitPart p A)).mp he.symm
  have hz1 : ‖z‖ ≤ 1 := by simpa [lattice] using hz
  have hk1 : ‖(⇑(act p A))^[k] x‖ ≤ 1 := by simpa [lattice] using hk
  have hw1 : ‖x-z‖ ≤ 1 := by
    rw [← norm_iterate_unitPart_eq p A hdet k (x-z) hw,act_iterate_sub]
    have ht : ‖(⇑(act p A))^[k] x - (⇑(act p A))^[k] z‖ ≤
        max ‖(⇑(act p A))^[k] x‖ ‖(⇑(act p A))^[k] z‖ := by
      simpa [sub_eq_add_neg] using IsUltrametricDist.norm_add_le_max
        ((⇑(act p A))^[k] x) (-((⇑(act p A))^[k] z))
    exact ht.trans (max_le hk1 ((norm_act_iterate_le p A k z).trans hz1))
  rw [lattice,mem_closedBall_zero_iff]
  have heq : x = (x-z)+z := by abel
  rw [heq]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hw1 hz1)

end Foundations.Spectral.BetaPrimary
