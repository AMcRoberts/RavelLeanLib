/- Ravel Project, various models
Exact pullback isomorphism and `p`-torsion direct-sum splitting of the tower
`D_n = A⁴/K_n` beyond the stable depth `M`.

For every `n ≥ M` (from `KernelSaturation.kernel_saturated`):
1. **Point-level pullback (`back_square_pullback_points`):**
   The canonical map from `Y_{n+2} = A⁴ ⧸ K_{n+2}` into the fiber product
   `Y_{n+3} ×_{Y_{n+2}} Y_{n+1}` (along `step_{n+2}` and `back_{n+1}`) is bijective.
2. **Exact `p`-torsion direct-sum splitting (`torsion_direct_sum`):**
   Inside the `p`-torsion `Y_{n+2}[p]`, the forward step kernel
   `G_n := ker(Y_{n+2} → Y_{n+3})` (order `p^{16-r}`) and the backward step kernel
   `C_n := ker(Y_{n+2} → Y_{n+1})` (order `p^r`, `backStepKer_card`) satisfy
   `G_n ⊓ C_n = ⊥` and `G_n ⊔ C_n = Y_{n+2}[p]`.
3. **Isomorphic transport (`torsion_direct_sum`):**
   The forward step `Y_{n+2} → Y_{n+3}` restricts to a bijection `C_n → C_{n+1}`
   for all `n ≥ M`.
4. **Uniform-branch characterization (`backStepKer_trivial_iff_uniform`):**
   `uniformFrames A d.basis` holds iff `C_n = ⊥` beyond `M`. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.KernelSaturation
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open AlgebraicGeometry CategoryTheory Betti
open scoped CategoryTheory.MonObj
noncomputable section
attribute [local instance] absoluteGalois

section PointTower
variable {p : ℕ} [Fact p.Prime] (A : Variety) [GrpObj A] [IsProper A.hom]
  [GeometricallyIntegral A.hom] (d : FirstLevel A p)
local notation "H" => principalFrame A d.basis
local notation "K" => orbitKernel A d.basis (H)
local notation "Y" => orbitQuotient A d.basis (H)
local notation "Q" => projectOrbit A d.basis (H)

/-- Forward step homomorphism `Y n →+ Y (n + 1)` on points. -/
def ptStep (n : ℕ) : (Y) n →+ (Y) (n + 1) :=
  QuotientAddGroup.lift ((K) n) ((Q) (n + 1)) fun x hx =>
    AddMonoidHom.mem_ker.mpr ((project_zero A d.basis (H) (n + 1) x).mpr
      (kernel_mono A d.basis (H) (Nat.le_succ n) hx))

theorem ptStep_mk (n : ℕ) (x : Quad A) : ptStep A d n ((Q) n x) = (Q) (n + 1) x := rfl

/-- Backward step homomorphism `Y (n + 1) →+ Y n` induced by multiplication by `p`. -/
def ptBack (n : ℕ) : (Y) (n + 1) →+ (Y) n :=
  QuotientAddGroup.lift ((K) (n + 1)) (((Q) n).comp (mulP (p := p) A)) fun x hx => by
    change (Q) n (p ^ 1 • x) = 0
    rw [project_zero]
    have h := kernel_descends A d.basis (H) n
    have hm : mulP (p := p) A x ∈ ((K) (n + 1)).map (mulP (p := p) A) := ⟨x, hx, rfl⟩
    rw [h] at hm
    exact hm

theorem ptBack_mk (n : ℕ) (x : Quad A) : ptBack A d n ((Q) (n + 1) x) = (Q) n (p • x) := by
  change (Q) n (p ^ 1 • x) = (Q) n (p • x)
  rw [pow_one]

/-- The point-level back square commutes: `ptBack (n + 1) ∘ ptStep (n + 1) = ptStep n ∘ ptBack n`. -/
theorem pt_square_comm (n : ℕ) (z : (Y) (n + 1)) :
    ptBack A d (n + 1) (ptStep A d (n + 1) z) = ptStep A d n (ptBack A d n z) := by
  obtain ⟨u, rfl⟩ := QuotientAddGroup.mk'_surjective ((K) (n + 1)) z
  change ptBack A d (n + 1) (ptStep A d (n + 1) ((Q) (n + 1) u)) =
    ptStep A d n (ptBack A d n ((Q) (n + 1) u))
  rw [ptStep_mk, ptBack_mk, ptBack_mk, ptStep_mk]

/-- Both diagonals of the point-level square equal multiplication by `p`. -/
theorem pt_step_back (n : ℕ) (z : (Y) (n + 1)) :
    ptStep A d n (ptBack A d n z) = p • z := by
  obtain ⟨u, rfl⟩ := QuotientAddGroup.mk'_surjective ((K) (n + 1)) z
  change ptStep A d n (ptBack A d n ((Q) (n + 1) u)) = p • (Q) (n + 1) u
  rw [ptBack_mk, ptStep_mk, map_nsmul]

theorem pt_back_step (n : ℕ) (z : (Y) (n + 1)) :
    ptBack A d (n + 1) (ptStep A d (n + 1) z) = p • z := by
  rw [pt_square_comm, pt_step_back]

/-- **Point-level pullback isomorphism beyond stable depth `M`.**
For `n ≥ M`, `z ↦ (ptStep (n + 2) z, ptBack (n + 1) z)` is a bijection from `Y (n + 2)`
onto the fiber product `{(x, y) ∈ Y (n + 3) × Y (n + 1) | ptBack (n + 2) x = ptStep (n + 1) y}`. -/
theorem back_square_pullback_points :
    ∃ M r : ℕ, (r = 0 ↔ uniformFrames A d.basis) ∧ r ≤ 15 ∧
      ∀ n ≥ M,
        (∀ z₁ z₂ : (Y) (n + 2),
          ptStep A d (n + 2) z₁ = ptStep A d (n + 2) z₂ →
          ptBack A d (n + 1) z₁ = ptBack A d (n + 1) z₂ → z₁ = z₂) ∧
        (∀ (x : (Y) (n + 3)) (y : (Y) (n + 1)),
          ptBack A d (n + 2) x = ptStep A d (n + 1) y →
          ∃ z : (Y) (n + 2), ptStep A d (n + 2) z = x ∧ ptBack A d (n + 1) z = y) := by
  obtain ⟨M, r, hiff, hle, hsat⟩ := kernel_saturated A d
  refine ⟨M, r, hiff, hle, fun n hn => ⟨?_, ?_⟩⟩
  · intro z₁ z₂ hst hbk
    have hd1 : ptStep A d (n + 2) (z₁ - z₂) = 0 := by rw [map_sub, hst, sub_self]
    have hd2 : ptBack A d (n + 1) (z₁ - z₂) = 0 := by rw [map_sub, hbk, sub_self]
    obtain ⟨u, hu⟩ := QuotientAddGroup.mk'_surjective ((K) (n + 2)) (z₁ - z₂)
    change (Q) (n + 2) u = z₁ - z₂ at hu
    rw [← hu, ptStep_mk, project_zero] at hd1
    rw [← hu, ptBack_mk, project_zero] at hd2
    have hu2 : u ∈ (K) (n + 2) := (hsat n hn).2 u hd1 hd2
    have h0 : z₁ - z₂ = 0 := by rw [← hu, (project_zero A d.basis (H) (n + 2) u).mpr hu2]
    exact sub_eq_zero.mp h0
  · intro x y hxy
    obtain ⟨u, rfl⟩ := QuotientAddGroup.mk'_surjective ((K) (n + 3)) x
    obtain ⟨w, rfl⟩ := QuotientAddGroup.mk'_surjective ((K) (n + 1)) y
    change ptBack A d (n + 2) ((Q) (n + 3) u) = ptStep A d (n + 1) ((Q) (n + 1) w) at hxy
    rw [ptBack_mk, ptStep_mk] at hxy
    have hdiff : p • u - w ∈ (K) (n + 2) := by
      rw [← project_zero, map_sub, hxy, sub_self]
    have hdesc := kernel_descends A d.basis (H) (n + 2)
    have hmem : p • u - w ∈ ((K) (n + 3)).map (mulP (p := p) A) := by rw [hdesc]; exact hdiff
    rcases hmem with ⟨k, hk, hpk⟩
    rw [mulP_apply, pow_one] at hpk
    refine ⟨(Q) (n + 2) (u - k), ?_, ?_⟩
    · rw [ptStep_mk, map_sub, (project_zero A d.basis (H) (n + 3) k).mpr hk, sub_zero]
      rfl
    · rw [ptBack_mk, smul_sub, hpk, sub_sub_cancel]
      rfl

/-- Forward step kernel `G_n := ker(Y (n + 2) → Y (n + 3))`. -/
def fwdStepKer (n : ℕ) : AddSubgroup ((Y) (n + 2)) := (ptStep A d (n + 2)).ker

/-- Backward step kernel `C_n := ker(Y (n + 2) → Y (n + 1))`. -/
def backStepKer (n : ℕ) : AddSubgroup ((Y) (n + 2)) := (ptBack A d (n + 1)).ker

/-- The `p`-torsion subgroup of `Y (n + 2)`. -/
def quotientPTorsion (n : ℕ) : AddSubgroup ((Y) (n + 2)) :=
  (mulNatHom (G := (Y) (n + 2)) p).ker

theorem fwdStepKer_le_pTorsion (n : ℕ) : fwdStepKer A d n ≤ quotientPTorsion A d n := by
  intro z hz
  change p • z = 0
  rw [← pt_back_step A d (n + 1) z, hz, map_zero]

theorem backStepKer_le_pTorsion (n : ℕ) : backStepKer A d n ≤ quotientPTorsion A d n := by
  intro z hz
  change p • z = 0
  rw [← pt_step_back A d (n + 1) z, hz, map_zero]

theorem backStepKer_eq_lost (n : ℕ) : backStepKer A d n = lost A d (n + 1) 1 := by
  ext z
  constructor
  · intro hz
    obtain ⟨u, rfl⟩ := QuotientAddGroup.mk'_surjective ((K) (n + 2)) z
    change ptBack A d (n + 1) ((Q) (n + 2) u) = 0 at hz
    rw [ptBack_mk, project_zero] at hz
    have hdesc := kernel_descends A d.basis (H) (n + 1)
    have hmem : p • u ∈ ((K) (n + 2)).map (mulP (p := p) A) := by rw [hdesc]; exact hz
    rcases hmem with ⟨k, hk, hpk⟩
    rw [mulP_apply, pow_one] at hpk
    refine ⟨u - k, ?_, ?_⟩
    · change p ^ 1 • (u - k) = 0
      rw [pow_one, smul_sub, hpk, sub_self]
    · change (Q) (n + 2) (u - k) = (Q) (n + 2) u
      rw [map_sub, (project_zero A d.basis (H) (n + 2) k).mpr hk, sub_zero]
  · rintro ⟨x, hx, rfl⟩
    change p ^ 1 • x = 0 at hx
    rw [pow_one] at hx
    change ptBack A d (n + 1) ((Q) (n + 2) x) = 0
    rw [ptBack_mk, hx, map_zero]

/-- `fwdStepKer n` is canonically isomorphic to `K (n + 3) ⧸ K (n + 2)`. -/
def fwdStepKerEquiv (n : ℕ) :
    ((K) (n + 3) ⧸ ((K) (n + 2)).addSubgroupOf ((K) (n + 3))) ≃+ fwdStepKer A d n := by
  let ψ : (K) (n + 3) →+ fwdStepKer A d n :=
    { toFun := fun x => ⟨(Q) (n + 2) x.1, by
        change ptStep A d (n + 2) ((Q) (n + 2) x.1) = 0
        rw [ptStep_mk, project_zero]
        exact x.2⟩
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun x y => Subtype.ext (map_add _ _ _) }
  have hker : ψ.ker = ((K) (n + 2)).addSubgroupOf ((K) (n + 3)) := by
    ext x
    rw [AddMonoidHom.mem_ker, Subtype.ext_iff]
    exact project_zero A d.basis (H) (n + 2) x.1
  have hsurj : Function.Surjective ψ := by
    rintro ⟨z, hz⟩
    obtain ⟨u, rfl⟩ := QuotientAddGroup.mk'_surjective ((K) (n + 2)) z
    change ptStep A d (n + 2) ((Q) (n + 2) u) = 0 at hz
    rw [ptStep_mk, project_zero] at hz
    exact ⟨⟨u, hz⟩, rfl⟩
  exact (QuotientAddGroup.quotientAddEquivOfEq hker.symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective ψ hsurj)

/-- **Exact `p`-torsion direct-sum splitting and isomorphic transport beyond `M`.**
For every `n ≥ M`:
1. `G_n ⊓ C_n = ⊥` (disjointness),
2. `G_n ⊔ C_n = Y_{n+2}[p]` (full internal direct sum),
3. `#G_n = p^{16 - r}` and `#C_n = p^r`,
4. `ptStep (n + 2)` restricts to a bijection `C_n → C_{n+1}`. -/
theorem torsion_direct_sum :
    ∃ M r : ℕ, (r = 0 ↔ uniformFrames A d.basis) ∧ r ≤ 15 ∧
      ∀ n ≥ M,
        fwdStepKer A d n ⊓ backStepKer A d n = ⊥ ∧
        fwdStepKer A d n ⊔ backStepKer A d n = quotientPTorsion A d n ∧
        Nat.card (fwdStepKer A d n) = p ^ (16 - r) ∧
        Nat.card (backStepKer A d n) = p ^ r ∧
        Function.Bijective (fun z : backStepKer A d n =>
          (⟨ptStep A d (n + 2) z.1, by
            change ptBack A d (n + 2) (ptStep A d (n + 2) z.1) = 0
            rw [pt_square_comm, z.2, map_zero]⟩ : backStepKer A d (n + 1))) := by
  obtain ⟨M1, r1, hiff1, hle1, hpb⟩ := back_square_pullback_points A d
  obtain ⟨M2, r2, hiff2, hle2, hcardG⟩ := stepKernel_card A d
  obtain ⟨M3, r3, -, -, -, hgrowth, -⟩ := carrier_rank A d
  let M := max M1 (max M2 M3)
  have hr23 : r2 = r3 := by
    have hc : lossCount A d (M + 1) 1 *
        Nat.card ↥(torsionQuad (p := p) A 1 ⊓ (K) (M + 2)) = p ^ 16 :=
      loss_covolume A d (M + 1)
    have hstep : Nat.card ((K) (M + 2)) =
        Nat.card ((K) (M + 1)) * Nat.card ↥(torsionQuad (p := p) A 1 ⊓ (K) (M + 2)) :=
      kernel_step A d.basis (H) (M + 1)
    have hq := hcardG M (le_max_of_le_right (le_max_left _ _))
    have hcard := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup
      (((K) (M + 1)).addSubgroupOf ((K) (M + 2)))
    have hsub : Nat.card ↥(((K) (M + 1)).addSubgroupOf ((K) (M + 2))) = Nat.card ((K) (M + 1)) := by
      rw [card_inf_comm, inf_eq_left.mpr (kernel_mono A d.basis (H) (Nat.le_succ (M + 1)))]
    rw [hq, hsub, mul_comm] at hcard
    have hfin : Finite ((K) (M + 1)) := (kernel_finite A d.basis (H) (M + 1)).to_subtype
    have htors : Nat.card ↥(torsionQuad (p := p) A 1 ⊓ (K) (M + 2)) = p ^ (16 - r2) :=
      Nat.eq_of_mul_eq_mul_left Nat.card_pos (hstep.symm.trans hcard)
    rw [hgrowth (M + 1) (by omega) 1, mul_one, htors, ← pow_add] at hc
    have hsum := Nat.pow_right_injective (Fact.out : p.Prime).two_le hc
    omega
  refine ⟨M, r2, hiff2, by omega, fun n hn => ?_⟩
  have hn1 : M1 ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : M2 ≤ n := le_trans (le_max_of_le_right (le_max_left _ _)) hn
  have hn3 : M3 ≤ n := le_trans (le_max_of_le_right (le_max_right _ _)) hn
  have hdisj : fwdStepKer A d n ⊓ backStepKer A d n = ⊥ := by
    rw [eq_bot_iff]
    intro z ⟨hzG, hzC⟩
    exact (hpb n hn1).1 z 0 (hzG.trans (map_zero _).symm) (hzC.trans (map_zero _).symm)
  have hsup : fwdStepKer A d n ⊔ backStepKer A d n = quotientPTorsion A d n := by
    apply le_antisymm
    · exact sup_le (fwdStepKer_le_pTorsion A d n) (backStepKer_le_pTorsion A d n)
    · intro z hz
      have hcomm : ptBack A d (n + 2) (ptStep A d (n + 2) z) = ptStep A d (n + 1) 0 := by
        rw [pt_back_step A d (n + 1) z, map_zero]
        exact hz
      obtain ⟨c, hcst, hcbk⟩ := (hpb n hn1).2 (ptStep A d (n + 2) z) 0 hcomm
      have hg : z - c ∈ fwdStepKer A d n := by
        change ptStep A d (n + 2) (z - c) = 0
        rw [map_sub, hcst, sub_self]
      have hc : c ∈ backStepKer A d n := hcbk
      rw [show z = (z - c) + c by abel]
      exact AddSubgroup.add_mem_sup hg hc
  have hGcard : Nat.card (fwdStepKer A d n) = p ^ (16 - r2) := by
    rw [← Nat.card_congr (fwdStepKerEquiv A d n).toEquiv]
    exact hcardG (n + 1) (by omega)
  have hCcard : Nat.card (backStepKer A d n) = p ^ r2 := by
    rw [backStepKer_eq_lost, hr23]
    exact (hgrowth (n + 1) (by omega) 1).trans (by rw [mul_one])
  refine ⟨hdisj, hsup, hGcard, hCcard, ?_, ?_⟩
  · intro z₁ z₂ h
    apply Subtype.ext
    have hst : ptStep A d (n + 2) z₁.1 = ptStep A d (n + 2) z₂.1 := congrArg Subtype.val h
    exact (hpb n hn1).1 z₁.1 z₂.1 hst (z₁.2.trans z₂.2.symm)
  · intro c'
    have hcomm : ptBack A d (n + 2) c'.1 = ptStep A d (n + 1) 0 := by
      rw [map_zero]; exact c'.2
    obtain ⟨c, hcst, hcbk⟩ := (hpb n hn1).2 c'.1 0 hcomm
    exact ⟨⟨c, hcbk⟩, Subtype.ext hcst⟩

/-- **Uniform branch characterization.** `uniformFrames A d.basis` holds if and only if
the backward step kernel `backStepKer A d n` is trivial beyond the stable depth. -/
theorem backStepKer_trivial_iff_uniform :
    uniformFrames A d.basis ↔ ∃ M : ℕ, ∀ n ≥ M, backStepKer A d n = ⊥ := by
  obtain ⟨M, r, hiff, -, hsplit⟩ := torsion_direct_sum A d
  constructor
  · intro hu
    have hr : r = 0 := hiff.mpr hu
    refine ⟨M, fun n hn => ?_⟩
    have hc := (hsplit n hn).2.2.2.1
    rw [hr, pow_zero] at hc
    rw [eq_bot_iff]
    intro z hz
    have hfin : Finite (backStepKer A d n) := Nat.finite_of_card_ne_zero (by rw [hc]; omega)
    have hsub : Subsingleton (backStepKer A d n) := Nat.card_eq_one_iff_unique.mp hc |>.1
    exact congrArg Subtype.val (Subsingleton.elim (⟨z, hz⟩ : backStepKer A d n) 0)
  · rintro ⟨M', htriv⟩
    apply hiff.mp
    have hc := (hsplit (max M M') (le_max_left _ _)).2.2.2.1
    have hbot := htriv (max M M') (le_max_right _ _)
    rw [hbot] at hc
    have h1 : Nat.card (⊥ : AddSubgroup ((Y) (max M M' + 2))) = 1 := Nat.card_unique
    rw [h1] at hc
    have hpow : p ^ r = p ^ 0 := hc.symm.trans (pow_zero p).symm
    exact Nat.pow_right_injective (Fact.out : p.Prime).two_le hpow

end PointTower

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
