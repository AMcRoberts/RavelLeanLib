/- Ravel Project, various models
Full `p^k`-torsion direct-sum splitting and `p`-divisible group decomposition of the
tower `Y_n = A⁴ ⧸ K_n` beyond the stable depth `M`.

1. **Arbitrary-gap and `p^k`-kernel saturation (`kernel_saturated_any_gap`,
   `kernel_saturated_pow`):**
   For every `m ≥ M + 1` and all `k, c : ℕ`:
     `y ∈ K_{m + k + c} → p^k • y ∈ K_m → y ∈ K_{m + k}`.
2. **`k`-step point-level pullback (`back_square_pullback_pow`):**
   For every `m ≥ M + 1` and `k : ℕ`, `z ↦ (ptStepK (m+k) k z, ptBackK m k z)` is a
   bijection from `Y_{m+k}` onto the fiber product `Y_{m+2k} ×_{Y_{m+k}} Y_m`.
3. **Full `p^k`-torsion direct-sum splitting (`torsion_pow_direct_sum`):**
   For every `m ≥ M + 1` and `k : ℕ`, the `p^k`-torsion `Y_{m+k}[p^k]` splits as the
   internal direct sum `fwdStepKerK m k ⊕ backStepKerK m k` of exact orders
   `p^{(16 - r) k}` and `p^{r k}`, both stable under `quotientAction` (`Galois`-equivariant
   over `L`), with `ptStepK (m + k) k` restricting to a bijection
   `backStepKerK m k ≃ backStepKerK (m + k) k`. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.TowerPullbackSquare
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open AlgebraicGeometry CategoryTheory Betti
open scoped CategoryTheory.MonObj
noncomputable section
attribute [local instance] absoluteGalois

section PowSaturation
variable {p : ℕ} [Fact p.Prime] (A : Variety) [GrpObj A] [IsProper A.hom]
  [GeometricallyIntegral A.hom] (d : FirstLevel A p)
local notation "H" => principalFrame A d.basis
local notation "K" => orbitKernel A d.basis (H)
local notation "Y" => orbitQuotient A d.basis (H)
local notation "Q" => projectOrbit A d.basis (H)

/-- Multiplication by `p^k` maps `K_{m + k}` onto `K_m`. -/
theorem kernel_descends_pow (m k : ℕ) :
    ((K) (m + k)).map (mulNatHom (p ^ k)) = (K) m := by
  induction k generalizing m with
  | zero =>
    ext x
    simp [mulNatHom]
  | succ k ih =>
    have h1 : (mulNatHom (G := Quad A) (p ^ (k + 1))) =
        (mulNatHom (p ^ k)).comp (mulP (p := p) A) := by
      apply AddMonoidHom.ext; intro x
      change (p ^ (k + 1)) • x = (p ^ k) • (p ^ 1 • x)
      rw [pow_one, pow_succ, mul_smul]
    rw [h1, ← AddSubgroup.map_map, show m + (k + 1) = (m + k) + 1 by omega,
      kernel_descends, ih m]

/-- **Arbitrary-gap 1-step saturation.** Beyond `M + 1`, if `y ∈ K_{m + 1 + a}` and
`p • y ∈ K_m`, then `y ∈ K_{m + 1}`. -/
theorem kernel_saturated_any_gap :
    ∃ M r : ℕ, (r = 0 ↔ uniformFrames A d.basis) ∧ r ≤ 15 ∧
      ∀ m ≥ M + 1, ∀ a : ℕ, ∀ y ∈ (K) (m + 1 + a), p • y ∈ (K) m → y ∈ (K) (m + 1) := by
  obtain ⟨M, r, hiff, hle, hsat⟩ := kernel_saturated A d
  refine ⟨M, r, hiff, hle, fun m hm a => ?_⟩
  induction a generalizing m with
  | zero => intro y hy _; simpa using hy
  | succ a ih =>
    intro y hy hpy
    have hy' : y ∈ (K) ((m + 1) + 1 + a) := by
      simpa only [show (m + 1) + 1 + a = m + 1 + (a + 1) by omega] using hy
    have hpy' : p • y ∈ (K) (m + 1) := kernel_mono A d.basis (H) (Nat.le_succ m) hpy
    have hy2 : y ∈ (K) (m + 2) := ih (m + 1) (by omega) y hy' hpy'
    obtain ⟨m0, rfl⟩ : ∃ m0, m = m0 + 1 := ⟨m - 1, by omega⟩
    exact (hsat m0 (by omega)).2 y (by simpa only [show m0 + 3 = m0 + 1 + 2 by omega] using hy2) hpy

/-- **Full `p^k`-kernel saturation.** Beyond `M + 1`, for all `k, c : ℕ`:
`y ∈ K_{m + k + c} → p^k • y ∈ K_m → y ∈ K_{m + k}`. -/
theorem kernel_saturated_pow :
    ∃ M r : ℕ, (r = 0 ↔ uniformFrames A d.basis) ∧ r ≤ 15 ∧
      ∀ m ≥ M + 1, ∀ k c : ℕ, ∀ y ∈ (K) (m + k + c), (p ^ k) • y ∈ (K) m → y ∈ (K) (m + k) := by
  obtain ⟨M, r, hiff, hle, hgap⟩ := kernel_saturated_any_gap A d
  refine ⟨M, r, hiff, hle, fun m hm k => ?_⟩
  induction k with
  | zero => intro _ y _ hpy; simpa using hpy
  | succ k ih =>
    intro c y hy hpy
    have hdesc := kernel_descends A d.basis (H) (m + k + c)
    have hpy_mem : p • y ∈ (K) (m + k + c) := by
      have hy1 : y ∈ (K) (m + k + c + 1) := by
        simpa only [show m + k + c + 1 = m + (k + 1) + c by omega] using hy
      have h1 : mulP (p := p) A y ∈ ((K) (m + k + c + 1)).map (mulP (p := p) A) := ⟨y, hy1, rfl⟩
      rw [hdesc, mulP_apply, pow_one] at h1
      exact h1
    have hpk : (p ^ k) • (p • y) ∈ (K) m := by
      rw [← mul_smul, ← pow_succ]; exact hpy
    have hpy_mk : p • y ∈ (K) (m + k) := ih c (p • y) hpy_mem hpk
    have hy' : y ∈ (K) ((m + k) + 1 + c) := by
      simpa only [show (m + k) + 1 + c = m + (k + 1) + c by omega] using hy
    exact hgap (m + k) (by omega) c y hy' hpy_mk

/-- Forward `k`-step homomorphism `Y m →+ Y (m + k)` on points. -/
def ptStepK (m k : ℕ) : (Y) m →+ (Y) (m + k) :=
  QuotientAddGroup.lift ((K) m) ((Q) (m + k)) fun x hx =>
    AddMonoidHom.mem_ker.mpr ((project_zero A d.basis (H) (m + k) x).mpr
      (kernel_mono A d.basis (H) (Nat.le_add_right m k) hx))

theorem ptStepK_mk (m k : ℕ) (x : Quad A) :
    ptStepK A d m k ((Q) m x) = (Q) (m + k) x := rfl

/-- Backward `k`-step homomorphism `Y (m + k) →+ Y m` induced by multiplication by `p^k`. -/
def ptBackK (m k : ℕ) : (Y) (m + k) →+ (Y) m :=
  QuotientAddGroup.lift ((K) (m + k)) (((Q) m).comp (mulNatHom (p ^ k))) fun x hx => by
    change (Q) m ((p ^ k) • x) = 0
    rw [project_zero]
    have h := kernel_descends_pow A d m k
    have hm : mulNatHom (p ^ k) x ∈ ((K) (m + k)).map (mulNatHom (p ^ k)) := ⟨x, hx, rfl⟩
    rw [h] at hm
    exact hm

theorem ptBackK_mk (m k : ℕ) (x : Quad A) :
    ptBackK A d m k ((Q) (m + k) x) = (Q) m ((p ^ k) • x) := rfl

theorem ptK_square_comm (m k : ℕ) (z : (Y) (m + k)) :
    ptBackK A d (m + k) k (ptStepK A d (m + k) k z) = ptStepK A d m k (ptBackK A d m k z) := by
  obtain ⟨u, rfl⟩ := QuotientAddGroup.mk'_surjective ((K) (m + k)) z
  change ptBackK A d (m + k) k (ptStepK A d (m + k) k ((Q) (m + k) u)) =
    ptStepK A d m k (ptBackK A d m k ((Q) (m + k) u))
  rw [ptStepK_mk, ptBackK_mk, ptBackK_mk, ptStepK_mk]

theorem ptK_step_back (m k : ℕ) (z : (Y) (m + k)) :
    ptStepK A d m k (ptBackK A d m k z) = (p ^ k) • z := by
  obtain ⟨u, rfl⟩ := QuotientAddGroup.mk'_surjective ((K) (m + k)) z
  change ptStepK A d m k (ptBackK A d m k ((Q) (m + k) u)) = (p ^ k) • (Q) (m + k) u
  rw [ptBackK_mk, ptStepK_mk, map_nsmul]

theorem ptK_back_step (m k : ℕ) (z : (Y) (m + k)) :
    ptBackK A d (m + k) k (ptStepK A d (m + k) k z) = (p ^ k) • z := by
  rw [ptK_square_comm, ptK_step_back]

/-- **Full `k`-step point-level pullback beyond `M + 1`.** -/
theorem back_square_pullback_pow :
    ∃ M r : ℕ, (r = 0 ↔ uniformFrames A d.basis) ∧ r ≤ 15 ∧
      ∀ m ≥ M + 1, ∀ k : ℕ,
        (∀ z₁ z₂ : (Y) (m + k),
          ptStepK A d (m + k) k z₁ = ptStepK A d (m + k) k z₂ →
          ptBackK A d m k z₁ = ptBackK A d m k z₂ → z₁ = z₂) ∧
        (∀ (x : (Y) (m + k + k)) (y : (Y) m),
          ptBackK A d (m + k) k x = ptStepK A d m k y →
          ∃ z : (Y) (m + k), ptStepK A d (m + k) k z = x ∧ ptBackK A d m k z = y) := by
  obtain ⟨M, r, hiff, hle, hsat⟩ := kernel_saturated_pow A d
  refine ⟨M, r, hiff, hle, fun m hm k => ⟨?_, ?_⟩⟩
  · intro z₁ z₂ hst hbk
    have hd1 : ptStepK A d (m + k) k (z₁ - z₂) = 0 := by rw [map_sub, hst, sub_self]
    have hd2 : ptBackK A d m k (z₁ - z₂) = 0 := by rw [map_sub, hbk, sub_self]
    obtain ⟨u, hu⟩ := QuotientAddGroup.mk'_surjective ((K) (m + k)) (z₁ - z₂)
    change (Q) (m + k) u = z₁ - z₂ at hu
    rw [← hu, ptStepK_mk, project_zero] at hd1
    rw [← hu, ptBackK_mk, project_zero] at hd2
    have hu2 : u ∈ (K) (m + k) := hsat m hm k k u hd1 hd2
    have h0 : z₁ - z₂ = 0 := by rw [← hu, (project_zero A d.basis (H) (m + k) u).mpr hu2]
    exact sub_eq_zero.mp h0
  · intro x y hxy
    obtain ⟨u, rfl⟩ := QuotientAddGroup.mk'_surjective ((K) (m + k + k)) x
    obtain ⟨w, rfl⟩ := QuotientAddGroup.mk'_surjective ((K) m) y
    change ptBackK A d (m + k) k ((Q) (m + k + k) u) = ptStepK A d m k ((Q) m w) at hxy
    rw [ptBackK_mk, ptStepK_mk] at hxy
    have hdiff : (p ^ k) • u - w ∈ (K) (m + k) := by
      rw [← project_zero, map_sub, hxy, sub_self]
    have hdesc := kernel_descends_pow A d (m + k) k
    have hmem : (p ^ k) • u - w ∈ ((K) (m + k + k)).map (mulNatHom (p ^ k)) := by
      rw [hdesc]; exact hdiff
    rcases hmem with ⟨t, ht, hpt⟩
    change (p ^ k) • t = (p ^ k) • u - w at hpt
    refine ⟨(Q) (m + k) (u - t), ?_, ?_⟩
    · rw [ptStepK_mk, map_sub, (project_zero A d.basis (H) (m + k + k) t).mpr ht, sub_zero]
      rfl
    · rw [ptBackK_mk, smul_sub, hpt, sub_sub_cancel]
      rfl

/-- Forward `k`-step kernel `G_m^{(k)} := ker(Y (m + k) → Y (m + 2k))`. -/
def fwdStepKerK (m k : ℕ) : AddSubgroup ((Y) (m + k)) := (ptStepK A d (m + k) k).ker

/-- Backward `k`-step kernel `C_m^{(k)} := ker(Y (m + k) → Y m)`. -/
def backStepKerK (m k : ℕ) : AddSubgroup ((Y) (m + k)) := (ptBackK A d m k).ker

/-- The `p^k`-torsion subgroup of `Y (m + k)`. -/
def quotientPowTorsion (m k : ℕ) : AddSubgroup ((Y) (m + k)) :=
  (mulNatHom (G := (Y) (m + k)) (p ^ k)).ker

theorem backStepKerK_eq_lost (m k : ℕ) : backStepKerK A d m k = lost A d m k := by
  ext z
  constructor
  · intro hz
    obtain ⟨u, rfl⟩ := QuotientAddGroup.mk'_surjective ((K) (m + k)) z
    change ptBackK A d m k ((Q) (m + k) u) = 0 at hz
    rw [ptBackK_mk, project_zero] at hz
    have hdesc := kernel_descends_pow A d m k
    have hmem : (p ^ k) • u ∈ ((K) (m + k)).map (mulNatHom (p ^ k)) := by rw [hdesc]; exact hz
    rcases hmem with ⟨t, ht, hpt⟩
    change (p ^ k) • t = (p ^ k) • u at hpt
    refine ⟨u - t, ?_, ?_⟩
    · change (p ^ k) • (u - t) = 0
      rw [smul_sub, hpt, sub_self]
    · change (Q) (m + k) (u - t) = (Q) (m + k) u
      rw [map_sub, (project_zero A d.basis (H) (m + k) t).mpr ht, sub_zero]
  · rintro ⟨x, hx, rfl⟩
    change (p ^ k) • x = 0 at hx
    change ptBackK A d m k ((Q) (m + k) x) = 0
    rw [ptBackK_mk, hx, map_zero]

/-- `fwdStepKerK m k` is canonically isomorphic to `K (m + 2k) ⧸ K (m + k)`. -/
def fwdStepKerKEquiv (m k : ℕ) :
    ((K) (m + k + k) ⧸ ((K) (m + k)).addSubgroupOf ((K) (m + k + k))) ≃+ fwdStepKerK A d m k := by
  let ψ : (K) (m + k + k) →+ fwdStepKerK A d m k :=
    { toFun := fun x => ⟨(Q) (m + k) x.1, by
        change ptStepK A d (m + k) k ((Q) (m + k) x.1) = 0
        rw [ptStepK_mk, project_zero]
        exact x.2⟩
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun x y => Subtype.ext (map_add _ _ _) }
  have hker : ψ.ker = ((K) (m + k)).addSubgroupOf ((K) (m + k + k)) := by
    ext x
    rw [AddMonoidHom.mem_ker, Subtype.ext_iff]
    exact project_zero A d.basis (H) (m + k) x.1
  have hsurj : Function.Surjective ψ := by
    rintro ⟨z, hz⟩
    obtain ⟨u, rfl⟩ := QuotientAddGroup.mk'_surjective ((K) (m + k)) z
    change ptStepK A d (m + k) k ((Q) (m + k) u) = 0 at hz
    rw [ptStepK_mk, project_zero] at hz
    exact ⟨⟨u, hz⟩, rfl⟩
  exact (QuotientAddGroup.quotientAddEquivOfEq hker.symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective ψ hsurj)

/-- Both `fwdStepKerK m k` and `backStepKerK m k` are `H`-invariant (`Gal(Q̄/L)`-stable). -/
theorem fwdStepKerK_galois_stable (m k : ℕ) (g : H) {z : (Y) (m + k)}
    (hz : z ∈ fwdStepKerK A d m k) :
    quotientAction A d.basis (H) (m + k) g z ∈ fwdStepKerK A d m k := by
  obtain ⟨u, rfl⟩ := QuotientAddGroup.mk'_surjective ((K) (m + k)) z
  change ptStepK A d (m + k) k ((Q) (m + k) u) = 0 at hz
  rw [ptStepK_mk, project_zero] at hz
  change ptStepK A d (m + k) k ((Q) (m + k) (diagonalAction A g.val u)) = 0
  rw [ptStepK_mk, project_zero]
  exact orbit_stable A d.basis (H) (m + k + k) g u hz

theorem backStepKerK_galois_stable (m k : ℕ) (g : H) {z : (Y) (m + k)}
    (hz : z ∈ backStepKerK A d m k) :
    quotientAction A d.basis (H) (m + k) g z ∈ backStepKerK A d m k := by
  obtain ⟨u, rfl⟩ := QuotientAddGroup.mk'_surjective ((K) (m + k)) z
  change ptBackK A d m k ((Q) (m + k) u) = 0 at hz
  rw [ptBackK_mk, project_zero] at hz
  change ptBackK A d m k ((Q) (m + k) (diagonalAction A g.val u)) = 0
  rw [ptBackK_mk, project_zero]
  have hcomm : (p ^ k) • diagonalAction A g.val u = diagonalAction A g.val ((p ^ k) • u) := by
    funext i
    change (p ^ k) • action A g.val (u i) = action A g.val ((p ^ k) • u i)
    rw [map_nsmul]
  rw [hcomm]
  exact orbit_stable A d.basis (H) m g _ hz

/-- **Full `p^k`-torsion direct-sum splitting beyond stable depth.**
For every `m ≥ M + 1` and every `k : ℕ`:
1. `G_m^{(k)} ⊓ C_m^{(k)} = ⊥` (disjoint),
2. `G_m^{(k)} ⊔ C_m^{(k)} = Y_{m + k}[p^k]` (internal direct sum),
3. `#G_m^{(k)} = p^{(16 - r) k}` and `#C_m^{(k)} = p^{r k}`,
4. `ptStepK (m + k) k` restricts to a bijection `C_m^{(k)} → C_{m + k}^{(k)}`. -/
theorem torsion_pow_direct_sum :
    ∃ M r : ℕ, (r = 0 ↔ uniformFrames A d.basis) ∧ r ≤ 15 ∧
      ∀ m ≥ M + 1, ∀ k : ℕ,
        fwdStepKerK A d m k ⊓ backStepKerK A d m k = ⊥ ∧
        fwdStepKerK A d m k ⊔ backStepKerK A d m k = quotientPowTorsion A d m k ∧
        Nat.card (fwdStepKerK A d m k) = p ^ ((16 - r) * k) ∧
        Nat.card (backStepKerK A d m k) = p ^ (r * k) ∧
        Function.Bijective (fun z : backStepKerK A d m k =>
          (⟨ptStepK A d (m + k) k z.1, by
            change ptBackK A d (m + k) k (ptStepK A d (m + k) k z.1) = 0
            rw [ptK_square_comm, z.2, map_zero]⟩ : backStepKerK A d (m + k) k)) := by
  obtain ⟨M1, r1, hiff1, hle1, hpb⟩ := back_square_pullback_pow A d
  obtain ⟨M2, r2, hiff2, hle2, hvol⟩ := tower_volume A d
  obtain ⟨M3, r3, -, -, -, hgrowth, -⟩ := carrier_rank A d
  let M := max M1 (max M2 M3)
  have hr23 : r2 = r3 := by
    have hc : lossCount A d (M + 1) 1 *
        Nat.card ↥(torsionQuad (p := p) A 1 ⊓ (K) (M + 2)) = p ^ 16 :=
      loss_covolume A d (M + 1)
    have hstep := kernel_step A d.basis (H) (M + 1)
    have hv := hvol M (le_max_of_le_right (le_max_left _ _)) 1
    rw [mul_one, show M + 1 + 1 = M + 2 by omega] at hv
    have hfin : Finite ((K) (M + 1)) := (kernel_finite A d.basis (H) (M + 1)).to_subtype
    have htors : Nat.card ↥(torsionQuad (p := p) A 1 ⊓ (K) (M + 2)) = p ^ (16 - r2) :=
      Nat.eq_of_mul_eq_mul_left Nat.card_pos (hstep.symm.trans hv)
    rw [hgrowth (M + 1) (by omega) 1, mul_one, htors, ← pow_add] at hc
    have hsum := Nat.pow_right_injective (Fact.out : p.Prime).two_le hc
    omega
  refine ⟨M, r2, hiff2, hle2, fun m hm k => ?_⟩
  have hm1 : M1 + 1 ≤ m := by omega
  have hm2 : M2 ≤ m - 1 := by omega
  have hm3 : M3 ≤ m := by omega
  have hdisj : fwdStepKerK A d m k ⊓ backStepKerK A d m k = ⊥ := by
    rw [eq_bot_iff]
    intro z ⟨hzG, hzC⟩
    exact (hpb m hm1 k).1 z 0 (hzG.trans (map_zero _).symm) (hzC.trans (map_zero _).symm)
  have hsup : fwdStepKerK A d m k ⊔ backStepKerK A d m k = quotientPowTorsion A d m k := by
    apply le_antisymm
    · refine sup_le (fun z hz => ?_) (fun z hz => ?_)
      · change (p ^ k) • z = 0
        rw [← ptK_back_step A d m k z, hz, map_zero]
      · change (p ^ k) • z = 0
        rw [← ptK_step_back A d m k z, hz, map_zero]
    · intro z hz
      have hcomm : ptBackK A d (m + k) k (ptStepK A d (m + k) k z) = ptStepK A d m k 0 := by
        rw [ptK_back_step A d m k z, map_zero]
        exact hz
      obtain ⟨c, hcst, hcbk⟩ := (hpb m hm1 k).2 (ptStepK A d (m + k) k z) 0 hcomm
      have hg : z - c ∈ fwdStepKerK A d m k := by
        change ptStepK A d (m + k) k (z - c) = 0
        rw [map_sub, hcst, sub_self]
      have hc : c ∈ backStepKerK A d m k := hcbk
      rw [show z = (z - c) + c by abel]
      exact AddSubgroup.add_mem_sup hg hc
  have hGcard : Nat.card (fwdStepKerK A d m k) = p ^ ((16 - r2) * k) := by
    rw [← Nat.card_congr (fwdStepKerKEquiv A d m k).toEquiv]
    have hcard := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup
      (((K) (m + k)).addSubgroupOf ((K) (m + k + k)))
    have hsub : Nat.card ↥(((K) (m + k)).addSubgroupOf ((K) (m + k + k))) =
        Nat.card ((K) (m + k)) := by
      rw [card_inf_comm, inf_eq_left.mpr (kernel_mono A d.basis (H) (Nat.le_add_right (m + k) k))]
    have hv := hvol (m + k - 1) (by omega) k
    rw [show m + k - 1 + 1 = m + k by omega] at hv
    rw [hsub, hv, mul_comm] at hcard
    have hfin : Finite ((K) (m + k)) := (kernel_finite A d.basis (H) (m + k)).to_subtype
    exact (Nat.eq_of_mul_eq_mul_right Nat.card_pos hcard).symm
  have hCcard : Nat.card (backStepKerK A d m k) = p ^ (r2 * k) := by
    rw [backStepKerK_eq_lost, hr23]
    exact hgrowth m hm3 k
  refine ⟨hdisj, hsup, hGcard, hCcard, ?_, ?_⟩
  · intro z₁ z₂ h
    apply Subtype.ext
    have hst : ptStepK A d (m + k) k z₁.1 = ptStepK A d (m + k) k z₂.1 := congrArg Subtype.val h
    exact (hpb m hm1 k).1 z₁.1 z₂.1 hst (z₁.2.trans z₂.2.symm)
  · intro c'
    have hcomm : ptBackK A d (m + k) k c'.1 = ptStepK A d m k 0 := by
      rw [map_zero]; exact c'.2
    obtain ⟨c, hcst, hcbk⟩ := (hpb m hm1 k).2 c'.1 0 hcomm
    exact ⟨⟨c, hcbk⟩, Subtype.ext hcst⟩

end PowSaturation

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
