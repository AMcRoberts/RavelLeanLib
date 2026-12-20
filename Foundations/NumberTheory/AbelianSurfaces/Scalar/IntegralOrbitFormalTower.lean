/- Ravel Project, various models
**Wiring the actual `orbitKernel` tower of `D_0 = A⁴` into `global_formal_tower_height_stabilizes`.**

* `orbitKernel_le_succ`: `K n ≤ K (n + 1)` (directly from `kernel_descends`).
* `orbitKernel_card_pow`: `∃ e, Nat.card (K n) = p ^ e` for every `n` (from `kernel_step` and
  `quad_one_card`).
* `orbitKernel_step_p`: `∀ s ∈ K (n + 1), p • s ∈ K n` (from `kernel_descends`).
* `orbitKernel_eventually_saturated`: beyond the stable depth `M` of `tower_volume`,
  `K (n + 2) ⊓ A⁴[p] = K (n + 1) ⊓ A⁴[p]`, forcing `∀ s ∈ K (n + 2), p • s ∈ K n → s ∈ K (n + 1)`.
* `comap_p_subgroup_card_pow`: pulling back a finite `p`-subgroup along an injective
  `AddMonoidHom` yields a finite `p`-subgroup.
* `orbitKernel_formal_tower_height_stabilizes`: for any number field `F`, any family of
  8-dimensional integral formal group laws `G_v` over `𝒪_v = v.adicCompletionIntegers F` at primes
  `v`, and any injective group embeddings `ι_v : G_v(𝔪_v) ↪ Quad A`, the induced formal kernels
  `H_v n := (orbitKernel A d.basis (principalFrame A d.basis) n).comap (ι_v)` satisfy the full
  global Raynaud–Faltings stabilization and Arakelov height law tied directly to the carrier
  rank `r` (`r = 0 ↔ uniformFrames A d.basis`, `r ≤ 15`).
-/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.IntegralFormalGlobalHeight
import Foundations.NumberTheory.AbelianSurfaces.Scalar.TowerVolume
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
noncomputable section
open AlgebraicGeometry CategoryTheory Betti IsDedekindDomain HeightOneSpectrum NumberField
open scoped CategoryTheory.MonObj

section OrbitKernelProperties
variable {p : ℕ} [Fact p.Prime] (A : Variety) [GrpObj A] [IsProper A.hom]
  [GeometricallyIntegral A.hom] (d : FirstLevel A p)

local notation "H" => principalFrame A d.basis
local notation "K" => orbitKernel A d.basis (H)

/-- **Monotonicity of `orbitKernel`**: `K n ≤ K (n + 1)` via `K n = p • K (n + 1)`. -/
theorem orbitKernel_le_succ (n : ℕ) : (K) n ≤ (K) (n + 1) := by
  rw [← kernel_descends A d.basis (H) n]
  rintro _ ⟨x, hx, rfl⟩
  change p ^ 1 • x ∈ (K) (n + 1)
  exact ((K) (n + 1)).nsmul_mem hx (p ^ 1)

/-- **Step descent of `orbitKernel`**: `s ∈ K (n + 1) → p • s ∈ K n`. -/
theorem orbitKernel_step_p (n : ℕ) {s : Quad A} (hs : s ∈ (K) (n + 1)) : p • s ∈ (K) n := by
  rw [← kernel_descends A d.basis (H) n]
  exact ⟨s, hs, by change p ^ 1 • s = p • s; rw [pow_one]⟩

/-- **Finite `p`-power order of `orbitKernel n`** for every `n`. -/
theorem orbitKernel_card_pow (n : ℕ) : ∃ e : ℕ, Nat.card ((K) n) = p ^ e := by
  have hp : p.Prime := Fact.out
  induction n with
  | zero =>
    refine ⟨0, ?_⟩
    have hbot : (K) 0 = ⊥ := by
      rw [eq_bot_iff]
      intro x hx
      have h0 := orbit_killed A d.basis (H) 0 x hx
      simpa using h0
    rw [hbot, pow_zero]
    exact Nat.card_unique
  | succ n ih =>
    obtain ⟨e, he⟩ := ih
    have hstep := kernel_step A d.basis (H) n
    have hle : torsionQuad (p := p) A 1 ⊓ (K) (n + 1) ≤ torsionQuad (p := p) A 1 := inf_le_left
    have hdvd : Nat.card ↥(torsionQuad (p := p) A 1 ⊓ (K) (n + 1)) ∣ p ^ 16 := by
      have h1 := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup
        ((torsionQuad (p := p) A 1 ⊓ (K) (n + 1)).addSubgroupOf (torsionQuad (p := p) A 1))
      have h2 : Nat.card ((torsionQuad (p := p) A 1 ⊓ (K) (n + 1)).addSubgroupOf
          (torsionQuad (p := p) A 1)) = Nat.card ↥(torsionQuad (p := p) A 1 ⊓ (K) (n + 1)) :=
        Nat.card_congr (AddSubgroup.addSubgroupOfEquivOfLe hle).toEquiv
      rw [quad_one_card d, h2] at h1
      exact ⟨_, by rw [mul_comm]; exact h1⟩
    obtain ⟨m, _, hm⟩ := (Nat.dvd_prime_pow hp).mp hdvd
    refine ⟨e + m, ?_⟩
    rw [hstep, he, hm, pow_add]

/-- **Eventual saturation of `orbitKernel`**: beyond the stable depth `M` of `tower_volume`,
`s ∈ K (n + 2)` and `p • s ∈ K n` imply `s ∈ K (n + 1)`. -/
theorem orbitKernel_eventually_saturated :
    ∃ M r : ℕ, (r = 0 ↔ uniformFrames A d.basis) ∧ r ≤ 15 ∧
      ∀ n ≥ M, ∀ s ∈ (K) (n + 2), p • s ∈ (K) n → s ∈ (K) (n + 1) := by
  have hp : p.Prime := Fact.out
  obtain ⟨M, r, hiff, hr, hvol⟩ := tower_volume A d
  refine ⟨M + 1, r, hiff, hr, fun n hn s hs hps => ?_⟩
  -- For any `m ≥ M + 1`, `#(torsionQuad 1 ⊓ K (m + 1)) = p ^ (16 - r)`
  have htor_card : ∀ m ≥ M + 1,
      Nat.card ↥(torsionQuad (p := p) A 1 ⊓ (K) (m + 1)) = p ^ (16 - r) := by
    intro m hm
    have h1 := hvol (m - 1) (by omega) 1
    have h2 := kernel_step A d.basis (H) m
    have hm1 : m - 1 + 1 = m := by omega
    have hm2 : m - 1 + 1 + 1 = m + 1 := by omega
    rw [hm2, hm1, mul_one] at h1
    obtain ⟨e, he⟩ := orbitKernel_card_pow A d m
    have hpos : 0 < Nat.card ((K) m) := by rw [he]; exact pow_pos hp.pos e
    exact Nat.eq_of_mul_eq_mul_left hpos (h2.symm.trans h1)
  -- Hence `torsionQuad 1 ⊓ K (n + 1) = torsionQuad 1 ⊓ K (n + 2)`
  have hsub : torsionQuad (p := p) A 1 ⊓ (K) (n + 1) ≤
      torsionQuad (p := p) A 1 ⊓ (K) (n + 2) :=
    inf_le_inf_left _ (orbitKernel_le_succ A d (n + 1))
  have hcard1 : Nat.card ↥(torsionQuad (p := p) A 1 ⊓ (K) (n + 1)) = p ^ (16 - r) :=
    htor_card n hn
  have hcard2 : Nat.card ↥(torsionQuad (p := p) A 1 ⊓ (K) (n + 2)) = p ^ (16 - r) :=
    htor_card (n + 1) (by omega)
  have heq_tor : torsionQuad (p := p) A 1 ⊓ (K) (n + 1) =
      torsionQuad (p := p) A 1 ⊓ (K) (n + 2) := by
    have hfin2 : Finite ↥(torsionQuad (p := p) A 1 ⊓ (K) (n + 2)) :=
      Nat.finite_of_card_ne_zero (by rw [hcard2]; exact pow_ne_zero _ hp.ne_zero)
    have hcard_incl :
        Nat.card ((torsionQuad (p := p) A 1 ⊓ (K) (n + 1)).addSubgroupOf
          (torsionQuad (p := p) A 1 ⊓ (K) (n + 2))) =
        Nat.card ↥(torsionQuad (p := p) A 1 ⊓ (K) (n + 2)) := by
      rw [Nat.card_congr (AddSubgroup.addSubgroupOfEquivOfLe hsub).toEquiv, hcard1, hcard2]
    have hq := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup
      ((torsionQuad (p := p) A 1 ⊓ (K) (n + 1)).addSubgroupOf
        (torsionQuad (p := p) A 1 ⊓ (K) (n + 2)))
    rw [hcard_incl] at hq
    have hpos2 : 0 < Nat.card ↥(torsionQuad (p := p) A 1 ⊓ (K) (n + 2)) := by
      rw [hcard2]; exact pow_pos hp.pos _
    have hq1 : Nat.card (↥(torsionQuad (p := p) A 1 ⊓ (K) (n + 2)) ⧸
        (torsionQuad (p := p) A 1 ⊓ (K) (n + 1)).addSubgroupOf
          (torsionQuad (p := p) A 1 ⊓ (K) (n + 2))) = 1 :=
      Nat.eq_of_mul_eq_mul_right hpos2 (hq.symm.trans (one_mul _).symm)
    have : Finite (↥(torsionQuad (p := p) A 1 ⊓ (K) (n + 2)) ⧸
        (torsionQuad (p := p) A 1 ⊓ (K) (n + 1)).addSubgroupOf
          (torsionQuad (p := p) A 1 ⊓ (K) (n + 2))) :=
      Nat.finite_of_card_ne_zero (by rw [hq1]; exact one_ne_zero)
    have : Subsingleton (↥(torsionQuad (p := p) A 1 ⊓ (K) (n + 2)) ⧸
        (torsionQuad (p := p) A 1 ⊓ (K) (n + 1)).addSubgroupOf
          (torsionQuad (p := p) A 1 ⊓ (K) (n + 2))) :=
      Finite.card_le_one_iff_subsingleton.mp hq1.le
    apply le_antisymm hsub
    intro x hx
    have hx0 : (QuotientAddGroup.mk ⟨x, hx⟩ :
        ↥(torsionQuad (p := p) A 1 ⊓ (K) (n + 2)) ⧸
          (torsionQuad (p := p) A 1 ⊓ (K) (n + 1)).addSubgroupOf
            (torsionQuad (p := p) A 1 ⊓ (K) (n + 2))) = 0 :=
      Subsingleton.elim _ _
    exact (QuotientAddGroup.eq_zero_iff (⟨x, hx⟩ : ↥(torsionQuad (p := p) A 1 ⊓ (K) (n + 2)))).mp hx0
  -- Now write `p • s = p • t` with `t ∈ K (n + 1)`
  rw [← kernel_descends A d.basis (H) n] at hps
  obtain ⟨t, ht, hpt⟩ := hps
  have hst_tor : s - t ∈ torsionQuad (p := p) A 1 := by
    change p ^ 1 • (s - t) = 0
    change p ^ 1 • t = p • s at hpt
    rw [smul_sub, hpt, pow_one, sub_self]
  have hst_K2 : s - t ∈ (K) (n + 2) :=
    ((K) (n + 2)).sub_mem hs (orbitKernel_le_succ A d (n + 1) ht)
  have hst_K1 : s - t ∈ (K) (n + 1) := by
    have : s - t ∈ torsionQuad (p := p) A 1 ⊓ (K) (n + 1) := by
      rw [heq_tor]; exact ⟨hst_tor, hst_K2⟩
    exact this.2
  have hs_eq : s = (s - t) + t := by abel
  rw [hs_eq]
  exact ((K) (n + 1)).add_mem hst_K1 ht

/-- Pulling back a finite `p`-subgroup along an injective `AddMonoidHom` gives a finite
`p`-subgroup. -/
theorem comap_p_subgroup_card_pow {G₁ G₂ : Type*} [AddCommGroup G₁] [AddCommGroup G₂]
    {p : ℕ} (hp : p.Prime) {f : G₁ →+ G₂} (hf : Function.Injective f)
    {Q : AddSubgroup G₂} {e : ℕ} (hQ : Nat.card Q = p ^ e) :
    ∃ e' : ℕ, Nat.card (Q.comap f) = p ^ e' := by
  let g : Q.comap f →+ Q := (f.comp (Q.comap f).subtype).codRestrict Q fun x => x.2
  have hginj : Function.Injective g := fun x y hxy =>
    Subtype.ext (hf (congrArg Subtype.val hxy))
  have hcard_eq : Nat.card (Q.comap f) = Nat.card g.range :=
    Nat.card_congr (AddEquiv.ofBijective (g.rangeRestrict)
      ⟨fun x y h => hginj (congrArg Subtype.val h), g.rangeRestrict_surjective⟩).toEquiv
  have hlag := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup g.range
  rw [hQ, ← hcard_eq] at hlag
  have hdvd : Nat.card (Q.comap f) ∣ p ^ e := ⟨_, by rw [mul_comm]; exact hlag⟩
  obtain ⟨e', _, he'⟩ := (Nat.dvd_prime_pow hp).mp hdvd
  exact ⟨e', he'⟩

end OrbitKernelProperties

section OrbitFormalTower
variable {p : ℕ} [Fact p.Prime] (A : Variety) [GrpObj A] [IsProper A.hom]
  [GeometricallyIntegral A.hom] (d : FirstLevel A p)

/-- **Global Formal Tower Stabilization and Height Law on the actual `orbitKernel` tower of `D_0 = A⁴`.**
For any number field `F`, any family of 8-dimensional integral formal group laws `G_v` over
`𝒪_v = v.adicCompletionIntegers F` at finite places `v`, and any injective group embeddings
`ι_v : G_v(𝔪_v) ↪ Quad A`, pulling back `orbitKernel A d.basis (principalFrame A d.basis)` along
`ι_v` automatically satisfies saturation and gives the full stabilization, forward/backward defect
antisymmetry, eventual height linearity, and constancy/boundedness at the exact balance
`2 * d_∞ = (16 - r) * [F : ℚ]`, directly tied to the carrier rank `r` (`r = 0 ↔ uniformFrames`). -/
theorem orbitKernel_formal_tower_height_stabilizes (F : Type*) [Field F] [NumberField F]
    (G : ∀ v : HeightOneSpectrum (𝓞 F), IntFGL (v.adicCompletionIntegers F) (Fin 8))
    (emb : ∀ v : HeightOneSpectrum (𝓞 F),
      (G v).Pt (adicMaxTopNil (K := F) v) →+ Quad A)
    (hemb : ∀ v, Function.Injective (emb v)) :
    ∃ (S : Finset (HeightOneSpectrum (𝓞 F))) (e_step e_dual : ℕ → ℕ)
      (r n₀ d_inf dDual_inf : ℕ),
      (r = 0 ↔ uniformFrames A d.basis) ∧ r ≤ 15 ∧
      (∀ v, Ideal.span {(p : 𝓞 F)} ≤ v.asIdeal ↔ v ∈ S) ∧
      (∀ n, e_step n + e_dual n = 8 * Module.finrank ℚ F) ∧
      (∀ n ≥ n₀, e_step n = d_inf ∧ e_dual n = dDual_inf) ∧
      d_inf + dDual_inf = 8 * Module.finrank ℚ F ∧
      stepHeightDefect F p (16 - r) d_inf + stepHeightDefect F p r dDual_inf = 0 ∧
      (∀ j : ℕ,
        towerHeight F p (fun _ => 16 - r) e_step (n₀ + j) =
          towerHeight F p (fun _ => 16 - r) e_step n₀ +
            (j : ℝ) * stepHeightDefect F p (16 - r) d_inf) ∧
      (2 * d_inf = (16 - r) * Module.finrank ℚ F →
        (∀ n ≥ n₀,
          towerHeight F p (fun _ => 16 - r) e_step n =
            towerHeight F p (fun _ => 16 - r) e_step n₀) ∧
        ∃ B : ℝ, ∀ n : ℕ, |towerHeight F p (fun _ => 16 - r) e_step n| ≤ B) := by
  have hp : p.Prime := Fact.out
  obtain ⟨M, r, hiff, hr, hsatK⟩ := orbitKernel_eventually_saturated A d
  let H : ∀ v : HeightOneSpectrum (𝓞 F),
      ℕ → AddSubgroup ((G v).Pt (adicMaxTopNil (K := F) v)) :=
    fun v n => (orbitKernel A d.basis (principalFrame A d.basis) n).comap (emb v)
  have hle : ∀ v n, H v n ≤ H v (n + 1) := fun v n s hs =>
    orbitKernel_le_succ A d n hs
  have hcard : ∀ v n, ∃ e, Nat.card (H v n) = p ^ e := fun v n => by
    obtain ⟨e, he⟩ := orbitKernel_card_pow A d n
    exact comap_p_subgroup_card_pow hp (hemb v) he
  have hstep_p : ∀ v n, ∀ s ∈ H v (n + 1), p • s ∈ H v n := fun v n s hs => by
    change emb v (p • s) ∈ orbitKernel A d.basis (principalFrame A d.basis) n
    rw [map_nsmul]
    exact orbitKernel_step_p A d n hs
  have hsat : ∀ v, ∃ M', ∀ n ≥ M', ∀ s ∈ H v (n + 2), p • s ∈ H v n → s ∈ H v (n + 1) :=
    fun v => ⟨M, fun n hn s hs hps => by
      change emb v s ∈ orbitKernel A d.basis (principalFrame A d.basis) (n + 1)
      have hps' : p • emb v s ∈ orbitKernel A d.basis (principalFrame A d.basis) n := by
        rw [← map_nsmul]; exact hps
      exact hsatK n hn (emb v s) hs hps'⟩
  obtain ⟨S, e_step, e_dual, n₀, d_inf, dDual_inf, hS, hsum, hconst, hsum0, h8⟩ :=
    global_formal_tower_height_stabilizes (F := F) 8 G H hle hcard hstep_p hsat
  obtain ⟨hneg, hlin, hbal⟩ := h8 rfl r (by omega)
  exact ⟨S, e_step, e_dual, r, n₀, d_inf, dDual_inf, hiff, hr, hS, hsum, hconst, hsum0, hneg,
    hlin, hbal⟩

end OrbitFormalTower

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
