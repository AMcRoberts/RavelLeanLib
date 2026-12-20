/- Ravel Project, various models
Stabilization of the `p`-adic step exponent `d_n` and boundedness of the
cumulative adelic-volume height along the `L`-rational isogeny tower.

Given any increasing chain `M_0 ≤ M_1 ≤ …` inside a `p`-torsion-free abelian
group `G` (such as `T_0(D_0)` in characteristic `0`) satisfying `p • M_{n+1} ≤ M_n`:
1. The scaled lattices `N_n := p^n • M_n` form a decreasing chain inside `M_0`
   with `p • N_n ≤ N_{n+1} ≤ N_n` (`scaled_anti`, `scaled_p_le`), and multiplication
   by `p^{n+1}` identifies `M_{n+1} ⧸ M_n ≃+ N_{n+1} ⧸ (p • N_n)` (`step_quotient_equiv_scaled`).
2. Multiplication by `p` induces canonical maps `stepMulP : (M_{n+2} ⧸ M_{n+1}) →+ (M_{n+1} ⧸ M_n)`.
   Injectivity (saturation `M_{n+2} ∩ p⁻¹ M_n = M_{n+1}`) forces `d_{n+1} ≤ d_n`,
   while surjectivity forces `d_n ≤ d_{n+1}` (`step_exp_antitone_of_injective`,
   `step_exp_monotone_of_surjective`).
3. Either monotonicity forces `d_n` to be eventually constant (`nat_antitone_eventually_const`,
   `nat_monotone_bdd_eventually_const`).
4. Combined with `TowerVolume.tower_volume` (`#K_{n+1}/#K_n = p^{16-r}`), once `d_n`
   stabilizes at `d_∞`, the cumulative height `towerHeight` is linear with slope
   `stepHeightDefect L p (16 - r) d_∞`, and vanishes (so `towerHeight` is uniformly
   bounded on the entire tower) at the exact balance `2 * d_∞ = (16 - r) * [L:ℚ]`
   (`tower_height_bounded_of_balanced`). -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.InvariantIntegralModel
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open scoped BigOperators
noncomputable section

section ScaledChain
variable {G : Type*} [AddCommGroup G] (p : ℕ) (M : ℕ → AddSubgroup G)

/-- Multiplication by `m` as an `AddMonoidHom G →+ G`. -/
def mulNatHom (m : ℕ) : G →+ G where
  toFun x := m • x
  map_zero' := smul_zero m
  map_add' x y := smul_add m x y

/-- The scaled lattice `N_n := p^n • M_n ⊆ M_0`. -/
def scaledLattice (n : ℕ) : AddSubgroup G :=
  (M n).map (mulNatHom (p ^ n))

theorem mem_scaledLattice (n : ℕ) (y : G) :
    y ∈ scaledLattice p M n ↔ ∃ x ∈ M n, (p ^ n) • x = y := Iff.rfl

/-- `p • M_{n+1} ≤ M_n` implies the scaled lattices decrease: `N_{n+1} ≤ N_n`. -/
theorem scaled_anti (hp : ∀ n, ∀ x ∈ M (n + 1), p • x ∈ M n) (n : ℕ) :
    scaledLattice p M (n + 1) ≤ scaledLattice p M n := by
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨p • x, hp n x hx, ?_⟩
  change (p ^ n) • (p • x) = (p ^ (n + 1)) • x
  rw [pow_succ, mul_smul]

/-- `M_n ≤ M_{n+1}` implies `p • N_n ≤ N_{n+1}`. -/
theorem scaled_p_le (hmono : ∀ n, M n ≤ M (n + 1)) (n : ℕ) :
    (scaledLattice p M n).map (mulNatHom p) ≤ scaledLattice p M (n + 1) := by
  rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  refine ⟨x, hmono n hx, ?_⟩
  change (p ^ (n + 1)) • x = p • ((p ^ n) • x)
  rw [pow_succ', mul_smul]

/-- In a `p`-torsion-free abelian group, multiplication by `p^{n+1}` induces a group
isomorphism `M_{n+1} ⧸ M_n ≃+ N_{n+1} ⧸ (p • N_n)`. -/
def stepQuotientEquivScaled (hmono : ∀ n, M n ≤ M (n + 1))
    (htors : ∀ x : G, p • x = 0 → x = 0) (n : ℕ) :
    (M (n + 1) ⧸ (M n).addSubgroupOf (M (n + 1))) ≃+
      (scaledLattice p M (n + 1) ⧸
        ((scaledLattice p M n).map (mulNatHom p)).addSubgroupOf (scaledLattice p M (n + 1))) := by
  have hpow_inj : Function.Injective (mulNatHom (G := G) (p ^ (n + 1))) := by
    intro a b hab
    have hsub : (p ^ (n + 1)) • (a - b) = 0 := by
      rw [smul_sub, sub_eq_zero]; exact hab
    have hzero : ∀ k (z : G), (p ^ k) • z = 0 → z = 0 := by
      intro k
      induction k with
      | zero => intro z hz; simpa using hz
      | succ k ih =>
        intro z hz
        rw [pow_succ, mul_smul] at hz
        exact htors z (ih (p • z) hz)
    exact sub_eq_zero.mp (hzero (n + 1) (a - b) hsub)
  let φ : M (n + 1) →+ scaledLattice p M (n + 1) :=
    { toFun := fun x => ⟨(p ^ (n + 1)) • x.1, x.1, x.2, rfl⟩
      map_zero' := Subtype.ext (smul_zero _)
      map_add' := fun x y => Subtype.ext (smul_add _ _ _) }
  have hφ_bij : Function.Bijective φ := by
    refine ⟨fun x y h => Subtype.ext (hpow_inj (congrArg Subtype.val h)), ?_⟩
    rintro ⟨_, x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩
  let e : M (n + 1) ≃+ scaledLattice p M (n + 1) := AddEquiv.ofBijective φ hφ_bij
  have hmap : ((M n).addSubgroupOf (M (n + 1))).map e.toAddMonoidHom =
      ((scaledLattice p M n).map (mulNatHom p)).addSubgroupOf (scaledLattice p M (n + 1)) := by
    ext ⟨y, hy⟩
    constructor
    · rintro ⟨⟨x, hx1⟩, hxn, hxy⟩
      have hyx : (p ^ (n + 1)) • x = y := congrArg Subtype.val hxy
      change y ∈ (scaledLattice p M n).map (mulNatHom p)
      refine ⟨(p ^ n) • x, ⟨x, hxn, rfl⟩, ?_⟩
      change p • ((p ^ n) • x) = y
      rw [← mul_smul, ← pow_succ', hyx]
    · intro hyN
      rcases hyN with ⟨_, ⟨x, hxn, rfl⟩, hxy⟩
      refine ⟨⟨x, hmono n hxn⟩, hxn, Subtype.ext ?_⟩
      change (p ^ (n + 1)) • x = y
      rw [pow_succ', mul_smul]
      exact hxy
  exact (QuotientAddGroup.congr ((M n).addSubgroupOf (M (n + 1)))
    (((M n).addSubgroupOf (M (n + 1))).map e.toAddMonoidHom) e rfl).trans
    (QuotientAddGroup.quotientAddEquivOfEq hmap)

/-- Multiplication by `p` induces a canonical map `M_{n+2} ⧸ M_{n+1} →+ M_{n+1} ⧸ M_n`. -/
def stepMulP (hp : ∀ n, ∀ x ∈ M (n + 1), p • x ∈ M n) (n : ℕ) :
    (M (n + 2) ⧸ (M (n + 1)).addSubgroupOf (M (n + 2))) →+
      (M (n + 1) ⧸ (M n).addSubgroupOf (M (n + 1))) :=
  QuotientAddGroup.lift ((M (n + 1)).addSubgroupOf (M (n + 2)))
    ((QuotientAddGroup.mk' ((M n).addSubgroupOf (M (n + 1)))).comp
      { toFun := fun x => ⟨p • x.1, hp (n + 1) x.1 x.2⟩
        map_zero' := Subtype.ext (smul_zero p)
        map_add' := fun x y => Subtype.ext (smul_add p x.1 y.1) })
    (fun x hx => by
      change (QuotientAddGroup.mk' ((M n).addSubgroupOf (M (n + 1))))
        ⟨p • x.1, hp (n + 1) x.1 x.2⟩ = 0
      exact (QuotientAddGroup.eq_zero_iff _).mpr (hp n x.1 hx))

theorem stepMulP_injective_iff (hp : ∀ n, ∀ x ∈ M (n + 1), p • x ∈ M n) (n : ℕ) :
    Function.Injective (stepMulP p M hp n) ↔
      ∀ x ∈ M (n + 2), p • x ∈ M n → x ∈ M (n + 1) := by
  rw [injective_iff_map_eq_zero]
  constructor
  · intro hinj x hx hpx
    have h0 : stepMulP p M hp n
        (QuotientAddGroup.mk' ((M (n + 1)).addSubgroupOf (M (n + 2))) ⟨x, hx⟩) = 0 :=
      (QuotientAddGroup.eq_zero_iff _).mpr hpx
    have hq := hinj _ h0
    exact (QuotientAddGroup.eq_zero_iff (⟨x, hx⟩ : M (n + 2))).mp hq
  · intro hsat q hq
    obtain ⟨⟨x, hx⟩, rfl⟩ := QuotientAddGroup.mk'_surjective _ q
    have hpx : p • x ∈ M n :=
      (QuotientAddGroup.eq_zero_iff (⟨p • x, hp (n + 1) x hx⟩ : M (n + 1))).mp hq
    exact (QuotientAddGroup.eq_zero_iff (⟨x, hx⟩ : M (n + 2))).mpr (hsat x hx hpx)

theorem step_exp_le_of_injective [Fact p.Prime]
    (hp : ∀ n, ∀ x ∈ M (n + 1), p • x ∈ M n) (n d1 d2 : ℕ)
    (h1 : Nat.card (M (n + 1) ⧸ (M n).addSubgroupOf (M (n + 1))) = p ^ d1)
    (h2 : Nat.card (M (n + 2) ⧸ (M (n + 1)).addSubgroupOf (M (n + 2))) = p ^ d2)
    (hfin1 : Finite (M (n + 1) ⧸ (M n).addSubgroupOf (M (n + 1))))
    (hinj : Function.Injective (stepMulP p M hp n)) : d2 ≤ d1 := by
  have := hfin1
  have hle := Nat.card_le_card_of_injective (stepMulP p M hp n) hinj
  rw [h1, h2] at hle
  exact (Nat.pow_le_pow_iff_right (Fact.out : p.Prime).one_lt).mp hle

theorem step_exp_le_of_surjective [Fact p.Prime]
    (hp : ∀ n, ∀ x ∈ M (n + 1), p • x ∈ M n) (n d1 d2 : ℕ)
    (h1 : Nat.card (M (n + 1) ⧸ (M n).addSubgroupOf (M (n + 1))) = p ^ d1)
    (h2 : Nat.card (M (n + 2) ⧸ (M (n + 1)).addSubgroupOf (M (n + 2))) = p ^ d2)
    (hfin2 : Finite (M (n + 2) ⧸ (M (n + 1)).addSubgroupOf (M (n + 2))))
    (hsurj : Function.Surjective (stepMulP p M hp n)) : d1 ≤ d2 := by
  have := hfin2
  have hle := Nat.card_le_card_of_surjective (stepMulP p M hp n) hsurj
  rw [h1, h2] at hle
  exact (Nat.pow_le_pow_iff_right (Fact.out : p.Prime).one_lt).mp hle

end ScaledChain

section EventualConstancy

/-- Every antitone sequence of natural numbers is eventually constant. -/
theorem nat_antitone_eventually_const (d : ℕ → ℕ) (hanti : Antitone d) :
    ∃ N0 d_inf : ℕ, ∀ n ≥ N0, d n = d_inf := by
  classical
  have hne : (Set.range d).Nonempty := ⟨d 0, 0, rfl⟩
  let m := WellFounded.min wellFounded_lt (Set.range d) hne
  have hm_mem : m ∈ Set.range d := WellFounded.min_mem wellFounded_lt (Set.range d) hne
  obtain ⟨N0, hN0⟩ := hm_mem
  refine ⟨N0, m, fun n hn => le_antisymm (hN0 ▸ hanti hn) ?_⟩
  by_contra hlt
  exact WellFounded.not_lt_min wellFounded_lt (Set.range d) ⟨n, rfl⟩ (Nat.lt_of_not_ge hlt)

/-- Every bounded monotone sequence of natural numbers is eventually constant. -/
theorem nat_monotone_bdd_eventually_const (d : ℕ → ℕ) (R : ℕ)
    (hmono : Monotone d) (hbdd : ∀ n, d n ≤ R) :
    ∃ N0 d_inf : ℕ, d_inf ≤ R ∧ ∀ n ≥ N0, d n = d_inf := by
  have hanti : Antitone (fun n => R - d n) := fun i j hij => Nat.sub_le_sub_left (hmono hij) R
  obtain ⟨N0, k, hk⟩ := nat_antitone_eventually_const (fun n => R - d n) hanti
  refine ⟨N0, R - k, Nat.sub_le R k, fun n hn => ?_⟩
  have h1 := hk n hn
  have h2 := hbdd n
  omega

end EventualConstancy

section CumulativeHeight
variable {F : Type*} [Field F] [NumberField F]

/-- Cumulative logarithmic height along the tower up to depth `n`. -/
def towerHeight (F : Type*) [Field F] [NumberField F] (p : ℕ) (a d : ℕ → ℕ) (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range n, stepHeightDefect F p (a j) (d j)

/-- **Linear stabilization of cumulative height.** Once `a n = a_inf` and `d n = d_inf`
for all `n ≥ N0`, `towerHeight (N0 + k) = towerHeight N0 + k * stepHeightDefect a_inf d_inf`. -/
theorem towerHeight_eventually_linear (p : ℕ) (a d : ℕ → ℕ) (N0 a_inf d_inf : ℕ)
    (ha : ∀ n ≥ N0, a n = a_inf) (hd : ∀ n ≥ N0, d n = d_inf) (k : ℕ) :
    towerHeight F p a d (N0 + k) =
      towerHeight F p a d N0 + (k : ℝ) * stepHeightDefect F p a_inf d_inf := by
  induction k with
  | zero => simp [towerHeight]
  | succ k ih =>
    unfold towerHeight at ih ⊢
    rw [← Nat.add_assoc, Finset.sum_range_succ, ih, ha (N0 + k) (Nat.le_add_right N0 k),
      hd (N0 + k) (Nat.le_add_right N0 k)]
    push_cast
    ring

/-- **Zero slope at exact balance.** When `2 * d_inf = a_inf * [F:ℚ]`, the height defect
vanishes identically. -/
theorem stepHeightDefect_zero_of_balanced (p a_inf d_inf : ℕ)
    (hbal : 2 * d_inf = a_inf * Module.finrank ℚ F) :
    stepHeightDefect F p a_inf d_inf = 0 := by
  unfold stepHeightDefect
  have hd : (Module.finrank ℚ F : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Module.finrank_pos (R := ℚ) (M := F)).ne'
  have hreal : (2 : ℝ) * (d_inf : ℝ) = (a_inf : ℝ) * (Module.finrank ℚ F : ℝ) := by
    exact_mod_cast hbal
  have hsub : (a_inf : ℝ) / 2 - (d_inf : ℝ) / (Module.finrank ℚ F : ℝ) = 0 := by
    field_simp [hd]
    linarith
  rw [hsub, zero_mul]

/-- **Uniform height bound on the entire tower.** Once `a n = 16 - r` and `d n = d_inf`
stabilize with `2 * d_inf = (16 - r) * [F:ℚ]`, `towerHeight` is constant beyond `N0`
and uniformly bounded for all `n : ℕ`. -/
theorem towerHeight_bounded_of_balanced (p : ℕ) (a d : ℕ → ℕ) (N0 r d_inf : ℕ)
    (ha : ∀ n ≥ N0, a n = 16 - r) (hd : ∀ n ≥ N0, d n = d_inf)
    (hbal : 2 * d_inf = (16 - r) * Module.finrank ℚ F) :
    (∀ n ≥ N0, towerHeight F p a d n = towerHeight F p a d N0) ∧
      ∃ B : ℝ, ∀ n : ℕ, |towerHeight F p a d n| ≤ B := by
  have hconst : ∀ n ≥ N0, towerHeight F p a d n = towerHeight F p a d N0 := by
    intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [towerHeight_eventually_linear p a d N0 (16 - r) d_inf ha hd k,
      stepHeightDefect_zero_of_balanced p (16 - r) d_inf hbal, mul_zero, add_zero]
  refine ⟨hconst, (Finset.range (N0 + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos N0)⟩
      (fun j => |towerHeight F p a d j|), fun n => ?_⟩
  by_cases hn : n ≤ N0
  · exact Finset.le_sup' (f := fun j => |towerHeight F p a d j|)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))
  · rw [hconst n (Nat.le_of_not_ge hn)]
    exact Finset.le_sup' (f := fun j => |towerHeight F p a d j|)
      (Finset.mem_range.mpr (Nat.lt_succ_self N0))

end CumulativeHeight

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
