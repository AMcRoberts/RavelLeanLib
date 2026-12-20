/- Ravel Project, various models
What `pointsSquare` counts. For a prime p ≡ 3 (mod 4) put
K = 𝔽_p[X]/(X² + 1), a field with p² elements in which every element is
c + d i for unique c, d ∈ 𝔽_p. The curve y² + (x³+1)y = x² + x is covered by
the charts (x, y) and (u, v) = (1/x, y/x³), the second with equation
v² + (1 + u³)v = u⁴ + u⁵. Its projective points are the first chart together
with the points u = 0 of the second. The count is reduced to the packed
evaluator: the change Y = 2y + x³ + 1, the y-fibres via the quadratic
character, the character of 𝔽_{p²} as the Legendre symbol of the norm,
the Horner steps, the table, and the pairing of b with -b. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.Curve249Evaluator
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Algebra.Polynomial.SpecificDegree
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Curve249Count
open Polynomial

section Field
variable (p : ℕ) [hp : Fact p.Prime] [h3 : Fact (p % 4 = 3)]

/-- The modulus `X² + 1`. -/
noncomputable abbrev gauss : (ZMod p)[X] := X ^ 2 + C 1

theorem gauss_monic : (gauss p).Monic := monic_X_pow_add_C 1 two_ne_zero

theorem gauss_natDegree : (gauss p).natDegree = 2 := natDegree_X_pow_add_C

theorem gauss_irreducible : Irreducible (gauss p) := by
  rw [(gauss_monic p).irreducible_iff_roots_eq_zero_of_degree_le_three
    (by rw [gauss_natDegree]) (by rw [gauss_natDegree]; norm_num)]
  refine Multiset.eq_zero_of_forall_notMem fun x hx => ?_
  rw [mem_roots (gauss_monic p).ne_zero, IsRoot, eval_add, eval_pow, eval_X, eval_C] at hx
  have : ¬ IsSquare (-1 : ZMod p) := by
    rw [ZMod.exists_sq_eq_neg_one_iff]; simp [h3.out]
  exact this ⟨x, by linear_combination -hx⟩

instance : Fact (Irreducible (gauss p)) := ⟨gauss_irreducible p⟩

/-- The field with `p²` elements. -/
abbrev K := AdjoinRoot (gauss p)

/-- The element `c + d i`. -/
noncomputable def φ (c d : ZMod p) : K p := AdjoinRoot.of _ c + AdjoinRoot.of _ d * AdjoinRoot.root _

theorem root_sq : (AdjoinRoot.root (gauss p)) ^ 2 = -1 := by
  have h := AdjoinRoot.eval₂_root (gauss p)
  simp only [eval₂_add, eval₂_X_pow, eval₂_C, eval₂_one, map_one] at h
  linear_combination h

theorem φ_injective : Function.Injective (fun q : ZMod p × ZMod p => φ p q.1 q.2) := by
  rintro ⟨c, d⟩ ⟨c', d'⟩ h
  simp only [φ] at h
  have h0 : AdjoinRoot.mk (gauss p) (C (c - c') + C (d - d') * X) = 0 := by
    simp only [map_add, map_mul, AdjoinRoot.mk_C, AdjoinRoot.mk_X, map_sub]
    linear_combination h
  rw [AdjoinRoot.mk_eq_zero] at h0
  have hz : C (c - c') + C (d - d') * X = 0 := by
    by_contra hne
    have hdeg := Polynomial.natDegree_le_of_dvd h0 hne
    rw [gauss_natDegree] at hdeg
    have : (C (c - c') + C (d - d') * X).natDegree ≤ 1 := by
      rw [add_comm]; exact natDegree_linear_le
    omega
  have e0 := congrArg (coeff · 0) hz
  have e1 := congrArg (coeff · 1) hz
  simp at e0 e1
  simp only [Prod.mk.injEq]
  exact ⟨sub_eq_zero.mp e0, sub_eq_zero.mp e1⟩

theorem φ_surjective : Function.Surjective (fun q : ZMod p × ZMod p => φ p q.1 q.2) := by
  intro w
  obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective w
  set r := q %ₘ gauss p
  have hr : AdjoinRoot.mk (gauss p) q = AdjoinRoot.mk (gauss p) r := by
    rw [AdjoinRoot.mk_eq_mk]
    rw [show r = q - gauss p * (q /ₘ gauss p) from modByMonic_eq_sub_mul_div q (gauss p)]
    exact ⟨q /ₘ gauss p, by ring⟩
  have hdeg : r.degree ≤ 1 := by
    have := degree_modByMonic_lt q (gauss_monic p)
    rw [degree_eq_natDegree (gauss_monic p).ne_zero, gauss_natDegree] at this
    exact Order.le_of_lt_succ this
  refine ⟨(r.coeff 0, r.coeff 1), ?_⟩
  simp only [φ, hr]
  conv_rhs => rw [eq_X_add_C_of_degree_le_one hdeg]
  simp only [map_add, map_mul, AdjoinRoot.mk_C, AdjoinRoot.mk_X]
  ring

/-- Coordinates `𝔽_p × 𝔽_p ≃ K`. -/
noncomputable def coords : ZMod p × ZMod p ≃ K p :=
  Equiv.ofBijective _ ⟨φ_injective p, φ_surjective p⟩

noncomputable instance : Fintype (K p) := Fintype.ofEquiv _ (coords p)
noncomputable instance : DecidableEq (K p) := Classical.decEq _

theorem card_K : Fintype.card (K p) = p * p := by
  rw [Fintype.card_congr (coords p).symm, Fintype.card_prod, ZMod.card]

instance : CharP (K p) p :=
  charP_of_injective_algebraMap (algebraMap (ZMod p) (K p)).injective p

theorem p_odd : p % 2 = 1 := by have := h3.out; omega

theorem ringChar_ne_two : ringChar (K p) ≠ 2 := by
  rw [ringChar.eq (K p) p]; have := h3.out; omega

/-- Frobenius is conjugation: `(c + d i)^p = c - d i`. -/
theorem φ_pow_p (c d : ZMod p) : φ p c d ^ p = φ p c (-d) := by
  simp only [φ]
  rw [add_pow_char, mul_pow, ← map_pow, ← map_pow, ZMod.pow_card, ZMod.pow_card]
  obtain ⟨k, hk⟩ : ∃ k, p = 2 * (2 * k + 1) + 1 := ⟨p / 4, by have := h3.out; omega⟩
  have : AdjoinRoot.root (gauss p) ^ p = - AdjoinRoot.root (gauss p) := by
    have e := congrArg (AdjoinRoot.root (gauss p) ^ ·) hk
    rw [e, pow_succ, pow_mul, root_sq, Odd.neg_one_pow ⟨k, rfl⟩]; ring
  rw [this, map_neg]; ring

/-- The norm: `(c + d i)^(p+1) = c² + d²`. -/
theorem φ_pow_succ (c d : ZMod p) :
    φ p c d ^ (p + 1) = AdjoinRoot.of _ (c ^ 2 + d ^ 2) := by
  rw [pow_succ, φ_pow_p]
  simp only [φ, map_add, map_pow, map_neg]
  linear_combination (-(AdjoinRoot.of (gauss p) d) ^ 2) * root_sq p

end Field

section Character
variable (p : ℕ) [hp : Fact p.Prime] [h3 : Fact (p % 4 = 3)]

theorem quadraticChar_vals {L : Type*} [Field L] [Fintype L] [DecidableEq L] (a : L) :
    quadraticChar L a = 0 ∨ quadraticChar L a = 1 ∨ quadraticChar L a = -1 := by
  by_cases ha : a = 0
  · left; rw [ha, quadraticChar_zero]
  · right; exact quadraticChar_dichotomy ha

omit h3 in
/-- Values in `{0, 1, -1}` are separated by any ring of characteristic `p ≥ 3`. -/
theorem small_inj {R : Type*} [Ring R] [CharP R p] (hp3 : 3 ≤ p) {a b : ℤ}
    (ha : a = 0 ∨ a = 1 ∨ a = -1) (hb : b = 0 ∨ b = 1 ∨ b = -1)
    (h : (a : R) = (b : R)) : a = b := by
  have h' : ((a - b : ℤ) : R) = 0 := by push_cast; rw [h, sub_self]
  rw [CharP.intCast_eq_zero_iff R p] at h'
  have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h'
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> simp at this ⊢ <;>
    first | (apply this; omega) | omega

theorem three_le : 3 ≤ p := by have := h3.out; have := hp.out.two_le; omega

theorem card_half : p * p / 2 = (p + 1) * (p / 2) := by
  obtain ⟨m, hm⟩ : ∃ m, p = 2 * m + 1 := ⟨p / 2, by have := h3.out; omega⟩
  have e : p * p = 2 * ((p + 1) * (p / 2)) + 1 := by
    rw [show p / 2 = m by omega, hm]; ring
  rw [e]; omega

theorem ringChar_zmod_ne_two : ringChar (ZMod p) ≠ 2 := by
  rw [ZMod.ringChar_zmod_n]; have := h3.out; omega

/-- The quadratic character of `𝔽_{p²}` at `c + d i` is the Legendre symbol of `c² + d²`. -/
theorem quadraticChar_φ (c d : ZMod p) :
    quadraticChar (K p) (φ p c d) = quadraticChar (ZMod p) (c ^ 2 + d ^ 2) := by
  apply small_inj p (R := K p) (three_le p) (quadraticChar_vals _) (quadraticChar_vals _)
  rw [quadraticChar_eq_pow_of_char_ne_two' (ringChar_ne_two p), card_K, card_half, pow_mul,
    φ_pow_succ, ← map_pow]
  have hZ := quadraticChar_eq_pow_of_char_ne_two' (ringChar_zmod_ne_two p) (c ^ 2 + d ^ 2)
  rw [ZMod.card] at hZ
  rw [← hZ, map_intCast]

/-- On `𝔽_p` itself the character is read from `y^(p/2)`. -/
theorem quadraticChar_euler (y : ℕ) (hy : y % p ≠ 0) :
    quadraticChar (ZMod p) (y : ZMod p) = if y ^ (p / 2) % p = 1 then 1 else -1 := by
  have hy0 : (y : ZMod p) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero]
  have key := quadraticChar_eq_pow_of_char_ne_two' (ringChar_zmod_ne_two p) (y : ZMod p)
  rw [ZMod.card] at key
  rcases quadraticChar_dichotomy hy0 with h | h <;> rw [h] at key ⊢ <;> split_ifs with hc
  · rfl
  · exfalso; apply hc
    have : ((y ^ (p / 2) % p : ℕ) : ZMod p) = 1 := by push_cast [ZMod.natCast_mod]; rw [← key]; simp
    have hlt : y ^ (p / 2) % p < p := Nat.mod_lt _ hp.out.pos
    rw [← ZMod.val_natCast_of_lt hlt, this, ZMod.val_one]
  · exfalso
    have : ((y ^ (p / 2) % p : ℕ) : ZMod p) = 1 := by rw [hc]; simp
    push_cast [ZMod.natCast_mod] at this
    rw [← key] at this
    exact absurd (small_inj p (R := ZMod p) (three_le p) (a := -1) (b := 1) (by simp) (by simp)
      (by exact_mod_cast this)) (by norm_num)
  · rfl

/-- The table is correct as soon as its finite comparison with Euler's criterion holds. -/
theorem look_table (htab : ∀ y < p, look (table p) y =
      if y = 0 then 1 else if y ^ (p / 2) % p = 1 then 2 else 0)
    (y : ℕ) (hy : y < p) : (look (table p) y : ℤ) = quadraticChar (ZMod p) (y : ZMod p) + 1 := by
  rw [htab y hy]
  by_cases h0 : y = 0
  · subst h0; simp
  · rw [quadraticChar_euler p y (by rwa [Nat.mod_eq_of_lt hy])]
    split_ifs <;> simp_all

end Character

section Horner
variable (p : ℕ) [hp : Fact p.Prime] [h3 : Fact (p % 4 = 3)]

/-- The sextic of the odd-characteristic model. -/
def sextic {L : Type*} [CommRing L] (z : L) : L := z ^ 6 + 2 * z ^ 3 + 4 * z ^ 2 + 4 * z + 1

private theorem nat_add (a b : ℕ) : Nat.add a b = a + b := rfl
private theorem nat_mul (a b : ℕ) : Nat.mul a b = a * b := rfl
private theorem nat_mod (a b : ℕ) : Nat.mod a b = a % b := rfl
private theorem nat_sub (a b : ℕ) : Nat.sub a b = a - b := rfl

omit h3 in
theorem step_fst (a b u v c : ℕ) :
    ((step p a b u v c).1 : ZMod p) = (u : ZMod p) * a - v * b + c := by
  simp only [step, nat_add, nat_mul, nat_mod, nat_sub]
  push_cast [ZMod.natCast_mod, Nat.cast_sub hp.out.one_le, ZMod.natCast_self]
  ring

omit h3 in
theorem step_snd (a b u v c : ℕ) :
    ((step p a b u v c).2 : ZMod p) = (u : ZMod p) * b + v * a := by
  simp only [step, nat_add, nat_mul, nat_mod]
  push_cast [ZMod.natCast_mod]
  ring

theorem φ_step (a b u v c : ZMod p) :
    φ p (u * a - v * b + c) (u * b + v * a) = φ p u v * φ p a b + AdjoinRoot.of _ c := by
  simp only [φ, map_add, map_sub, map_mul]
  linear_combination (-(AdjoinRoot.of (gauss p) v * AdjoinRoot.of (gauss p) b)) * root_sq p

/-- One Horner step on coordinate pairs. -/
def hz (a b : ZMod p) (q : ZMod p × ZMod p) (c : ZMod p) : ZMod p × ZMod p :=
  (q.1 * a - q.2 * b + c, q.1 * b + q.2 * a)

theorem φ_hz (a b : ZMod p) (q : ZMod p × ZMod p) (c : ZMod p) :
    φ p (hz p a b q c).1 (hz p a b q c).2 = φ p q.1 q.2 * φ p a b + AdjoinRoot.of _ c :=
  φ_step p a b q.1 q.2 c

/-- Coordinates of the sextic at `a + b i`. -/
def horner (a b : ZMod p) : ZMod p × ZMod p :=
  hz p a b (hz p a b (hz p a b (hz p a b (hz p a b (a, b) 0) 2) 4) 4) 1

theorem φ_horner (a b : ZMod p) : φ p (horner p a b).1 (horner p a b).2 = sextic (φ p a b) := by
  simp only [horner]
  rw [φ_hz, φ_hz, φ_hz, φ_hz, φ_hz]
  simp only [sextic, map_zero, map_one, map_ofNat]
  ring

theorem horner_zero (a : ZMod p) : horner p a 0 = (sextic a, 0) := by
  simp only [horner, hz, sextic, Prod.mk.injEq]; constructor <;> ring

omit hp h3 in
theorem chain_eq (a b : ℕ) :
    chain p a b =
      let s₂ := step p a b a b 0
      let s₃ := step p a b s₂.1 s₂.2 2
      let s₄ := step p a b s₃.1 s₃.2 4
      let s₅ := step p a b s₄.1 s₄.2 4
      step p a b s₅.1 s₅.2 1 := rfl

omit h3 in
/-- The evaluator's Horner chain is the coordinate Horner chain. -/
theorem chain_cast (a b : ℕ) :
    ((chain p a b).1 : ZMod p) = (horner p a b).1 ∧ ((chain p a b).2 : ZMod p) = (horner p a b).2 := by
  rw [chain_eq]
  simp only [step_fst, step_snd, horner, hz, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]
  refine ⟨?_, ?_⟩ <;> first | trivial | rfl

omit h3 in
theorem chain_fst_lt (a b : ℕ) : (chain p a b).1 < p := by
  rw [chain_eq]; exact Nat.mod_lt _ hp.out.pos

omit h3 in
theorem sexticNorm_lt (a b : ℕ) : sexticNorm p a b < p := Nat.mod_lt _ hp.out.pos

omit h3 in
/-- The packed norm is `c² + d²` for the coordinates of the sextic. -/
theorem sexticNorm_cast (a b : ℕ) :
    (sexticNorm p a b : ZMod p) = (horner p a b).1 ^ 2 + (horner p a b).2 ^ 2 := by
  have h : sexticNorm p a b = Nat.mod (Nat.add (Nat.mul (chain p a b).1 (chain p a b).1)
      (Nat.mul (chain p a b).2 (chain p a b).2)) p := rfl
  rw [h]
  simp only [nat_add, nat_mul, nat_mod]
  push_cast [ZMod.natCast_mod]
  rw [(chain_cast p a b).1, (chain_cast p a b).2]
  ring

end Horner

section Curve
variable (L : Type*) [Field L]

/-- The affine chart `y² + (x³ + 1)y = x² + x` of the original curve. -/
abbrev Chart1 := {q : L × L // q.2 ^ 2 + (q.1 ^ 3 + 1) * q.2 = q.1 ^ 2 + q.1}

/-- The chart at infinity, `u = 1/x`, `v = y/x³`. -/
abbrev Chart2 := {q : L × L // q.2 ^ 2 + (1 + q.1 ^ 3) * q.2 = q.1 ^ 4 + q.1 ^ 5}

/-- Points of the second chart not in the first. -/
abbrev AtInfinity := {q : Chart2 L // q.1.1 = 0}

/-- Projective points: the first chart and the points at infinity of the second. -/
abbrev ProjPoints := Chart1 L ⊕ AtInfinity L

/-- The two charts agree on their overlap `x u = 1`, so `ProjPoints` lists each point once. -/
def glue : {q : Chart2 L // q.1.1 ≠ 0} ≃ {q : Chart1 L // q.1.1 ≠ 0} where
  toFun q := ⟨⟨(q.1.1.1⁻¹, q.1.1.2 / q.1.1.1 ^ 3), by
      obtain ⟨⟨⟨u, v⟩, h⟩, hu⟩ := q
      simp only at h hu ⊢
      field_simp
      linear_combination h⟩, by simpa using q.2⟩
  invFun q := ⟨⟨(q.1.1.1⁻¹, q.1.1.2 / q.1.1.1 ^ 3), by
      obtain ⟨⟨⟨x, y⟩, h⟩, hx⟩ := q
      simp only at h hx ⊢
      field_simp
      linear_combination h⟩, by simpa using q.2⟩
  left_inv q := by
    obtain ⟨⟨⟨u, v⟩, h⟩, hu⟩ := q
    simp only at hu
    ext <;> simp <;> field_simp
  right_inv q := by
    obtain ⟨⟨⟨x, y⟩, h⟩, hx⟩ := q
    simp only at hx
    ext <;> simp <;> field_simp

variable [Fintype L] [DecidableEq L]

theorem card_atInfinity : Fintype.card (AtInfinity L) = 2 := by
  let e : AtInfinity L ≃ {v : L // v ^ 2 + v = 0} :=
    { toFun := fun q => ⟨q.1.1.2, by have h := q.1.2; rw [q.2] at h; simpa using h⟩
      invFun := fun v => ⟨⟨(0, v.1), by simpa using v.2⟩, rfl⟩
      left_inv := fun q => by
        obtain ⟨⟨⟨u, v⟩, h⟩, hu⟩ := q
        simp only at hu; subst hu; rfl
      right_inv := fun v => rfl }
  rw [Fintype.card_congr e, Fintype.card_subtype]
  have : (Finset.univ.filter fun v : L => v ^ 2 + v = 0) = {0, -1} := by
    ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · intro h
      have : v * (v + 1) = 0 := by linear_combination h
      rcases mul_eq_zero.mp this with h0 | h1
      · exact Or.inl h0
      · exact Or.inr (by linear_combination h1)
    · rintro (rfl | rfl) <;> ring
  rw [this, Finset.card_pair (by simp)]

theorem card_proj : Fintype.card (ProjPoints L) = Fintype.card (Chart1 L) + 2 := by
  rw [Fintype.card_sum, card_atInfinity]

/-- The change `Y = 2y + x³ + 1` to the sextic model, fibred over `x`. -/
def toSextic (h2 : (2 : L) ≠ 0) : Chart1 L ≃ Σ x : L, {Y : L // Y ^ 2 = sextic x} where
  toFun q := ⟨q.1.1, ⟨2 * q.1.2 + q.1.1 ^ 3 + 1, by
      have h := q.2; simp only [sextic]; linear_combination 4 * h⟩⟩
  invFun q := ⟨(q.1, (q.2.1 - q.1 ^ 3 - 1) / 2), by
      have h := q.2.2; simp only [sextic] at h ⊢
      field_simp
      linear_combination h⟩
  left_inv q := by
    obtain ⟨⟨x, y⟩, h⟩ := q
    ext <;> simp; field_simp; ring
  right_inv q := by
    obtain ⟨x, ⟨Y, h⟩⟩ := q
    simp only [Sigma.mk.injEq, heq_eq_eq, true_and]
    ext; simp; field_simp; ring

theorem card_sqrts (hL : ringChar L ≠ 2) (w : L) :
    ((Fintype.card {Y : L // Y ^ 2 = w} : ℕ) : ℤ) = quadraticChar L w + 1 := by
  rw [← quadraticChar_card_sqrts hL w, Set.toFinset_card]
  congr 1

/-- Projective points by the quadratic character of the sextic. -/
theorem card_proj_eq (hL : ringChar L ≠ 2) :
    (Fintype.card (ProjPoints L) : ℤ) = 2 + ∑ x : L, (quadraticChar L (sextic x) + 1) := by
  rw [card_proj, Fintype.card_congr (toSextic L (Ring.two_ne_zero hL)), Fintype.card_sigma]
  push_cast
  rw [add_comm]
  congr 1
  exact Finset.sum_congr rfl fun x _ => card_sqrts L hL _

end Curve

section Count
variable (p : ℕ) [hp : Fact p.Prime] [h3 : Fact (p % 4 = 3)]

omit h3 in
theorem sum_zmod (g : ZMod p → ℤ) : ∑ c : ZMod p, g c = ∑ n ∈ Finset.range p, g n := by
  refine Finset.sum_nbij' ZMod.val (fun n => (n : ZMod p)) ?_ ?_ ?_ ?_ ?_
  · intro c _; exact Finset.mem_range.mpr (ZMod.val_lt c)
  · intro n _; exact Finset.mem_univ _
  · intro c _; exact ZMod.natCast_zmod_val c
  · intro n hn; exact ZMod.val_cast_of_lt (Finset.mem_range.mp hn)
  · intro c _; rw [ZMod.natCast_zmod_val]

theorem sum_K (g : K p → ℤ) : ∑ x, g x = ∑ c : ZMod p, ∑ d : ZMod p, g (φ p c d) := by
  rw [← (coords p).sum_comp, Fintype.sum_prod_type]; rfl

/-- The table entry at the packed norm is `1 + χ` of the sextic over `𝔽_{p²}`. -/
theorem look_norm (htab : ∀ y < p, look (table p) y =
      if y = 0 then 1 else if y ^ (p / 2) % p = 1 then 2 else 0) (n m : ℕ) :
    (look (table p) (sexticNorm p n m) : ℤ) = quadraticChar (K p) (sextic (φ p n m)) + 1 := by
  rw [look_table p htab _ (sexticNorm_lt p n m), sexticNorm_cast, ← φ_horner, quadraticChar_φ]

theorem sextic_frobenius (z : K p) : sextic (z ^ p) = sextic z ^ p := by
  simp only [sextic, ← frobenius_def, map_add, map_mul, map_pow, map_ofNat, map_one]

theorem quadraticChar_pow_p (w : K p) : quadraticChar (K p) (w ^ p) = quadraticChar (K p) w := by
  rw [map_pow]
  have hodd : Odd p := Nat.odd_iff.mpr (p_odd p)
  rcases quadraticChar_vals w with h | h | h <;> rw [h]
  · exact zero_pow hp.out.ne_zero
  · exact one_pow _
  · exact hodd.neg_one_pow

/-- Conjugate points contribute equally. -/
theorem look_reflect (htab : ∀ y < p, look (table p) y =
      if y = 0 then 1 else if y ^ (p / 2) % p = 1 then 2 else 0) (n m : ℕ) (hm : m ≤ p) :
    (look (table p) (sexticNorm p n (p - m)) : ℤ) = look (table p) (sexticNorm p n m) := by
  rw [look_norm p htab, look_norm p htab]
  have : ((p - m : ℕ) : ZMod p) = -(m : ZMod p) := by
    rw [Nat.cast_sub hm, ZMod.natCast_self, zero_sub]
  rw [this, ← φ_pow_p, sextic_frobenius, quadraticChar_pow_p]

theorem sum_halves (k : ℕ) (H : ℕ → ℤ) (hs : ∀ m, 1 ≤ m → m ≤ 2 * k → H (2 * k + 1 - m) = H m) :
    ∑ m ∈ Finset.range (2 * k + 1), H m = H 0 + 2 * ∑ m ∈ Finset.range k, H (m + 1) := by
  rw [Finset.sum_range_succ', two_mul k, Finset.sum_range_add]
  have : ∑ j ∈ Finset.range k, H (k + j + 1) = ∑ j ∈ Finset.range k, H (j + 1) := by
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj := Finset.mem_range.mp hj
    rw [show k + (k - 1 - j) + 1 = 2 * k + 1 - (j + 1) by omega]
    exact hs _ (by omega) (by omega)
  rw [this]; ring

theorem natrec_sum (f : ℕ → ℕ) (n : ℕ) :
    Nat.rec (motive := fun _ => ℕ) 0 (fun b acc => Nat.add acc (f b)) n = ∑ b ∈ Finset.range n, f b := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Finset.sum_range_succ, ← ih]; rfl

/-- **Projective points over `𝔽_{p²}`.** -/
theorem card_square (htab : ∀ y < p, look (table p) y =
      if y = 0 then 1 else if y ^ (p / 2) % p = 1 then 2 else 0) :
    Fintype.card (ProjPoints (K p)) = pointsSquare p := by
  obtain ⟨k, hk⟩ : ∃ k, p = 2 * k + 1 := ⟨p / 2, by have := p_odd p; omega⟩
  have hrow : ∀ n, (row p (table p) n : ℤ) = ∑ m ∈ Finset.range p, (look (table p) (sexticNorm p n m) : ℤ) := by
    intro n
    have h := natrec_sum (fun b => look (table p) (sexticNorm p n (Nat.succ b))) (Nat.div (Nat.sub p 1) 2)
    have hk2 : Nat.div (Nat.sub p 1) 2 = k := by show (p - 1) / 2 = k; omega
    show ((Nat.add _ (Nat.mul 2 _) : ℕ) : ℤ) = _
    rw [h, hk2, hk, sum_halves k _ (fun m h1 h2 => by rw [← hk]; exact look_reflect p htab n m (by omega))]
    simp only [nat_add, nat_mul]; push_cast; rfl
  have htot : (pointsSquare p : ℤ) = 2 + ∑ n ∈ Finset.range p, (row p (table p) n : ℤ) := by
    have h := natrec_sum (fun a => row p (table p) a) p
    show ((Nat.add 2 _ : ℕ) : ℤ) = _
    rw [h]; simp only [nat_add]; push_cast; rfl
  have : (Fintype.card (ProjPoints (K p)) : ℤ) = pointsSquare p := by
    rw [card_proj_eq _ (ringChar_ne_two p), sum_K, htot, sum_zmod]
    congr 1
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [hrow, sum_zmod]
    exact Finset.sum_congr rfl fun m _ => (look_norm p htab n m).symm
  exact_mod_cast this

/-- **Projective points over `𝔽_p`.** -/
theorem card_line (htab : ∀ y < p, look (table p) y =
      if y = 0 then 1 else if y ^ (p / 2) % p = 1 then 2 else 0) :
    Fintype.card (ProjPoints (ZMod p)) = pointsLine p := by
  have htot : (pointsLine p : ℤ) =
      2 + ∑ n ∈ Finset.range p, (look (table p) (chain p n 0).1 : ℤ) := by
    have h := natrec_sum (fun a => look (table p) (chain p a 0).1) p
    show ((Nat.add 2 _ : ℕ) : ℤ) = _
    rw [h]; simp only [nat_add]; push_cast; rfl
  have : (Fintype.card (ProjPoints (ZMod p)) : ℤ) = pointsLine p := by
    rw [card_proj_eq _ (ringChar_zmod_ne_two p), htot, sum_zmod]
    congr 1
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [look_table p htab _ (chain_fst_lt p n 0), (chain_cast p n 0).1, Nat.cast_zero, horner_zero]
  exact_mod_cast this

end Count

end Foundations.NumberTheory.AbelianSurfaces.Scalar.Curve249Count
