import Foundations.Substitutions.Geometry.TileMeasure
import Foundations.FiniteAdelicCarrier.TracePerron

/-! # Multiplicity divides the gluing index (model steps 7 + 15, formal)

`subcover_real_ratio`: if the tiles counted with weights `a` cover almost every point exactly `N` times, then
`N · Σ_b w_b r_b = d · Σ_b a_b w_b r_b` for any positive Perron vector `r` of the parent matrix (`d` the covering
multiplicity; `multiplicity_ratio` with `tile_measure_formula`).

`multiplicity_dvd_trace`: combined with the trace lemma (`TracePerron.dvd_of_real_ratio`): for every integral
splitting constant `G` (e.g. `|GP|`, `card_smul_mem_glue`) and every `h` with `h(M)` integral,
`G · (N/d) · Tr(h(β)) ∈ ℤ`. With `Tr(h(β)) = t_β` (Bezout on the power sums): `d ∣ G · N · t_β`.
In particular an interlacing letter family (`N = 1`) with `G = 1`, `t_β = 1` forces `d = 1`.
-/

namespace Foundations.Substitutions.Geometry
open MeasureTheory Foundations.FiniteAdelicCarrier.Executable Filter Topology Polynomial
open scoped ENNReal NNReal

variable {T E Q : Type*} {n : ℕ} [NormedAddCommGroup T] [Fintype E] [DecidableEq E] [AddCommGroup Q]
  (S : SelfReplicatingTiling T (Fin n) E Q)

namespace SelfReplicatingTiling

section measure

variable [Countable Q] [MeasurableSpace T] [BorelSpace T] [ProperSpace T]
  (μ : Measure T) [μ.IsAddHaarMeasure]

/-- **The real multiplicity ratio.** -/
theorem subcover_real_ratio (P : S.Presentation) (hdense : Dense (Set.range S.γ))
    (hprim : Matrix.IsPrimitive S.parentMatrix) (r : Fin n → ℝ) (hr : ∀ b, 0 < r b)
    (hreig : ∀ b, ∑ c, S.parentMatrix b c * r c = S.lam * r b)
    (F : Set (T × ℝ)) (hF : MeasurableSet F)
    (huniq : ∀ x : T × ℝ, ∃! g : S.returnLattice, (g : T × ℝ) + x ∈ F)
    (a : Fin n → ℕ) (N : ℕ) (hN : ∀ᵐ x ∂(μ.prod volume), S.cCw a x = N) :
    (N : ℝ) * ∑ b, S.w b * r b = S.genericDegree * ∑ b, (a b : ℝ) * S.w b * r b := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn; simp
  have hrat := S.multiplicity_ratio μ P hdense a N F hF huniq hN
  have hfin : ∀ b, μ (S.tile b) * ENNReal.ofReal (S.w b) ≠ ⊤ := fun b =>
    ENNReal.mul_ne_top (S.tile_measure_ne_top μ b) ENNReal.ofReal_ne_top
  have hreal := congrArg ENNReal.toReal hrat
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_sum fun b _ => hfin b,
    ENNReal.toReal_sum fun b _ => ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (hfin b)] at hreal
  simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (S.w_pos _).le] at hreal
  -- tile masses are t · r
  set t : ℝ := S.genericDegree * ((μ.prod volume) F).toReal / ∑ c, S.w c * r c with ht
  have hm : ∀ b, (μ (S.tile b)).toReal = t * r b := by
    intro b
    have := S.tile_measure_formula μ P hdense hprim r hr hreig F hF huniq b
    unfold tileMass at this
    rw [this, ht]; ring
  have htne : t ≠ 0 := by
    intro h0
    have hpos := S.tileMass_pos μ hprim ⟨0, hn⟩
    unfold tileMass at hpos
    rw [hm, h0, zero_mul] at hpos
    exact lt_irrefl _ hpos
  simp_rw [hm] at hreal
  have e1 : ∑ b, t * r b * S.w b = t * ∑ b, S.w b * r b := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring
  have e2 : ∑ b, (a b : ℝ) * (t * r b * S.w b) = t * ∑ b, (a b : ℝ) * S.w b * r b := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring
  rw [e1, e2] at hreal
  have := mul_left_cancel₀ htne (by linarith [hreal] : t * ((N : ℝ) * ∑ b, S.w b * r b) =
    t * ((S.genericDegree : ℝ) * ∑ b, (a b : ℝ) * S.w b * r b))
  exact this

open Foundations.FiniteAdelicCarrier.TracePerron Foundations.Substitutions.Dynamics.SymmetricPerron Matrix in
/-- **Multiplicity divides the gluing index times the trace.** -/
theorem multiplicity_dvd_trace (P : S.Presentation) (hdense : Dense (Set.range S.γ))
    (hprim : Matrix.IsPrimitive S.parentMatrix) (r : Fin n → ℝ) (hr : ∀ b, 0 < r b)
    (hreig : ∀ b, ∑ c, S.parentMatrix b c * r c = S.lam * r b)
    (F : Set (T × ℝ)) (hF : MeasurableSet F)
    (huniq : ∀ x : T × ℝ, ∃! g : S.returnLattice, (g : T × ℝ) + x ∈ F)
    (a : Fin n → ℕ) (N : ℕ) (hN : ∀ᵐ x ∂(μ.prod volume), S.cCw a x = N)
    {f : ℚ[X]} [Fact (Irreducible f)] (Mq : Matrix (Fin n) (Fin n) ℚ) (u rK : Fin n → AdjoinRoot f)
    (hu : IsLeft Mq u) (hrK : IsRight Mq rK) (hnorm : ∑ i, u i * rK i = 1)
    (hdim : Module.finrank ℚ (V Mq f) = f.natDegree) (G : ℕ)
    (hsplit : ∀ v : Fin n → ℤ, ∃ p q : Fin n → ℤ, (G : ℤ) • v = p + q ∧
      aeval Mq f *ᵥ (fun i => (p i : ℚ)) = 0 ∧ ψ u (fun i => (q i : ℚ)) = 0)
    (ρ : AdjoinRoot f →+* ℝ) (cu cr : ℝ) (hρu : ∀ i, ρ (u i) = cu * S.w i) (hρr : ∀ i, ρ (rK i) = cr * r i)
    (h : ℚ[X]) (hint : ∀ i j, ∃ z : ℤ, aeval Mq h i j = z) :
    ∃ z : ℤ, (G : ℚ) * ((N : ℚ) / S.genericDegree) *
      Algebra.trace ℚ (AdjoinRoot f) (aeval (AdjoinRoot.root f) h) = z := by
  have hd : 0 < S.genericDegree := by unfold genericDegree; exact S.one_le_degree _
  exact dvd_of_real_ratio Mq u rK hu hrK hnorm hdim G hsplit ρ S.w r cu cr hρu hρr a N
    S.genericDegree hd (S.subcover_real_ratio μ P hdense hprim r hr hreig F hF huniq a N hN) h hint

open Foundations.FiniteAdelicCarrier.TracePerron Foundations.Substitutions.Dynamics.SymmetricPerron Matrix in
/-- **Irreducible case.** If `f(M) = 0` with `deg f = n` (σ irreducible), the splitting holds with `G = 1`, so the
covering multiplicity `d` satisfies `(N/d) · Tr(h(β)) ∈ ℤ` for every constant weighted letter sub-covering. With
`Tr(h(β)) = t_β = 1`: `d ∣ N`; an interlacing letter family forces `d = 1`. -/
theorem irreducible_multiplicity_dvd (P : S.Presentation) (hdense : Dense (Set.range S.γ))
    (hprim : Matrix.IsPrimitive S.parentMatrix) (r : Fin n → ℝ) (hr : ∀ b, 0 < r b)
    (hreig : ∀ b, ∑ c, S.parentMatrix b c * r c = S.lam * r b)
    (F : Set (T × ℝ)) (hF : MeasurableSet F)
    (huniq : ∀ x : T × ℝ, ∃! g : S.returnLattice, (g : T × ℝ) + x ∈ F)
    (a : Fin n → ℕ) (N : ℕ) (hN : ∀ᵐ x ∂(μ.prod volume), S.cCw a x = N)
    {f : ℚ[X]} [Fact (Irreducible f)] (Mq : Matrix (Fin n) (Fin n) ℚ) (hfM : aeval Mq f = 0)
    (hdeg : f.natDegree = n) (u rK : Fin n → AdjoinRoot f)
    (hu : IsLeft Mq u) (hrK : IsRight Mq rK) (hnorm : ∑ i, u i * rK i = 1)
    (ρ : AdjoinRoot f →+* ℝ) (cu cr : ℝ) (hρu : ∀ i, ρ (u i) = cu * S.w i) (hρr : ∀ i, ρ (rK i) = cr * r i)
    (h : ℚ[X]) (hint : ∀ i j, ∃ z : ℤ, aeval Mq h i j = z) :
    ∃ z : ℤ, ((N : ℚ) / S.genericDegree) *
      Algebra.trace ℚ (AdjoinRoot f) (aeval (AdjoinRoot.root f) h) = z := by
  have hV : V Mq f = ⊤ := by
    ext v
    simp only [Submodule.mem_top, iff_true]
    rw [mem_V, pact, hfM, zero_mulVec]
  have hdim : Module.finrank ℚ (V Mq f) = f.natDegree := by
    rw [hV, finrank_top, Module.finrank_fin_fun, hdeg]
  have hsplit : ∀ v : Fin n → ℤ, ∃ p q : Fin n → ℤ, ((1 : ℕ) : ℤ) • v = p + q ∧
      aeval Mq f *ᵥ (fun i => (p i : ℚ)) = 0 ∧ ψ u (fun i => (q i : ℚ)) = 0 := by
    intro v
    refine ⟨v, 0, by simp, by rw [hfM, zero_mulVec], ?_⟩
    simp [ψ]
  obtain ⟨z, hz⟩ := S.multiplicity_dvd_trace μ P hdense hprim r hr hreig F hF huniq a N hN Mq u rK hu hrK hnorm
    hdim 1 hsplit ρ cu cr hρu hρr h hint
  exact ⟨z, by simpa using hz⟩

end measure

end SelfReplicatingTiling

end Foundations.Substitutions.Geometry
