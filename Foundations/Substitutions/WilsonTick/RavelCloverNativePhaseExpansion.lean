import Foundations.Substitutions.WilsonTick.RavelCloverNativeHierarchy

/-! # Uniform pure-phase estimates give the operator product expansion

The radius threshold must work for all spectators and phases at once.
The mixture estimate follows by integrating before taking the norm.
Fixed multiplicative constants are absorbed into the exponent slack.
-/
namespace Foundations.Substitutions.WilsonTick.CloverNative.Assembly
open MeasureTheory Filter Topology YangMills Set
open YangMills.Hierarchy
noncomputable section
variable {g : GaugeGroup} {W : WilsonFamily g} (T : Hierarchy W)
variable {I J : Type} [Fintype I] [Fintype J]

def remainder (a : I → T.Tag) (b : J → T.Tag) (D : ℕ)
    (x : I → Spacetime) (o : Spacetime) (y : J → Spacetime) (s : Option T.Character) :=
  T.grouped s a x b y - ∑ j : Fin (D+1), ∑ i : T.Channel j.val,
    T.coefficient a j.val i x o *
      T.grouped s (fun _ : Unit => ⟨j.val,T.actor j.val i⟩) (fun _ => o) b y

structure PhaseEstimates : Prop where
  coefficients : ∀ {I : Type} [Fintype I] (a : I → T.Tag) (M η ε : ℝ),
    0 ≤ M → 0 < η → 0 < ε → ∀ j (i : T.Channel j), ∃ K : ℝ,
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ x o, Within r M η x o →
      ‖T.coefficient a j i x o‖ ≤ K * r ^ ((j:ℝ)-T.weight a-ε)
  phases : ∀ {I J : Type} [Fintype I] [Fintype J] (a : I → T.Tag) (b : J → T.Tag)
    (M η c ε : ℝ), 0 ≤ M → 0 < η → 0 < c → 0 < ε → ∀ D, ∃ K : ℝ,
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ x o y, Within r M η x o → Clear o y c →
      ∀ s, ‖remainder T a b D x o y (some s)‖ ≤ K * r ^ ((D:ℝ)+1-T.weight a-ε)

omit [Fintype I] [Fintype J] in
theorem disjoint_slots {x : I → Spacetime} {o : Spacetime} {y : J → Spacetime}
    {r M η c : ℝ} (rp : 0 < r) (ep : 0 < η) (cp : 0 < c)
    (fit : M*r < c) (w : Within r M η x o) (h : Clear o y c) :
    Function.Injective (Sum.elim x y) := by
  have cross (i j) : x i ≠ y j := by
    intro eq
    have lo := h.1 j
    rw [norm_sub_rev,← eq] at lo
    exact fit.not_ge (lo.trans (w.1 i))
  intro u v e
  cases u with
  | inl i =>
    cases v with
    | inl j =>
      change x i = x j at e
      by_contra bad
      have p := w.2 i j (fun a => bad (congrArg Sum.inl a))
      rw [e,sub_self,norm_zero] at p
      exact (mul_pos ep rp).not_ge p
    | inr j => exact (cross i j e).elim
  | inr i =>
    cases v with
    | inl j => exact (cross j i e.symm).elim
    | inr j =>
      change y i = y j at e
      by_contra bad
      have p := h.2 i j (fun a => bad (congrArg Sum.inr a))
      rw [e,sub_self,norm_zero] at p
      exact cp.not_ge p

theorem grouped_law (h : T.Reconstructed)
    (a : I → T.Tag) (b : J → T.Tag) (x : I → Spacetime) (y : J → Spacetime)
    (sep : Function.Injective (Sum.elim x y)) :
    Integrable (fun i => T.grouped (some i) a x b y) T.phaseMeasure ∧
    (∫ i, T.grouped (some i) a x b y ∂T.phaseMeasure) = T.grouped none a x b y := by
  have := h.normalized
  let slots := (Fintype.equivFin (I ⊕ J)).symm
  let z := WithLp.toLp 2 (Sum.elim x y ∘ slots)
  have hz : z ∈ WilsonFamily.separated _ := sep.comp slots.injective
  have c := h.characterContinuity (Sum.elim a b ∘ slots) z hz
  exact ⟨c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _),
    h.mixture (Sum.elim a b ∘ slots) z hz⟩

theorem average_remainder (h : T.Reconstructed)
    (a : I → T.Tag) (b : J → T.Tag) (D : ℕ)
    {x : I → Spacetime} {o : Spacetime} {y : J → Spacetime}
    {r M η c B : ℝ} (rp : 0 < r) (ep : 0 < η) (cp : 0 < c)
    (fit : M*r < c) (w : Within r M η x o) (cl : Clear o y c)
    (bound : ∀ s, ‖remainder T a b D x o y (some s)‖ ≤ B) :
    ‖remainder T a b D x o y none‖ ≤ B := by
  have := h.normalized
  have main := grouped_law T h a b x y (disjoint_slots rp ep cp fit w cl)
  have unit : Within 1 0 1 (fun _ : Unit => o) o := by
    exact ⟨by simp,fun i j ne => (ne (Subsingleton.elim _ _)).elim⟩
  have clear := disjoint_slots one_pos one_pos cp (by simpa using cp) unit cl
  let tag := fun j (i : T.Channel j) (_ : Unit) => (⟨j,T.actor j i⟩ : T.Tag)
  let term := fun j i s => T.coefficient a j i x o *
    T.grouped s (tag j i) (fun _ => o) b y
  have term_int (j) (i : T.Channel j) :
      Integrable (fun s => term j i (some s)) T.phaseMeasure :=
    (grouped_law T h (tag j i) b _ y clear).1.const_mul _
  have term_eq (j) (i : T.Channel j) :
      (∫ s, term j i (some s) ∂T.phaseMeasure) = term j i none := by
    unfold term
    rw [integral_const_mul,(grouped_law T h (tag j i) b _ y clear).2]
  have row (j : Fin (D+1)) : Integrable (fun s => ∑ i, term j.val i (some s)) T.phaseMeasure :=
    integrable_finsetSum _ fun i _ => term_int _ i
  have all := integrable_finsetSum Finset.univ fun j _ => row j
  have ok : Integrable (fun s => remainder T a b D x o y (some s)) T.phaseMeasure :=
    main.1.sub all
  have e : (∫ s, remainder T a b D x o y (some s) ∂T.phaseMeasure) =
      remainder T a b D x o y none := by
    unfold remainder
    change (∫ s, T.grouped (some s) a x b y -
      ∑ j : Fin (D+1), ∑ i, term j.val i (some s) ∂T.phaseMeasure) =
      T.grouped none a x b y - ∑ j : Fin (D+1), ∑ i, term j.val i none
    rw [integral_sub main.1 all,main.2,integral_finsetSum _ fun j _ => row j]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by
      rw [integral_finsetSum _ fun i _ => term_int j.val i]
      exact Finset.sum_congr rfl fun i _ => term_eq j.val i
  rw [← e]
  apply (norm_integral_le_integral_norm _).trans
  simpa using integral_mono ok.norm (integrable_const B) bound

theorem absorb (K a : ℝ) {ε : ℝ} (ep : 0 < ε) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), K*r^(a-ε/2) ≤ r^(a-ε) := by
  have t := Real.continuousAt_rpow_const 0 (ε/2)
    (.inr (half_pos ep).le)
  have h := (t.tendsto.const_mul K).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  rw [Real.zero_rpow (half_pos ep).ne',mul_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds zero_lt_one),self_mem_nhdsWithin] with r b p
  have rp : 0 < r := p
  rw [show a-ε/2=ε/2+(a-ε) by ring,Real.rpow_add rp,← mul_assoc]
  exact mul_le_of_le_one_left (Real.rpow_pos_of_pos rp _).le b.le

theorem expansion (h : T.Reconstructed) (e : PhaseEstimates T) : T.OperatorProductExpansion := by
  constructor
  · intro I inst a M η ε m ηp ep j i
    obtain ⟨K,price⟩ := e.coefficients a M η _ m ηp (half_pos ep) j i
    filter_upwards [price,absorb K ((j:ℝ)-T.weight a) ep] with r b q x o w
    exact (b x o w).trans q
  intro I J ii jj a b M η c ε m ηp cp ep D
  obtain ⟨K,price⟩ := e.phases a b M η c _ m ηp cp (half_pos ep) D
  have small : ∀ᶠ r in 𝓝[>] (0:ℝ), M*r < c := by
    have f : Continuous (fun r : ℝ => M*r) := by fun_prop
    exact (f.continuousWithinAt.tendsto).eventually
      (gt_mem_nhds (by simpa using cp : M*0 < c))
  filter_upwards [price,absorb K ((D:ℝ)+1-T.weight a) ep,small,self_mem_nhdsWithin]
    with r bnd q sm rp x o y w cl s
  have u := bnd x o y w cl
  cases s with
  | none => exact (average_remainder T h a b D rp ηp cp sm w cl u).trans q
  | some v => exact (u v).trans q

end
end Foundations.Substitutions.WilsonTick.CloverNative.Assembly
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Assembly.expansion

