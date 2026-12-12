import Foundations.Substitutions.WilsonTick.ReturnCarrierRigidity
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Foundations.Substitutions.WilsonTick.BlockCurv

/-! Wilson loop traces separate continuous linear distinctions on
the physical gauge quotient. Products of traces reduce to linear
combinations of actual based Wilson traces. -/

namespace Foundations.Substitutions.WilsonTick

open YM YM.Lattice YM.Wilson YM.Next.Foundations Topology
open SU2 Bridge Orient
open scoped Quaternion

noncomputable section

variable {n : Side}

private theorem gauge_mul (s t : Site n → SUtwo.El) (U : Config SUtwo n) :
    Lattice.gauge s (Lattice.gauge t U) = Lattice.gauge (s*t) U := by
  funext e
  simp [Lattice.gauge, mul_assoc]

private theorem gauge_unit (U : Config SUtwo n) : Lattice.gauge 1 U = U := by
  funext e
  simp [Lattice.gauge]

def wilsonGaugeSetoid (n : Side) : Setoid (Config SUtwo n) where
  r U V := ∃ g : Site n → SUtwo.El, Lattice.gauge g U = V
  iseqv := by
    refine ⟨fun U => ⟨1,gauge_unit U⟩,?_,?_⟩
    · rintro U V ⟨s,rfl⟩
      exact ⟨s⁻¹,by rw [gauge_mul,inv_mul_cancel,gauge_unit]⟩
    · rintro U V W ⟨s,rfl⟩ ⟨t,ht⟩
      exact ⟨t*s,(gauge_mul t s U).symm.trans ht⟩

abbrev WilsonGaugeOrbit (n : Side) := Quotient (wilsonGaugeSetoid n)

abbrev BasedLoop (b : Site n) := {p : Walk // stop b p = b}

private theorem halfTrace_price (u : SUtwo.El) :
    (Orient.lift u : ℍ[ℝ]).re = 1-SUtwo.price u := by
  have h := price_Φ (Orient.lift u)
  rw [Φ_lift] at h
  linarith only [h]

private theorem halfTrace_gauge (b : Site n) (p : BasedLoop b)
    (U : Config SUtwo n) (t : Site n → SUtwo.El) :
    (Orient.lift (travel (Lattice.gauge t U) b p.val) : ℍ[ℝ]).re =
      (Orient.lift (travel U b p.val) : ℍ[ℝ]).re := by
  rw [travel_gauge,p.property,lift_mul,lift_mul,lift_inv]
  let k : ℍ[ℝ] := Orient.lift (t b)
  let x : ℍ[ℝ] := Orient.lift (travel U b p.val)
  have symm (u v : ℍ[ℝ]) : (u*v).re = (v*u).re := by simp [Quaternion.re_mul]; ring
  change (k*x*star k).re = x.re
  have hk : ‖k‖ = 1 := lift_norm (t b)
  rw [← inv_unit k hk,symm (k*x),← mul_assoc,inv_mul_cancel₀ (by
    intro h
    have hn : ‖k‖ = 1 := lift_norm (t b)
    simp [h] at hn),one_mul]

/-- A genuine single-loop half-trace on the physical Wilson field. -/
def wilsonLoopTrace (b : Site n) (p : BasedLoop b) : C(WilsonGaugeOrbit n, ℝ) where
  toFun := Quotient.lift (fun U : Config SUtwo n => (Orient.lift (travel U b p.val) : ℍ[ℝ]).re)
    (by rintro U V ⟨t,rfl⟩; exact (halfTrace_gauge b p U t).symm)
  continuous_toFun := by
    apply (isQuotientMap_quotient_mk' (s := wilsonGaugeSetoid n)).continuous_iff.mpr
    exact Quaternion.continuous_re.comp
      (continuous_subtype_val.comp (lift_cont.comp (continuous_travel p.val b)))

private def appendLoop (b : Site n) (p q : BasedLoop b) : BasedLoop b :=
  ⟨p.val++q.val,by rw [stop_append,p.property,q.property]⟩

private def reverseLoop (b : Site n) (p : BasedLoop b) : BasedLoop b :=
  ⟨reverse p.val,by
    calc
      _ = stop (stop b p.val) (reverse p.val) := by rw [p.property]
      _ = b := reverse_stop _ _⟩

private theorem trace_product (b : Site n) (p q : BasedLoop b) :
    wilsonLoopTrace b p * wilsonLoopTrace b q =
      (1/2 : ℝ) • (wilsonLoopTrace b (appendLoop b p q) +
        wilsonLoopTrace b (appendLoop b p (reverseLoop b q))) := by
  ext z
  induction z using Quotient.inductionOn with
  | _ U =>
    change (Orient.lift (travel U b p.val) : ℍ[ℝ]).re *
      (Orient.lift (travel U b q.val) : ℍ[ℝ]).re =
      (1/2 : ℝ) * ((Orient.lift (travel U b (p.val++q.val)) : ℍ[ℝ]).re +
        (Orient.lift (travel U b (p.val++reverse q.val)) : ℍ[ℝ]).re)
    have rev := travel_reverse q.val U b
    rw [q.property] at rev
    rw [travel_append,travel_append,p.property,rev,lift_mul,lift_mul,lift_inv]
    simp [Quaternion.re_mul]
    ring

private def loopSpan (b : Site n) : Submodule ℝ C(WilsonGaugeOrbit n, ℝ) :=
  Submodule.span ℝ (Set.range (wilsonLoopTrace b))

private theorem trace_mem_span (b : Site n) (p : BasedLoop b) :
    wilsonLoopTrace b p ∈ loopSpan b := Submodule.subset_span ⟨p,rfl⟩

private theorem loopSpan_one (b : Site n) : (1 : C(WilsonGaugeOrbit n,ℝ)) ∈ loopSpan b := by
  have eq : wilsonLoopTrace b ⟨[],rfl⟩ = 1 := by
    ext q
    induction q using Quotient.inductionOn with
    | _ U =>
      change (Orient.lift (1 : SUtwo.El) : ℍ[ℝ]).re = 1
      let q : ℍ[ℝ] := Orient.lift (1 : SUtwo.El)
      have hz : q ≠ 0 := by
        intro h
        have hnorm : ‖q‖ = 1 := lift_norm (1 : SUtwo.El)
        simp [h] at hnorm
      have h := lift_mul (1 : SUtwo.El) (1 : SUtwo.El)
      rw [mul_one] at h
      have one : q = 1 := mul_left_cancel₀ hz (h.symm.trans (mul_one q).symm)
      change q.re = 1
      rw [one,Quaternion.re_one]
  rw [← eq]
  exact trace_mem_span b _

private theorem loopSpan_mul (b : Site n) {f g : C(WilsonGaugeOrbit n, ℝ)}
    (hf : f ∈ loopSpan b) (hg : g ∈ loopSpan b) : f*g ∈ loopSpan b := by
  refine Submodule.span_induction₂ (p := fun x y _ _ => x*y ∈ loopSpan b)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ hf hg
  · rintro _ _ ⟨p,rfl⟩ ⟨q,rfl⟩
    rw [trace_product]
    exact (loopSpan b).smul_mem _ ((loopSpan b).add_mem (trace_mem_span b _) (trace_mem_span b _))
  · intro _ _
    rw [zero_mul]
    exact (loopSpan b).zero_mem
  · intro _ _
    rw [mul_zero]
    exact (loopSpan b).zero_mem
  · intro _ _ _ _ _ _ x y
    rw [add_mul]
    exact (loopSpan b).add_mem x y
  · intro _ _ _ _ _ _ x y
    rw [mul_add]
    exact (loopSpan b).add_mem x y
  · intro _ _ _ _ _ x
    rw [smul_mul_assoc]
    exact (loopSpan b).smul_mem _ x
  · intro _ _ _ _ _ x
    rw [mul_smul_comm]
    exact (loopSpan b).smul_mem _ x

private def loopAlgebra (b : Site n) : Subalgebra ℝ C(WilsonGaugeOrbit n, ℝ) where
  carrier := loopSpan b
  mul_mem' := loopSpan_mul b
  add_mem' := (loopSpan b).add_mem
  zero_mem' := (loopSpan b).zero_mem
  one_mem' := loopSpan_one b
  algebraMap_mem' r := by
    rw [Algebra.algebraMap_eq_smul_one]
    change r • (1 : C(WilsonGaugeOrbit n,ℝ)) ∈ loopSpan b
    exact (loopSpan b).smul_mem _ (loopSpan_one b)

private theorem loopAlgebra_separates (b : Site n) : (loopAlgebra b).SeparatesPoints := by
  intro x y neq
  induction x using Quotient.inductionOn with
  | _ U =>
    induction y using Quotient.inductionOn with
    | _ V =>
      by_contra! blind
      have eq (p : Walk) (hp : stop b p = b) :
          SUtwo.price (travel U b p) = SUtwo.price (travel V b p) := by
        have h := blind (wilsonLoopTrace b ⟨p,hp⟩)
          ⟨wilsonLoopTrace b ⟨p,hp⟩,trace_mem_span b _,rfl⟩
        change (Orient.lift (travel U b p) : ℍ[ℝ]).re = (Orient.lift (travel V b p) : ℍ[ℝ]).re at h
        rw [halfTrace_price,halfTrace_price] at h
        linarith only [h]
      exact neq (Quotient.sound (gauge_of_based_loop_traces U V b eq))

/-- A bounded linear carrier on the space of physical Wilson
observables is zero if every based Wilson trace is silent. The
products needed for separation already lie in the same linear span. -/
theorem wilson_trace_silent_carrier_zero (b : Site n)
    (D : C(WilsonGaugeOrbit n, ℝ) →L[ℝ] ℝ)
    (silent : ∀ p : BasedLoop b, D (wilsonLoopTrace b p) = 0) :
    D = 0 := by
  have span : loopSpan b ≤ D.ker := Submodule.span_le.mpr (by
    rintro _ ⟨p,rfl⟩
    exact silent p)
  have sub : closure (↑(loopAlgebra b) : Set C(WilsonGaugeOrbit n, ℝ)) ⊆ D.ker :=
    closure_minimal span D.isClosed_ker
  have top := ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints
    (loopAlgebra b) (loopAlgebra_separates b)
  ext f
  apply sub
  change f ∈ (loopAlgebra b).topologicalClosure
  rw [top]
  trivial

end
end Foundations.Substitutions.WilsonTick
