import research.CausalCylinderSlotProducts
namespace NativePisotInterface.Singular.Past.Wilson.Orbit
open MeasureTheory Filter Topology YangMills Foundations.Substitutions.WilsonTick
open CloverNative Bands Bands.Wordwise CloverNative.Assembly
open Waiting.ReturnPair.HistorySlots (slotSmear slotMoment smear_exact indexSlots partner partner_at)
open scoped Classical
noncomputable section
namespace Cells
variable {g : GaugeGroup} {s : ℝ} {N p d : ℕ}

abbrev Index (g : GaugeGroup) := Directions ⊕ CellIndex g

def facePart (v : Token) : Directions → ℂ :=
  match center v with
  | .inl (.inl (.plaquette w)) => w
  | _ => 0

def scalarPart (g : GaugeGroup) (s : ℝ) (N p : ℕ) (v : Token) : ℂ :=
  match center v with
  | .inl (.inr c) => c * traceNormalization g s N
  | .inr c => (factor g s N p : ℂ) * (c * traceNormalization g s N)
  | _ => 0

def component (g : GaugeGroup) (s : ℝ) (N p : ℕ) (v : Token)
    (x : Site (ravelLattice g s N p)) (U : Configuration g (ravelLattice g s N p)) : Index g → ℂ
  | .inl dir => facePart v dir * plaqTrace dir x U
  | .inr a => (scalarPart g s N p v / 2) * (squareResidual (nativeLaw g s N p) (site x a) a U : ℂ)

theorem continuous_component (v : Token) (x : Site (ravelLattice g s N p)) (a : Index g) :
    Continuous (fun U => component g s N p v x U a) := by
  cases a with
  | inl dir => exact (plaqTrace_continuous dir x).const_mul _
  | inr a =>
    have c : Continuous (fun U => squareResidual (nativeLaw g s N p) (site x a) a U) :=
      ((cellComponent_continuous _ _).pow 2).sub continuous_const
    exact (Complex.continuous_ofReal.comp c).const_mul _

theorem insertion_exact (v : Token) (x : Site (ravelLattice g s N p)) (U : Configuration g (ravelLattice g s N p)) :
    (lattice g s).insertion N p v x U = ∑ a, component g s N p v x U a := by
  rw [Fintype.sum_sum_type]
  simp only [component,← Finset.mul_sum,← Complex.ofReal_sum,
    Wilson.centered (nativeLaw g s N p) x (native_mean g s N p x) U,Complex.ofReal_mul,Complex.ofReal_ofNat]
  have e : (lattice g s).insertion N p v x U =
      (∑ dir, facePart v dir * plaqTrace dir x U) +
      scalarPart g s N p v * ((cloverEnergy x U - sliceMean (nativeLaw g s N p) : ℝ) : ℂ) := by
    rcases v with ((w|c)|c)
    · cases w with
      | plaquette w => simp [lattice,center,family,cloverFamily,criticalFamily,
          ravelTraceWilsonFamily,facePart,scalarPart]
      | trace c =>
        simp only [lattice,center,family,cloverFamily,facePart,scalarPart,Complex.ofReal_mul,mul_assoc,Pi.zero_apply,zero_mul,Finset.sum_const_zero,zero_add]; rfl
      | zeroInDegree n => simp [lattice,center,family,cloverFamily,criticalFamily,
          ravelTraceWilsonFamily,facePart,scalarPart]
    · simp only [lattice,center,family,cloverFamily,facePart,scalarPart,Complex.ofReal_mul,mul_assoc,Pi.zero_apply,zero_mul,Finset.sum_const_zero,zero_add]; rfl
    · simp only [lattice,center,family,cloverFamily,facePart,scalarPart,Complex.ofReal_mul,mul_assoc,Pi.zero_apply,zero_mul,Finset.sum_const_zero,zero_add]; rfl
  rw [e]
  ring

variable {J : Type} [Fintype J] (e : J ≃ Fin d)

def integrand (g : GaugeGroup) (s : ℝ) (N p : ℕ) (labels : Fin d → Token)
    (z : J → Site (ravelLattice g s N p)) (a : J → Index g) (U : Configuration g (ravelLattice g s N p)) :=
  ∏ j, component g s N p (labels (e j)) (z j) U (a j)

theorem indexed_moment (g : GaugeGroup) (s : ℝ) (N p : ℕ) (labels : Fin d → Token)
    (z : J → Site (ravelLattice g s N p)) :
    slotMoment (lattice g s) N p e labels z =
      ∑ a : J → Index g, ∫ U, integrand e g s N p labels z a U ∂(nativeLaw g s N p) := by
  have eq (U : Configuration g (ravelLattice g s N p)) :
      (∏ j, (lattice g s).insertion N p (labels (e j)) (z j) U) =
        ∑ a : J → Index g, integrand e g s N p labels z a U := by
    simp_rw [insertion_exact,Fintype.prod_sum,integrand]
  have int (a : J → Index g) : Integrable (integrand e g s N p labels z a) (nativeLaw g s N p) := by
    have cont : Continuous (integrand e g s N p labels z a) :=
      continuous_finsetProd _ fun _ _ => continuous_component _ _ _
    exact cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  change (∫ U, ∏ j, (lattice g s).insertion N p (labels (e j)) (z j) U ∂(nativeLaw g s N p)) = _
  simp_rw [eq]
  exact integral_finsetSum _ fun a _ => int a

#print axioms insertion_exact
#print axioms indexed_moment

def expanded (g : GaugeGroup) (s : ℝ) (N p : ℕ) (labels : Fin d → Token)
    (t : WilsonFamily.SeparatedTest d) :=
  ((lattice g s).mesh N : ℂ)^(4*d) *
    ∑ a : J → Index g, ∑ z : J → Site (ravelLattice g s N p),
      t (WithLp.toLp 2 fun i => (lattice g s).place N p (z (e.symm i))) *
      ∫ U, integrand e g s N p labels z a U ∂nativeLaw g s N p

theorem all_words (g : GaugeGroup) (s : ℝ) (N p : ℕ) (labels : Fin d → Token)
    (t : WilsonFamily.SeparatedTest d) :
    expanded e g s N p labels t = (lattice g s).smear N p labels t := by
  refine Eq.trans ?_ (smear_exact (lattice g s) N p e labels t)
  unfold expanded slotSmear
  rw [Finset.sum_comm]
  apply congrArg (_ * ·)
  refine Finset.sum_congr rfl fun z _ => ?_
  exact (Finset.mul_sum ..).symm.trans (congrArg (_ * ·) (indexed_moment e g s N p labels z).symm)

variable {n : ℕ} {u v : List (Fin n)}
open PisotSpec PisotSpec.Subst PisotSpec.IntrinsicTiling

theorem transport (σ : Subst n) (eq : ab u = ab v) (len : (u.flatMap σ.img).length = d)
    (g : GaugeGroup) (s : ℝ) (N p : ℕ) (labels : Fin d → Token)
    (z : Slot σ u → Site (ravelLattice g s N p)) (a : Slot σ u → Index g)
    (U : Configuration g (ravelLattice g s N p)) :
    integrand (indexSlots σ u len) g s N p labels z a U =
      integrand (indexSlots σ v ((Waiting.ReturnPair.HistorySlots.same_width σ eq).symm.trans len))
        g s N p labels (z ∘ (partner σ eq).symm) (a ∘ (partner σ eq).symm) U := by
  apply Fintype.prod_equiv (partner σ eq)
  intro j
  have link : indexSlots σ v ((Waiting.ReturnPair.HistorySlots.same_width σ eq).symm.trans len)
      (partner σ eq j) = indexSlots σ u len j := Fin.ext (partner_at σ eq j).symm
  rw [link,Function.comp_apply,Function.comp_apply,Equiv.symm_apply_apply]

#print axioms all_words
#print axioms transport

open Foundations.Substitutions.Evolution
open Waiting.ReturnPair Waiting.ReturnPair.HistorySlots
open UV.Recut (radius)
variable {m o : ℕ → ℕ} {hm : StrictMono m} {F : ℕ → ℝ → ℝ}
  {S : Row g s m o hm F} {A : History.Family g s} {W : Recut.Tables}
  {row base : ℕ → History.Law} {rows : Bands.Rows}
  (K : Record A W S row base rows)

theorem paired_products (x y : Fin n) (i : ℕ) (hs : 0 < s)
    (fit : radius i ≤ traceRadius) (H : ℕ) :
    ∃ u v : List (Fin n), ∃ eq : ab u = ab v,
      netSheet x y K.law i fit H = TileChains.chain u 0 - TileChains.chain v 0 ∧
      ∀ seq : List (FaceOracle.Rule n), ∀ k : ℕ,
        let τ := Ravel.CA.rule (Ravel.CA.blocks seq k)
        let d := (u.flatMap τ.img).length
        let l := indexSlots τ u (d := d) rfl
        let r := indexSlots τ v (same_width τ eq).symm
        accounted τ eq ∧
        ∀ N p, ∀ labels : Fin d → Token, ∀ t : WilsonFamily.SeparatedTest d,
          expanded l g s N p labels t = (lattice g s).smear N p labels t ∧
          expanded r g s N p labels t = (lattice g s).smear N p labels t ∧
          ∀ z a U, integrand l g s N p labels z a U =
            integrand r g s N p labels (z ∘ (partner τ eq).symm) (a ∘ (partner τ eq).symm) U := by
  obtain ⟨u,v,eq,root,levels,_⟩ := wilson_levels K x y i hs fit H
  refine ⟨u,v,eq,root,?_⟩
  intro seq k τ d l r
  refine ⟨(levels seq (fun _ => false) k).2.2.1,?_⟩
  intro N p labels t
  exact ⟨all_words l g s N p labels t,all_words r g s N p labels t,
    transport τ eq rfl g s N p labels⟩

#print axioms paired_products
end Cells
end
end NativePisotInterface.Singular.Past.Wilson.Orbit
