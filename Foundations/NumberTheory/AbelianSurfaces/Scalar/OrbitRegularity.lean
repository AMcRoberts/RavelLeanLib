/- Ravel Project, various models
Pass the joint derivative from representatives to the compact
adelic radical orbit. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.PathRegularity
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Cusp
open Matrix Betti NumberField Filter Topology
open scoped Matrix.Norms.Elementwise Classical
noncomputable section

variable {F : Type} [Field F] [NumberField F] {K : Subgroup (FinitePart F)}
    (f : analyticSections K) (op : IsOpen (K : Set (FinitePart F)))
    (v : InfinitePlace F) (k : ℝ → Arch F)
    (add : ∀ t s, k (t+s) = k t * k s)
    (away : ∀ w, w ≠ v → ∀ t, atPlace (infiniteRead w) (k t) = 1)
    (fix : ∀ t, normMultiplier F (k t) = 1)
    (T : Four ℂ)
    (jet : ∀ l a, HasDerivAt (fun t => movingFrame (l * k t * a) v) (velocity v l a T) 0)

include op add away fix jet in
theorem regular_family {X : Type} [TopologicalSpace X] (l : X → Arch F) (cl : Continuous l)
    (a : Arch F) (b : X → FinitePart F) (cb : Continuous b) :
    Continuous (fun z : ℝ × X => deriv (fun t => framedAt f (l z.2) a (b z.2) (k t)) z.1) ∧
    ∀ s x, DifferentiableAt ℝ (fun t => framedAt f (l x) a (b x) (k t)) s := by
  have flow := clock_frames v k add away T jet
  have p : Continuous (fun t => movingFrame (k t * a)) := by
    apply continuous_iff_continuousAt.mpr
    intro s
    have h := (flow 1 a s).continuousAt
    simp only [one_mul] at h
    exact h
  have q (w : InfinitePlace F) :
      Continuous (fun z : ℝ × X => atPlace (infiniteRead w) (l z.2)) := by
    apply continuous_matrix
    intro i j
    apply (Discrete.read_cont w).comp
    change Continuous (fun z : ℝ × X => (l z.2).val.1.val i j)
    fun_prop
  have pm : Continuous (fun z : ℝ × X => movingFrame (l z.2 * k z.1 * a)) := by
    apply continuous_pi
    intro w
    have e := (q w).matrix_mul ((continuous_apply w).comp (p.comp continuous_fst))
    simp only [movingFrame,atPlace_mul,Function.comp_def,Matrix.mul_assoc] at e ⊢
    exact e
  have wm : Continuous (fun z : ℝ × X => (Pi.single v
      (velocity v (l z.2) (k z.1 * a) T) : Frames F)) := by
    apply continuous_pi
    intro w
    by_cases hw : w = v
    · subst w
      simp only [Pi.single_eq_same]
      exact ((q v).matrix_mul continuous_const).matrix_mul
        ((continuous_apply v).comp (p.comp continuous_fst))
    · simp only [Pi.single_eq_of_ne hw]; exact continuous_const
  have const (t : ℝ) (x : X) : normMultiplier F (l x*k t*a) = normMultiplier F (l x*a) := by
    rw [map_mul,map_mul,fix,mul_one,map_mul]
  refine ⟨vary_section f op (fun t x => l x*k t*a) b cb _
    (Discrete.multiplier_cont.comp (cl.mul continuous_const)) const _ pm wm
    (fun t x => flow (l x) a t),?_⟩
  intro s x
  obtain ⟨D,hD⟩ := section_differential f (l x*k s*a) (b x)
  exact (hD (fun t => l x*k t*a) _ s rfl
    (Eventually.of_forall fun t => (const t x).trans (const s x).symm)
    (flow (l x) a s)).differentiableAt

def slope (r : Parabolic) (φ : Ambient F → ℂ) (path : ℝ → Global F)
    (t : ℝ) (x : Orbit F r) := deriv (fun s => sample r φ (path s) x) t

theorem orbit_quotient (r : Parabolic) :
    IsQuotientMap (Prod.map (id : ℝ → ℝ)
      (QuotientGroup.mk : radical F r → Orbit F r)) :=
  ((Homeomorph.refl ℝ).isOpenMap.prodMap QuotientGroup.isOpenMap_coe).isQuotientMap
    (continuous_id.prodMap QuotientGroup.continuous_mk)
    (Function.Surjective.prodMap Function.surjective_id QuotientGroup.mk_surjective)

set_option maxHeartbeats 650000 in
include op add away fix jet in
theorem orbit_regular (r : Parabolic) (φ : Ambient F → ℂ)
    (η : Global F →* ℂ) (cη : Continuous η) (triv : ∀ t, η (k t,1) = 1)
    (lift : ∀ y : Global F, φ (QuotientGroup.mk y) = adelic K f.val y⁻¹ / η y⁻¹)
    (g : Global F) (path : ℝ → Global F) (law : ∀ t, (path t)⁻¹ = (k t,1)*g⁻¹) :
    Continuous (Function.uncurry (slope r φ path)) ∧
    ∀ s x, HasDerivAt (fun t => sample r φ (path t) x) (slope r φ path s x) s := by
  let L (x : radical F r) := (x.val⁻¹).1
  let b (x : radical F r) := (x.val⁻¹ * g⁻¹).2
  let R (x : radical F r) := η (x.val⁻¹ * g⁻¹)
  let h (x : radical F r) (t : ℝ) := framedAt f (L x) (g⁻¹).1 (b x) (k t)
  have cx : Continuous (fun x : radical F r => x.val⁻¹ * g⁻¹) := continuous_subtype_val.inv.mul continuous_const
  have cL : Continuous L := continuous_subtype_val.inv.fst
  have cb : Continuous b := cx.snd
  have cR : Continuous R := cη.comp cx
  obtain ⟨cd,df⟩ := regular_family f op v k add away fix T jet L cL (g⁻¹).1 b cb
  have eq (x : radical F r) (t : ℝ) :
      sample r φ (path t) (QuotientGroup.mk x) = h x t / R x := by
    change φ (QuotientGroup.mk (path t*x.val)) = _
    rw [lift,_root_.mul_inv_rev,law,← mul_assoc]
    have e : η (x.val⁻¹ * (k t,1) * g⁻¹) = R x := by
      unfold R; rw [map_mul,map_mul,triv,mul_one,map_mul]
    rw [e]
    unfold h framedAt L b
    have e1 : x.val⁻¹ * (k t,1) * g⁻¹ = ((x.val⁻¹).1 * k t * (g⁻¹).1,(x.val⁻¹ * g⁻¹).2) := Prod.ext rfl (by simp)
    rw [e1]
  have der (x : radical F r) (s : ℝ) :
      HasDerivAt (fun t => sample r φ (path t) (QuotientGroup.mk x))
        (deriv (h x) s / R x) s := by
    simp_rw [eq x]
    exact (df s x).hasDerivAt.div_const _
  constructor
  · apply (orbit_quotient (F := F) r).continuous_iff.mpr
    have e : Function.uncurry (slope r φ path) ∘ Prod.map id QuotientGroup.mk =
        (fun z : ℝ × radical F r => deriv (h z.2) z.1 / R z.2) :=
      funext fun z => (der z.2 z.1).deriv
    rw [e]
    exact cd.div (cR.comp continuous_snd) (fun z => ((Group.isUnit _).map η).ne_zero)
  · intro s x
    induction x using QuotientGroup.induction_on with
    | _ y => exact (der y s).differentiableAt.hasDerivAt
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Cusp
