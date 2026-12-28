import Foundations.Substitutions.WilsonTick.RavelBlockHaar
import Mathlib.Probability.ProductMeasure
import research.CausalCylinderSlotSymmetry
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.SpecificCodomains.Pi
namespace NativePisotInterface.Singular.Past.Wilson.Orbit.Cells
open MeasureTheory Filter Topology YangMills Foundations.Substitutions.WilsonTick
open CloverNative Bands Bands.Wordwise CloverNative.Assembly
open Waiting.ReturnPair.HistorySlots (slotSmear smear_exact slotMoment)
open scoped Classical
noncomputable section

private theorem sample {Ω I : Type} [TopologicalSpace Ω] [CompactSpace Ω]
    [MeasurableSpace Ω] [OpensMeasurableSpace Ω] [Fintype I]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (f : Ω → I → ℂ) (hf : Continuous f) :
    ∃ n : ℕ, ∃ w : stdSimplex ℝ (Fin n), ∃ u : Fin n → Ω,
      ∀ i, (∫ U, f U i ∂μ) = ∑ j, (w.val j : ℂ) * f (u j) i := by
  let D := Module.finrank ℝ (I → ℂ) + 1
  let P (k : Fin (D+1)) (a : stdSimplex ℝ (Fin k.val) × (Fin k.val → Ω)) :=
    ∑ j, a.1.val j • f (a.2 j)
  have eq : convexHull ℝ (Set.range f) = ⋃ k, Set.range (P k) := by
    ext y
    constructor
    · intro hy
      obtain ⟨ι,inst,z,w,hz,ind,pos,one,total⟩ := eq_pos_convex_span_of_mem_convexHull hy
      have bound : Fintype.card ι ≤ D :=
        ind.card_le_finrank_succ.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)
      let k : Fin (D+1) := ⟨Fintype.card ι,Nat.lt_succ_of_le bound⟩
      let e : Fin k.val ≃ ι := (Fintype.equivFin ι).symm
      choose u hit using fun i => hz (Set.mem_range_self (f := z) i)
      let b : stdSimplex ℝ (Fin k.val) :=
        ⟨w ∘ e,fun j => (pos _).le,(Equiv.sum_comp e w).trans one⟩
      refine Set.mem_iUnion.mpr ⟨k,⟨(b,u ∘ e),?_⟩⟩
      change (∑ j, w (e j) • f (u (e j))) = y
      simp_rw [hit]
      exact (Equiv.sum_comp e (fun i => w i • z i)).trans total
    · intro hy
      obtain ⟨k,a,rfl⟩ := Set.mem_iUnion.mp hy
      exact mem_convexHull_of_exists_fintype a.1.val (f ∘ a.2)
        a.1.property.1 a.1.property.2 (fun j => Set.mem_range_self _) rfl
  have closed : IsClosed (convexHull ℝ (Set.range f)) := by
    rw [eq]
    apply isClosed_iUnion_of_finite
    intro k
    have c : Continuous (P k) := continuous_finsetSum _ fun j _ =>
      ((continuous_apply j).comp (continuous_subtype_val.comp continuous_fst)).smul
        (hf.comp ((continuous_apply j).comp continuous_snd))
    exact (isCompact_range c).isClosed
  have hi : Integrable f μ := hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have mem := (convex_convexHull ℝ (Set.range f)).integral_mem closed
    (Eventually.of_forall fun x => subset_convexHull ℝ _ (Set.mem_range_self (f := f) x)) hi
  rw [eq] at mem
  obtain ⟨k,a,h⟩ := Set.mem_iUnion.mp mem
  refine ⟨k.val,a.1,a.2,fun i => ?_⟩
  have ci (j : I) : Integrable (fun U => f U j) μ :=
    ((continuous_apply j).comp hf).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [← eval_integral (f := f) ci i,← h]
  simp [P,Finset.sum_apply,Complex.real_smul]
#print axioms sample

variable {s : ℝ}
open Waiting.ReturnPair.HistorySlots (moment_exact)

namespace Refinement

abbrev Address := (Axis → ℚ) × Axis
abbrev Field (g : GaugeGroup) := Address → g.image
variable (g : GaugeGroup) (s : ℝ) (N p : ℕ)
local notation "L" => ravelLattice g s N p
local notation "W" => ravelWilsonFamily g s

def addr (e : Site L × Axis) : Address :=
  (fun a => ((e.1 a).valMinAbs : ℚ) / ((N:ℚ)+2), e.2)

theorem unique : Function.Injective (addr g s N p) := by
  intro u v h
  refine Prod.ext (funext fun a => ZMod.injective_valMinAbs ?_) (congrArg (fun x : Address => x.2) h)
  have same := congrFun (congrArg Prod.fst h) a
  simp only [addr] at same
  exact Int.cast_injective (α := ℚ) ((div_left_inj' (by positivity : (N:ℚ)+2 ≠ 0)).mp same)

def restrict (V : Field g) : Configuration g L := V ∘ addr g s N p

theorem restrict_cont : Continuous (restrict g s N p) :=
  continuous_pi fun _ => continuous_apply _

def prior := Measure.infinitePi (fun _ : Address => (W).haar)

instance prior_prob : IsProbabilityMeasure (prior g s) := by
  let : IsProbabilityMeasure (W).haar := (W).probability
  unfold prior
  infer_instance

theorem marginal : MeasurePreserving (restrict g s N p) (prior g s)
    (Measure.pi fun _ : Site L × Axis => (W).haar) := by
  let : IsProbabilityMeasure (W).haar := (W).probability
  let I := Finset.univ.image (addr g s N p)
  let f : Site L × Axis → I := fun i =>
    ⟨addr g s N p i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
  have hf : Function.Injective f := fun _ _ h => unique g s N p (congrArg Subtype.val h)
  have mp : MeasurePreserving I.restrict (prior g s) (Measure.pi fun _ : I => (W).haar) :=
    ⟨measurable_pi_lambda _ fun i => measurable_pi_apply i.val,Measure.infinitePi_map_restrict (fun _ : Address => (W).haar)⟩
  exact (pi_comp_injective (W).haar hf).comp mp

def density (V : Field g) : ℝ :=
  Real.exp (-(W).beta N p * wilsonEnergy (restrict g s N p V)) /
    wilsonPartition L ((W).beta N p) (W).haar

theorem density_pos (V : Field g) : 0 < density g s N p V := by
  let : IsProbabilityMeasure (W).haar := (W).probability
  exact div_pos (Real.exp_pos _) (wilsonPartition_pos _ _ _)

theorem density_cont : Continuous (density g s N p) :=
  (Real.continuous_exp.comp (continuous_const.mul
    (wilsonEnergy_continuous.comp (restrict_cont g s N p)))).div_const _

theorem pull (F : Configuration g L → ℂ) (hf : Continuous F) :
    (∫ U, F U ∂nativeLaw g s N p) =
    ∫ V, (density g s N p V : ℂ) * F (restrict g s N p V) ∂prior g s := by
  let : IsProbabilityMeasure (W).haar := (W).probability
  refine (integral_wilsonLaw_complex L ((W).beta N p) (W).haar F).trans ?_
  rw [← (marginal g s N p).map_eq]
  exact integral_map (restrict_cont g s N p).measurable.aemeasurable
    ((Complex.continuous_ofReal.comp ((Real.continuous_exp.comp
      (continuous_const.mul wilsonEnergy_continuous)).div_const _)).mul hf).aestronglyMeasurable

#print axioms pull

def step (M q : ℕ) (V : Field g) := density g s M q V / density g s N p V

theorem carry (M q : ℕ) (V : Field g) :
    density g s N p V * step g s N p M q V = density g s M q V :=
  mul_div_cancel₀ _ (density_pos g s N p V).ne'

theorem compose (M q R r : ℕ) (V : Field g) :
    step g s N p M q V * step g s M q R r V = step g s N p R r V := by
  apply mul_left_cancel₀ (density_pos g s N p V).ne'
  rw [← mul_assoc,carry,carry,carry]

variable {K : Type} [Fintype K] (m o : K → ℕ)

theorem together (I : K → Type) [∀ k, Fintype (I k)]
    (F : ∀ k, Configuration g (ravelLattice g s (m k) (o k)) → I k → ℂ)
    (cont : ∀ k, Continuous (F k)) :
    ∃ n : ℕ, ∃ w : stdSimplex ℝ (Fin n), ∃ V : Fin n → Field g,
      ∀ k, let a := fun j => w.val j * density g s (m k) (o k) (V j)
           (∑ j, a j) = 1 ∧
           ∀ i, (∫ U, F k U i ∂nativeLaw g s (m k) (o k)) =
             ∑ j, (a j : ℂ) * F k (restrict g s (m k) (o k) (V j)) i := by
  let H (k : K) (i : Option (I k)) (U : Configuration g (ravelLattice g s (m k) (o k))) :=
    i.elim (1 : ℂ) (F k U)
  have hc (k : K) (i : Option (I k)) : Continuous (H k i) := by
    cases i with
    | none => exact continuous_const
    | some i => exact (continuous_apply i).comp (cont k)
  let G (V : Field g) (a : Σ k, Option (I k)) :=
    (density g s (m a.1) (o a.1) V : ℂ) * H a.1 a.2 (restrict g s (m a.1) (o a.1) V)
  have cg : Continuous G := continuous_pi fun a =>
    (Complex.continuous_ofReal.comp (density_cont g s _ _)).mul
      ((hc a.1 a.2).comp (restrict_cont g s _ _))
  obtain ⟨n,w,V,h⟩ := sample (prior g s) G cg
  refine ⟨n,w,V,?_⟩
  intro k a
  have exactH (i : Option (I k)) :
      (∫ U, H k i U ∂nativeLaw g s (m k) (o k)) =
        ∑ j, (a j : ℂ) * H k i (restrict g s (m k) (o k) (V j)) := by
    refine (pull g s _ _ _ (hc k i)).trans ((h ⟨k,i⟩).trans ?_)
    simp only [a,G,Complex.ofReal_mul,mul_assoc]
  refine ⟨?_,fun i => exactH (some i)⟩
  have mass := exactH none
  simp [H] at mass
  exact_mod_cast mass.symm
#print axioms together

end Refinement

theorem joint_population (g : GaugeGroup) (hs : 0 < s) (D : ℕ) {K : Type} [Fintype K]
    (m o : K → ℕ) :
    ∃ n : ℕ, ∃ w : stdSimplex ℝ (Fin n), ∃ V : Fin n → Refinement.Field g,
      ∀ k, let N := m k
           let p := o k
           let U := fun j => Refinement.restrict g s N p (V j)
           let a := fun j => w.val j * Refinement.density g s N p (V j)
           (∑ j, a j) = 1 ∧
           (∀ l j, a j * Refinement.step g s N p (m l) (o l) (V j) =
             w.val j * Refinement.density g s (m l) (o l) (V j)) ∧
           sliceMean (nativeLaw g s N p) = (∑ j, a j * cloverEnergy 0 (U j)) ∧
           ∀ d ≤ D, ∀ J : Type, ∀ inst : Fintype J, ∀ e : J ≃ Fin d, ∀ v : Fin d → Token,
           ∀ z : J → Site (ravelLattice g s N p),
             @slotMoment g (lattice g s) N p d J inst e v z =
               ∑ b, (a b : ℂ) * ∏ j, (lattice g s).insertion N p (v (e j)) (z j) (U b) := by

  let I (N p : ℕ) := Σ k : Fin (D+1), Letters k.val × (Fin k.val → Site (ravelLattice g s N p))
  let C := family g s
  let F (N p : ℕ) (U : Configuration g (ravelLattice g s N p)) (a : I N p) :=
    ∏ j, C.insertion N p (basis (a.2.1 j)) (a.2.2 j) U
  let G (N p : ℕ) (V : Configuration g (ravelLattice g s N p)) : Option (I N p) → ℂ
    | none => (cloverEnergy 0 V : ℂ)
    | some a => F N p V a
  have cg (N p : ℕ) : Continuous (G N p) := by
    apply continuous_pi
    rintro (_|a)
    · exact Complex.continuous_ofReal.comp (clover_cont _)
    exact continuous_finsetProd _ fun j _ =>
      (regular g hs).continuous N p (basis (a.2.1 j)) (a.2.2 j)
  obtain ⟨n,w,V,H⟩ := Refinement.together g s m o (fun k => Option (I (m k) (o k)))
    (fun k => G (m k) (o k)) (fun k => cg _ _)
  refine ⟨n,w,V,?_⟩
  intro idx N p U a
  obtain ⟨mass,h⟩ := H idx
  refine ⟨mass,fun l j => ?_,?_,?_⟩
  · exact (mul_assoc _ _ _).trans (congrArg (w.val j * ·) (Refinement.carry g s N p (m l) (o l) (V j)))
  · have avg := h none
    simp only [G,integral_complex_ofReal,native_mean] at avg
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum]
    simp only [Complex.ofReal_mul]
    exact avg
  intro d hd J inst e v z
  let x := z ∘ e.symm
  let k : Fin (D+1) := ⟨d,Nat.lt_succ_of_le hd⟩
  let B (a : Letters d) (b : Fin n) := ∏ i, C.insertion N p (basis (a i)) (x i) (U b)
  have basisEq (letter : Letters d) :
      C.finiteMoment N p (basis ∘ letter) x = ∑ b, (a b : ℂ) * B letter b := h (some ⟨k,letter,x⟩)
  have product (b : Fin n) :
      (∏ j, (lattice g s).insertion N p (v (e j)) (z j) (U b)) =
      ∑ a, Bands.weight (center ∘ v) a * B a b := by
    calc
      _ = ∏ i, C.insertion N p (center (v i)) (x i) (U b) := by
        refine Fintype.prod_equiv e _ _ fun j => ?_
        simp only [x,Function.comp_apply,Equiv.symm_apply_apply]
        rfl
      _ = ∏ i, ∑ l, coeff (center (v i)) l * C.insertion N p (basis l) (x i) (U b) :=
        Finset.prod_congr rfl fun i _ => Bands.expand s N p _ _ _
      _ = _ := by
        rw [Fintype.prod_sum]
        exact Finset.sum_congr rfl fun a _ => Finset.prod_mul_distrib
  refine (moment_exact (lattice g s) N p e v z).trans ?_
  change C.finiteMoment N p (center ∘ v) x = _
  refine (Bands.expand_moment (g := g) hs N p (center ∘ v) x).trans ?_
  change (∑ a, Bands.weight (center ∘ v) a * C.finiteMoment N p (basis ∘ a) x) = _
  simp_rw [basisEq,product,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

#print axioms joint_population

/-- One weighted population for every word of length at most D, before choosing
the letters, positions, slot order or test. -/
theorem common_population (g : GaugeGroup) (hs : 0 < s) (N p D : ℕ) :
    ∃ n : ℕ, ∃ w : stdSimplex ℝ (Fin n), ∃ U : Fin n → Configuration g (ravelLattice g s N p),
      sliceMean (nativeLaw g s N p) = (∑ j, w.val j * cloverEnergy 0 (U j)) ∧
      ∀ d ≤ D, ∀ J : Type, ∀ inst : Fintype J, ∀ e : J ≃ Fin d, ∀ v : Fin d → Token,
      ∀ z : J → Site (ravelLattice g s N p),
        @slotMoment g (lattice g s) N p d J inst e v z =
          ∑ b, (w.val b : ℂ) * ∏ j, (lattice g s).insertion N p (v (e j)) (z j) (U b) := by
  obtain ⟨n,w,V,H⟩ := joint_population g hs D (fun _ : Unit => N) (fun _ => p)
  obtain ⟨mass,_,avg,h⟩ := H ()
  exact ⟨n,⟨fun j => w.val j * Refinement.density g s N p (V j),
    fun j => mul_nonneg (w.property.1 j) (Refinement.density_pos g s N p (V j)).le,mass⟩,
    fun j => Refinement.restrict g s N p (V j),avg,h⟩

#print axioms common_population

def value (g : GaugeGroup) (s : ℝ) (N p : ℕ) (μ : ℝ) (v : Token)
    (x : Site (ravelLattice g s N p)) (V : Configuration g (ravelLattice g s N p)) :=
  (∑ dir, facePart v dir * plaqTrace dir x V) +
    scalarPart g s N p v * ((cloverEnergy x V - μ : ℝ) : ℂ)

private theorem value_exact (g : GaugeGroup) (s : ℝ) (N p : ℕ) (v : Token)
    (x : Site (ravelLattice g s N p)) (V : Configuration g (ravelLattice g s N p)) :
    (lattice g s).insertion N p v x V =
      value g s N p (sliceMean (nativeLaw g s N p)) v x V := by
  rw [insertion_exact,Fintype.sum_sum_type]
  simp only [component,← Finset.mul_sum,← Complex.ofReal_sum,
    Wilson.centered (nativeLaw g s N p) x (native_mean g s N p x) V,
    Complex.ofReal_mul,Complex.ofReal_ofNat,value]
  ring

theorem symmetric_levels (g : GaugeGroup) (hs : 0 < s) (D : ℕ) {K : Type} [Fintype K]
    (m o : K → ℕ) :
    ∃ n : ℕ, ∃ w : stdSimplex ℝ (Fin n), ∃ V : Fin n → Refinement.Field g,
      ∀ k, let N := m k
           let p := o k
           let U := fun j => Refinement.restrict g s N p (V j)
           let a := fun j => w.val j * Refinement.density g s N p (V j)
           (∑ j, a j) = 1 ∧
           (∀ l j, a j * Refinement.step g s N p (m l) (o l) (V j) =
             w.val j * Refinement.density g s (m l) (o l) (V j)) ∧
           (let μ := ∑ b, a b * cloverEnergy 0 (U b)
            ∀ d ≤ D, ∀ J : Type, ∀ _inst : Fintype J, ∀ e : J ≃ Fin d, ∀ v : Fin d → Token,
            ∀ t : WilsonFamily.SeparatedTest d,
              (lattice g s).smear N p v t = ((lattice g s).mesh N : ℂ)^(4*d) *
                ∑ z : J → Site (ravelLattice g s N p), average e v g s N p t z *
                  ∑ b, (a b : ℂ) * ∏ j, value g s N p μ (v (e j)) (z j) (U b)) := by
  obtain ⟨n,w,V,H⟩ := joint_population g hs D m o
  refine ⟨n,w,V,?_⟩
  intro k N p U a
  obtain ⟨mass,step,mean,mom⟩ := H k
  refine ⟨mass,step,?_⟩
  intro μ d hd J inst e v t
  refine (unrestricted e v g s N p t).symm.trans ?_
  apply congrArg (_ * ·)
  refine Finset.sum_congr rfl fun z _ => congrArg (average e v g s N p t z * ·) ?_
  refine (mom d hd J inst e v z).trans ?_
  refine Finset.sum_congr rfl fun b _ => congrArg ((a b : ℂ) * ·) (Finset.prod_congr rfl fun j _ => ?_)
  exact (value_exact g s N p _ _ _).trans (congrArg (fun m => value g s N p m (v (e j)) (z j) (U b)) mean)


#print axioms symmetric_levels
#print axioms Refinement.compose

theorem symmetric_value (g : GaugeGroup) (hs : 0 < s) (N p D : ℕ) :
    ∃ n : ℕ, ∃ w : stdSimplex ℝ (Fin n), ∃ U : Fin n → Configuration g (ravelLattice g s N p),
      let μ := ∑ b, w.val b * cloverEnergy 0 (U b)
      ∀ d ≤ D, ∀ J : Type, ∀ _inst : Fintype J, ∀ e : J ≃ Fin d, ∀ v : Fin d → Token,
      ∀ t : WilsonFamily.SeparatedTest d,
        (lattice g s).smear N p v t = ((lattice g s).mesh N : ℂ)^(4*d) *
          ∑ z : J → Site (ravelLattice g s N p), average e v g s N p t z *
            ∑ b, (w.val b : ℂ) * ∏ j, value g s N p μ (v (e j)) (z j) (U b) := by
  obtain ⟨n,w,V,H⟩ := symmetric_levels g hs D (fun _ : Unit => N) (fun _ => p)
  obtain ⟨mass,_,ans⟩ := H ()
  exact ⟨n,⟨fun j => w.val j * Refinement.density g s N p (V j),
    fun j => mul_nonneg (w.property.1 j) (Refinement.density_pos g s N p (V j)).le,mass⟩,
    fun j => Refinement.restrict g s N p (V j),ans⟩

open PisotSpec PisotSpec.Subst PisotSpec.IntrinsicTiling
open Waiting.ReturnPair.HistorySlots (partner partner_at indexSlots same_width)

private theorem paired_aux {d : ℕ} {J K : Type} [Fintype J] [Fintype K]
    (l : J ≃ Fin d) (r : K ≃ Fin d) (f : J ≃ K) (link : ∀ j, r (f j) = l j)
    (g : GaugeGroup) (s : ℝ) (N p : ℕ) (labels : Fin d → Token) (t : WilsonFamily.SeparatedTest d)
    (z : J → Site (ravelLattice g s N p)) (μ : ℝ) (V : Configuration g (ravelLattice g s N p)) :
    let y := z ∘ f.symm
    average l labels g s N p t z * (∏ j, value g s N p μ (labels (l j)) (z j) V) =
      average r labels g s N p t y * (∏ j, value g s N p μ (labels (r j)) (y j) V) := by
  intro y
  have back (j) : l (f.symm j) = r j := by rw [← link,Equiv.apply_symm_apply]
  let a : Orders l labels → Orders r labels := fun π =>
    ⟨(f.symm.trans π.val).trans f,fun j => by
      simp only [Equiv.trans_apply,link,π.property,back]⟩
  let b : Orders r labels → Orders l labels := fun π =>
    ⟨(f.trans π.val).trans f.symm,fun j => by
      simp only [Equiv.trans_apply,back,π.property,link]⟩
  let E : Orders l labels ≃ Orders r labels :=
    ⟨a,b,fun π => Subtype.ext (Equiv.ext fun j => by simp [a,b]),
      fun π => Subtype.ext (Equiv.ext fun j => by simp [a,b])⟩
  apply congrArg₂ (· * ·)
  · unfold average
    refine congrArg₂ (fun x y : ℂ => x / y) ?_ (congrArg (Nat.cast : ℕ → ℂ) (Fintype.card_congr E))
    refine Fintype.sum_equiv E _ _ fun π => ?_
    have idx (i) : f.symm (r.symm i) = l.symm i :=
      l.injective (by rw [back,Equiv.apply_symm_apply,Equiv.apply_symm_apply])
    unfold reading
    apply congrArg t
    apply congrArg (WithLp.toLp 2)
    funext i
    change (lattice g s).place N p (z (π.val (l.symm i))) =
      (lattice g s).place N p (z (f.symm (f (π.val (f.symm (r.symm i))))))
    rw [Equiv.symm_apply_apply,idx]
  · refine Fintype.prod_equiv f _ _ fun j => ?_
    have yz : y (f j) = z j := congrArg z (f.symm_apply_apply j)
    rw [link,yz]

theorem paired_value {n d : ℕ} (σ : Subst n) {u v : List (Fin n)} (eq : ab u = ab v)
    (len : (u.flatMap σ.img).length = d) (g : GaugeGroup) (s : ℝ) (N p : ℕ)
    (labels : Fin d → Token) (t : WilsonFamily.SeparatedTest d)
    (z : Slot σ u → Site (ravelLattice g s N p)) (μ : ℝ) (V : Configuration g (ravelLattice g s N p)) :
    let l := indexSlots σ u len
    let r := indexSlots σ v ((same_width σ eq).symm.trans len)
    let y := z ∘ (partner σ eq).symm
    average l labels g s N p t z * (∏ j, value g s N p μ (labels (l j)) (z j) V) =
      average r labels g s N p t y * (∏ j, value g s N p μ (labels (r j)) (y j) V) := by
  intro l r y
  let f := partner σ eq
  have link (j) : r (f j) = l j := Fin.ext (partner_at σ eq j).symm
  exact paired_aux l r f link g s N p labels t z μ V

#print axioms symmetric_value
#print axioms paired_value


namespace Refinement

variable (g : GaugeGroup) {N p d : ℕ} {J : Type} [Fintype J]

/-- Symmetric reading of a single configuration before any integration. -/
def tested (s : ℝ) (N p : ℕ) (e : J ≃ Fin d) (v : Fin d → Token)
    (t : WilsonFamily.SeparatedTest d) (U : Configuration g (ravelLattice g s N p)) :=
  ((lattice g s).mesh N : ℂ)^(4*d) *
    ∑ z : J → Site (ravelLattice g s N p), average e v g s N p t z *
      ∏ j, (lattice g s).insertion N p (v (e j)) (z j) U

theorem all_levels (hs : 0 < s) (M q N p : ℕ) (e : J ≃ Fin d)
    (v : Fin d → Token) (t : WilsonFamily.SeparatedTest d) :
    (lattice g s).smear N p v t =
      ∫ V, (density g s M q V : ℂ) *
        ((step g s M q N p V : ℂ) * tested g s N p e v t (restrict g s N p V)) ∂prior g s := by
  let T (z : J → Site (ravelLattice g s N p)) (U : Configuration g (ravelLattice g s N p)) :=
    ∏ j, (lattice g s).insertion N p (v (e j)) (z j) U
  have cont (z) : Continuous (T z) := continuous_finsetProd _ fun j _ =>
    (regular g hs).continuous N p (center (v (e j))) (z j)
  have ct : Continuous (tested g s N p e v t) :=
    (continuous_finsetSum _ fun z _ => (cont z).const_mul (average e v g s N p t z)).const_mul _
  have sm : (lattice g s).smear N p v t =
      ∫ U, tested g s N p e v t U ∂nativeLaw g s N p := by
    refine (unrestricted e v g s N p t).symm.trans ?_
    unfold tested
    rw [integral_const_mul,integral_finsetSum _ fun z _ =>
      ((cont z).const_mul (average e v g s N p t z)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)]
    apply congrArg (_ * ·)
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [integral_const_mul]
    rfl
  refine sm.trans ((pull g s N p _ ct).trans ?_)
  apply integral_congr_ae
  filter_upwards with V
  rw [← mul_assoc,← Complex.ofReal_mul,carry]

#print axioms all_levels
end Refinement
end
end NativePisotInterface.Singular.Past.Wilson.Orbit.Cells
