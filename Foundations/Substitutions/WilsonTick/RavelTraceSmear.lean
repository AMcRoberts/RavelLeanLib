import Foundations.Substitutions.WilsonTick.RavelWilsonConvergence
import Foundations.Substitutions.WilsonTick.RavelWilsonSolenoidSpectrum
import Foundations.Substitutions.WilsonTick.RavelTraceBoundary

/-!
# Smeared trace insertions at all lattice addresses

The regulator subsequence is part of the Wilson family. A change of coordinates
from pairs to displacements keeps every translated placement in the test weight.
-/

namespace Foundations.Substitutions.WilsonTick
open YangMills MeasureTheory Filter Topology

noncomputable section

variable {g : GaugeGroup}

def refineWilsonMesh (C : WilsonFamily g) (φ : ℕ → ℕ) (hφ : StrictMono φ) : WilsonFamily g :=
  { C with
    denominator := C.denominator ∘ φ
    denominatorStrict := C.denominatorStrict.comp hφ
    beta := C.beta ∘ φ
    insertion := fun N => C.insertion (φ N) }

theorem refineWilsonMesh_regular {C : WilsonFamily g} (h : WilsonRegularity C)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) : WilsonRegularity (refineWilsonMesh C φ hφ) where
  running := by
    obtain ⟨s, hs, run⟩ := h.running
    exact ⟨s, hs, fun ε hε => hφ.tendsto_atTop.eventually (run ε hε)⟩
  continuous N := h.continuous (φ N)
  invariant N := h.invariant (φ N)
  localSupport v := by
    obtain ⟨S,hS⟩ := h.localSupport v
    exact ⟨S, fun N => hS (φ N)⟩

/-- The denominator schedule may be fixed once, before the volume order. -/
theorem refineWilsonMesh_converges_iff (C : WilsonFamily g) {φ : ℕ → ℕ}
    (hφ : StrictMono φ) (order : ℕ → ℕ)
    (G : {n : ℕ} → (Fin n → C.Token) → Points n → ℂ) :
    (refineWilsonMesh C φ hφ).Converges order G ↔
      ∀ n (v : Fin n → C.Token) (t : WilsonFamily.SeparatedTest n),
        (∀ᶠ k : ℕ in atTop, C.suitable (order k) t) ∧ ∃ row : ℕ → ℂ,
          (∀ p, C.suitable p t → Tendsto (fun N => C.smear (φ N) p v t) atTop (𝓝 (row p))) ∧
          Tendsto (fun k => row (order k)) atTop (𝓝 (∫ x, t x * G v x)) := Iff.rfl

variable (g) in
def traceDisplacement (slope : ℝ) (Z : ℕ → ℝ) (N p : ℕ)
    (d : Site (ravelLattice g slope N p)) : ℝ :=
  let C := ravelWilsonFamily g slope
  Z N ^ 2 * sliceTwo (wilsonLaw g (ravelLattice g slope N p) (C.beta N p) C.haar) 0 d

theorem ravelTraceMoment_at_pair (slope : ℝ) (Z : ℕ → ℝ) (N p : ℕ)
    (x y : Site (ravelLattice g slope N p)) :
    (ravelTraceWilsonFamily g slope Z).finiteMoment N p (fun _ : Fin 2 => RavelTraceToken.trace 1)
      ![x,y] = (traceDisplacement g slope Z N p (y - x) : ℂ) := by
  let C := ravelWilsonFamily g slope
  have : IsProbabilityMeasure C.haar := C.probability
  let μ := wilsonLaw g (ravelLattice g slope N p) (C.beta N p) C.haar
  have e : sliceTwo μ x y = sliceTwo μ 0 (y - x) := by
    simpa using (sliceTwo_shift (β := C.beta N p) C.haar (0 : Site (ravelLattice g slope N p))
      (y - x) x)
  change (∫ U, ∏ i : Fin 2, (1 : ℂ) * ravelTraceInsertion slope Z N p (![x,y] i) U ∂μ) =
    ((Z N ^ 2 * sliceTwo μ 0 (y - x) : ℝ) : ℂ)
  rw [← e]
  simp only [one_mul, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  let f (U : Configuration g (ravelLattice g slope N p)) :=
    Z N ^ 2 * ((symE x U - sliceMean μ) * (symE y U - sliceMean μ))
  have prodEq (U : Configuration g (ravelLattice g slope N p)) :
      ravelTraceInsertion slope Z N p x U * ravelTraceInsertion slope Z N p y U = (f U : ℂ) := by
    simp only [f, ravelTraceInsertion, μ, C, Complex.ofReal_mul, Complex.ofReal_pow]
    ring
  simp_rw [prodEq]
  rw [integral_complex_ofReal (f := f)]
  unfold f sliceTwo
  rw [integral_const_mul]

private def pairFromDisplacement (l : ℕ+) : Site l × Site l ≃ (Fin 2 → Site l) where
  toFun z := ![z.2, z.2 + z.1]
  invFun x := (x 1 - x 0, x 0)
  left_inv := by rintro ⟨d,x⟩; simp
  right_inv x := by funext i; fin_cases i <;> simp

def traceTestWeight (C : WilsonFamily g) (N p : ℕ) (t : WilsonFamily.SeparatedTest 2)
    (d : Site (C.period p * C.denominator N)) : ℂ :=
  ∑ x : Site (C.period p * C.denominator N),
    t (WithLp.toLp 2 fun i => C.place N p (![x, x + d] i))

theorem traceTestWeight_zero (C : WilsonFamily g) (N p : ℕ) (t : WilsonFamily.SeparatedTest 2) :
    traceTestWeight C N p t 0 = 0 := by
  apply Finset.sum_eq_zero
  intro x _
  by_contra h
  have hinj := t.tsupport_subset (subset_tsupport _ h)
  exact absurd (hinj (a₁ := (0 : Fin 2)) (a₂ := 1) (by simp)) (by decide)

/-- The exact connected smear at a fixed regulator. All spatial and temporal
differences occur, and the test kills the zero-displacement contact term. -/
theorem ravelTraceSmear_eq (slope : ℝ) (Z : ℕ → ℝ) (N p : ℕ)
    (t : WilsonFamily.SeparatedTest 2) :
    (ravelTraceWilsonFamily g slope Z).smear N p (fun _ : Fin 2 => RavelTraceToken.trace 1) t =
    ((ravelWilsonFamily g slope).mesh N : ℂ) ^ 8 *
      ∑ d ∈ (Finset.univ : Finset (Site (ravelLattice g slope N p))).erase 0,
        traceTestWeight (ravelWilsonFamily g slope) N p t d *
          (traceDisplacement g slope Z N p d : ℂ) := by
  unfold WilsonFamily.smear
  let f (x : Fin 2 → Site (ravelLattice g slope N p)) :=
    t (WithLp.toLp 2 fun i => (ravelWilsonFamily g slope).place N p (x i)) *
      (ravelTraceWilsonFamily g slope Z).finiteMoment N p (fun _ : Fin 2 => RavelTraceToken.trace 1) x
  change ((ravelWilsonFamily g slope).mesh N : ℂ) ^ 8 * (∑ x, f x) = _
  rw [← (pairFromDisplacement (ravelLattice g slope N p)).sum_comp f, Fintype.sum_prod_type]
  congr 1
  have hz := Finset.add_sum_erase Finset.univ (fun d : Site (ravelLattice g slope N p) =>
    traceTestWeight (ravelWilsonFamily g slope) N p t d * (traceDisplacement g slope Z N p d : ℂ))
    (Finset.mem_univ 0)
  rw [traceTestWeight_zero, zero_mul, zero_add] at hz
  rw [hz]
  refine Finset.sum_congr rfl fun d _ => ?_
  unfold traceTestWeight
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  dsimp only [f, pairFromDisplacement, Equiv.coe_fn_mk]
  have e := ravelTraceMoment_at_pair (g := g) slope Z N p x (x + d)
  rw [add_sub_cancel_left] at e
  exact congrArg (_ * ·) e


section Relative

variable {n : ℕ} {l : ℕ+}

/-- First slot at the origin, with every other slot retaining its own index. -/
def traceOffsets (d : Fin n → Site l) : Fin (n+1) → Site l := Fin.cons 0 d

def tracePlacement (l : ℕ+) (n : ℕ) :
    (Fin n → Site l) × Site l ≃ (Fin (n+1) → Site l) where
  toFun z := fun i => traceOffsets z.1 i + z.2
  invFun x := (fun i => x i.succ - x 0, x 0)
  left_inv := by
    rintro ⟨d,x⟩
    ext i <;> simp [traceOffsets]
  right_inv x := by
    funext i
    cases i using Fin.cases <;> simp [traceOffsets]

def traceOrbitWeight (C : WilsonFamily g) (N p : ℕ)
    (t : WilsonFamily.SeparatedTest (n+1)) (d : Fin n → Site (C.period p * C.denominator N)) : ℂ :=
  ∑ x : Site (C.period p * C.denominator N),
    t (WithLp.toLp 2 fun i => C.place N p (traceOffsets d i + x))

theorem traceOrbitWeight_collision (C : WilsonFamily g) (N p : ℕ)
    (t : WilsonFamily.SeparatedTest (n+1)) (d : Fin n → Site (C.period p * C.denominator N))
    (h : ¬ Function.Injective (traceOffsets d)) : traceOrbitWeight C N p t d = 0 := by
  apply Finset.sum_eq_zero
  intro x _
  by_contra ht
  have inj := t.tsupport_subset (subset_tsupport _ ht)
  apply h
  intro i j he
  apply inj
  change C.place N p (traceOffsets d i + x) = C.place N p (traceOffsets d j + x)
  rw [he]

def relativeSmear (C : WilsonFamily g) (N p : ℕ)
    (v : Fin (n+1) → C.Token) (t : WilsonFamily.SeparatedTest (n+1)) : ℂ := by
  classical
  exact (C.mesh N : ℂ) ^ (4 * (n+1)) *
    ∑ d ∈ Finset.univ.filter (fun d : Fin n → Site (C.period p * C.denominator N) =>
      Function.Injective (traceOffsets d)),
      traceOrbitWeight C N p t d * C.finiteMoment N p v (traceOffsets d)

theorem smear_eq_relative (C : WilsonFamily g) (N p : ℕ)
    (v : Fin (n+1) → C.Token) (t : WilsonFamily.SeparatedTest (n+1))
    (shift : ∀ (y : Fin (n+1) → Site (C.period p * C.denominator N)) x,
      C.finiteMoment N p v (fun i => y i + x) = C.finiteMoment N p v y) :
    C.smear N p v t = relativeSmear C N p v t := by
  classical
  let L := C.period p * C.denominator N
  let f (y : Fin (n+1) → Site L) :=
    t (WithLp.toLp 2 fun i => C.place N p (y i)) * C.finiteMoment N p v y
  change (C.mesh N : ℂ) ^ (4 * (n+1)) * (∑ y, f y) = _
  rw [← (tracePlacement L n).sum_comp f, Fintype.sum_prod_type]
  unfold relativeSmear
  congr 1
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun d _ => ?_
  have e : (∑ x, f (tracePlacement L n (d,x))) =
      traceOrbitWeight C N p t d * C.finiteMoment N p v (traceOffsets d) := by
    unfold traceOrbitWeight
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    exact congrArg (fun z => t (WithLp.toLp 2 fun i => C.place N p (traceOffsets d i + x)) * z)
      (shift (traceOffsets d) x)
  rw [e]
  split
  · rfl
  · rename_i h
    rw [traceOrbitWeight_collision C N p t d h, zero_mul]

theorem traceMoment_shift {slope : ℝ} (hs : 0 < slope) (Z : ℕ → ℝ) (N p : ℕ)
    (v : Fin n → RavelTraceToken) (y : Fin n → Site (ravelLattice g slope N p))
    (x : Site (ravelLattice g slope N p)) :
    (ravelTraceWilsonFamily g slope Z).finiteMoment N p v (fun i => y i + x) =
      (ravelTraceWilsonFamily g slope Z).finiteMoment N p v y := by
  let C := ravelTraceWilsonFamily g slope Z
  have : IsProbabilityMeasure C.haar := C.probability
  let F (U : Configuration g (ravelLattice g slope N p)) :=
    ∏ i, C.insertion N p (v i) (y i) U
  have hF : Continuous F := continuous_finsetProd _ fun i _ =>
    (ravelTraceWilsonFamily_regular hs Z).continuous N p (v i) (y i)
  let μ := wilsonLaw g (ravelLattice g slope N p) (C.beta N p) C.haar
  have ht : (∫ U, F (shiftConf x U) ∂μ) = ∫ U, F U ∂μ := by
    rw [← integral_map (shiftConf_continuous x).measurable.aemeasurable hF.aestronglyMeasurable]
    unfold μ
    rw [wilsonLaw_map_shiftConf]
  refine Eq.trans ?_ ht
  apply integral_congr_ae
  refine Eventually.of_forall fun U => Finset.prod_congr rfl fun i _ => ?_
  change Configuration g (ravelLattice g slope N p) at U
  change C.insertion N p (v i) (y i + x) U = C.insertion N p (v i) (y i) (shiftConf x U)
  cases v i with
  | zeroInDegree => rfl
  | trace c =>
    change c * ravelTraceInsertion slope Z N p (y i + x) U =
      c * ravelTraceInsertion slope Z N p (y i) (shiftConf x U)
    simp only [ravelTraceInsertion, symE_shift]
  | plaquette c =>
    change (∑ d, c d * plaqTrace d (y i + x) U) = ∑ d, c d * plaqTrace d (y i) (shiftConf x U)
    simp only [plaqTrace, plaquette_shift]

theorem ravelTraceSmear_all_orders {slope : ℝ} (hs : 0 < slope) (Z : ℕ → ℝ) (N p : ℕ)
    (v : Fin (n+1) → RavelTraceToken) (t : WilsonFamily.SeparatedTest (n+1)) :
    (ravelTraceWilsonFamily g slope Z).smear N p v t =
      relativeSmear (ravelTraceWilsonFamily g slope Z) N p v t :=
  smear_eq_relative _ _ _ _ _ (traceMoment_shift hs Z N p v)


theorem trace_single_smear_zero (slope : ℝ) (Z : ℕ → ℝ) (N p : ℕ)
    (c : ℂ) (t : WilsonFamily.SeparatedTest 1) :
    (ravelTraceWilsonFamily g slope Z).smear N p (fun _ => RavelTraceToken.trace c) t = 0 := by
  unfold WilsonFamily.smear
  apply mul_eq_zero_of_right
  apply Finset.sum_eq_zero
  intro x _
  apply mul_eq_zero_of_right
  unfold WilsonFamily.finiteMoment
  rw [show (fun U => ∏ i : Fin 1, (ravelTraceWilsonFamily g slope Z).insertion N p
        (.trace c) (x i) U) = fun U => c * ravelTraceInsertion slope Z N p (x 0) U by
      funext U
      rw [Fin.prod_univ_one]
      rfl]
  let C := ravelWilsonFamily g slope
  change Fin 1 → Site (ravelLattice g slope N p) at x
  change (∫ U, c * ravelTraceInsertion slope Z N p (x 0) U
    ∂wilsonLaw g (ravelLattice g slope N p) (C.beta N p) C.haar) = 0
  rw [integral_const_mul]
  exact mul_eq_zero_of_right _ (ravelTraceInsertion_integral_zero slope Z N p (x 0))

/-- The zero-point Wilson moment is one at every lattice spacing. -/
theorem empty_smear (C : WilsonFamily g) (N p : ℕ) (v : Fin 0 → C.Token)
    (t : WilsonFamily.SeparatedTest 0) :
    C.smear N p v t = t 0 := by
  have : IsProbabilityMeasure C.haar := C.probability
  have e (x : Fin 0 → Site (C.period p * C.denominator N)) :
      (WithLp.toLp 2 fun i => C.place N p (x i) : Points 0) = 0 :=
    Subsingleton.elim _ _
  simp [WilsonFamily.smear, WilsonFamily.finiteMoment, e, Measure.real]

/-- The mesh schedule is chosen before the volume order. The Wilson convergence
clause reduces to limits over distinct relative addresses at every positive
order, with the vacuum normalized to one. -/
theorem ravelTrace_converges_iff_relative {slope : ℝ} (hs : 0 < slope) (Z : ℕ → ℝ)
    {φ order : ℕ → ℕ} (hφ : StrictMono φ) (ho : StrictMono order)
    (G : {n : ℕ} → (Fin n → RavelTraceToken) → Points n → ℂ)
    (vac : ∀ (v : Fin 0 → RavelTraceToken) (x : Points 0), G v x = 1) :
    (refineWilsonMesh (ravelTraceWilsonFamily g slope Z) φ hφ).Converges order G ↔
      ∀ n (v : Fin (n+1) → RavelTraceToken) (t : WilsonFamily.SeparatedTest (n+1)),
        ∃ row : ℕ → ℂ,
          (∀ p, (ravelWilsonFamily g slope).suitable p t →
            Tendsto (fun N => relativeSmear (ravelTraceWilsonFamily g slope Z) (φ N) p v t)
              atTop (𝓝 (row p))) ∧
          Tendsto (fun k => row (order k)) atTop (𝓝 (∫ x, t x * G v x)) := by
  let C := ravelTraceWilsonFamily g slope Z
  have suitable (k : ℕ) (t : WilsonFamily.SeparatedTest k) :
      ∀ᶠ j in atTop, C.suitable (order j) t := by
    let d : Directions := ⟨(0,1), by decide⟩
    exact (ravel_converges (g := g) hs order ho k (fun _ => d) t).1
  change (refineWilsonMesh C φ hφ).Converges order G ↔ _
  refine (refineWilsonMesh_converges_iff C hφ order G).trans ?_
  constructor
  · intro h n v t
    obtain ⟨row, mesh, vol⟩ := (h (n+1) v t).2
    refine ⟨row, fun p hp => ?_, vol⟩
    exact (mesh p hp).congr fun N => ravelTraceSmear_all_orders hs Z (φ N) p v t
  intro h k v t
  refine ⟨suitable k t, ?_⟩
  cases k with
  | zero =>
    refine ⟨fun _ => t 0, fun p _ => ?_, ?_⟩
    · simp only [empty_smear]
      exact tendsto_const_nhds
    · have hbase := (ravel_converges (g := g) hs order ho 0 (fun i => Fin.elim0 i) t).2
      obtain ⟨row, mesh, vol⟩ := hbase
      have he : ∀ᶠ j in atTop, row (order j) = t 0 := by
        filter_upwards [suitable 0 t] with j hj
        have ht := mesh (order j) hj
        simp only [empty_smear] at ht
        exact tendsto_nhds_unique ht tendsto_const_nhds
      simp only [pow_zero, mul_one] at vol
      change Fin 0 → RavelTraceToken at v
      simp only [vac v, mul_one]
      exact vol.congr' he
  | succ n =>
    obtain ⟨row, mesh, vol⟩ := h n v t
    refine ⟨row, fun p hp => ?_, vol⟩
    exact (mesh p hp).congr fun N => (ravelTraceSmear_all_orders hs Z (φ N) p v t).symm

end Relative

end
end Foundations.Substitutions.WilsonTick

#print axioms Foundations.Substitutions.WilsonTick.ravelTraceSmear_eq

#print axioms Foundations.Substitutions.WilsonTick.ravelTraceSmear_all_orders

#print axioms Foundations.Substitutions.WilsonTick.ravelTrace_converges_iff_relative
#print axioms Foundations.Substitutions.WilsonTick.trace_single_smear_zero
