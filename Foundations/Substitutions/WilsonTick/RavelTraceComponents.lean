import Foundations.Substitutions.WilsonTick.RavelTraceLogWeights

/-! # Matrix components of the native Wilson trace

Ordered link transport aligns plaquettes at a common origin. Both the matrix-entry
second moments and the remainder of the fourth moments are retained.
-/
namespace Foundations.Substitutions.WilsonTick
open MeasureTheory YangMills Filter
open scoped InnerProductSpace
noncomputable section

abbrev EntryIndex (g : GaugeGroup) := Fin (g.n+1) × Fin (g.n+1) × Bool
abbrev CellIndex (g : GaugeGroup) := Directions × Corner × EntryIndex g

variable {g : GaugeGroup} {l : ℕ+}

def realMatrixEntry (g : GaugeGroup) (A : MatC g.n) (i : EntryIndex g) : ℝ :=
  if i.2.2 then (A i.1 i.2.1).re else (A i.1 i.2.1).im

theorem realMatrixEntry_sq (g : GaugeGroup) (A : MatC g.n) :
    ∑ i, realMatrixEntry g A i ^ 2 = ∑ i, ∑ j, ‖A i j‖ ^ 2 := by
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,realMatrixEntry,if_true,
    Bool.false_eq_true,if_false,Complex.sq_norm,Complex.normSq_apply]
  simp only [pow_two]


/-- Coordinates are traversed in descending order, starting with time. -/
def rootPath (x : Site l) : List Axis :=
  (List.finRange 4).reverse.flatMap (fun i => List.replicate (x i).val i)

def pathOffset (l : ℕ+) (p : List Axis) : Site l :=
  (p.map fun i => (Pi.single i 1 : Site l)).sum

private theorem axisRun_offset (i : Axis) (n : ℕ) :
    pathOffset l (List.replicate n i) = Pi.single i (n : ZMod l.val) := by
  induction n with
  | zero => simp [pathOffset]
  | succ n ih =>
    rw [List.replicate_succ]
    change (Pi.single i 1 : Site l) + pathOffset l (List.replicate n i) = _
    rw [ih, ← Pi.single_add,Nat.cast_succ,add_comm]

theorem rootPath_offset (x : Site l) : pathOffset l (rootPath x) = x := by
  have eq : (List.finRange 4).reverse = ([3,2,1,0] : List Axis) := by decide
  unfold rootPath
  rw [eq]
  have add (a b : List Axis) : pathOffset l (a ++ b) = pathOffset l a + pathOffset l b := by
    simp [pathOffset]
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,add,axisRun_offset,ZMod.natCast_zmod_val]
  funext i
  fin_cases i <;> simp

def orderedTransport (U : Configuration g l) (x : Site l) : List Axis → g.image
  | [] => 1
  | i :: p => U (x,i) * orderedTransport U (x + Pi.single i 1) p

theorem orderedTransport_gauge (U : Configuration g l) (t : Site l → g.image)
    (x : Site l) (p : List Axis) :
    orderedTransport (gaugeAct t U) x p =
      t x * orderedTransport U x p * (t (x + pathOffset l p))⁻¹ := by
  induction p generalizing x with
  | nil => simp [orderedTransport,pathOffset]
  | cons i p ih =>
    rw [orderedTransport,orderedTransport,ih]
    have e : pathOffset l (i::p) = Pi.single i 1 + pathOffset l p := rfl
    rw [e,← add_assoc]
    simp only [gaugeAct]
    group

def rootFrame (U : Configuration g l) (x : Site l) : g.image :=
  orderedTransport U 0 (rootPath x)

theorem rootFrame_continuous (x : Site l) :
    Continuous (fun U : Configuration g l => rootFrame U x) := by
  suffices h : ∀ (p : List Axis) (y : Site l),
      Continuous (fun U : Configuration g l => orderedTransport U y p) from h _ _
  intro p
  induction p with
  | nil => exact fun _ => continuous_const
  | cons i p ih => exact fun y => (continuous_apply (y,i)).mul (ih _)

theorem rootFrame_gauge (U : Configuration g l) (t : Site l → g.image) (x : Site l) :
    rootFrame (gaugeAct t U) x = t 0 * rootFrame U x * (t x)⁻¹ := by
  unfold rootFrame
  rw [orderedTransport_gauge,rootPath_offset,zero_add]

def framePlaquette (x : Site l) (d : Directions) (U : Configuration g l) : g.image :=
  plaquette (gaugeAct (rootFrame U) U) x d.val.1 d.val.2

theorem framePlaquette_continuous (x : Site l) (d : Directions) :
    Continuous (framePlaquette (g := g) x d) := by
  apply (plaquette_continuous _ _ _).comp
    (show Continuous (fun U : Configuration g l => gaugeAct (rootFrame U) U) from ?_)
  exact continuous_pi fun e => ((rootFrame_continuous _).mul (continuous_apply e)).mul
    (rootFrame_continuous _).inv


private theorem plaquette_conjugate (U : Configuration g l) (x : Site l)
    (i j : Axis) (t : Site l → g.image) :
    plaquette (gaugeAct t U) x i j = t x * plaquette U x i j * (t x)⁻¹ := by
  simp only [plaquette,gaugeAct]
  rw [add_right_comm x (Pi.single i 1) (Pi.single j 1)]
  group

/-- A gauge change rotates every framed matrix by the same group element,
including matrices at different spatial positions. -/
theorem framePlaquette_gauge (x : Site l) (d : Directions) (U : Configuration g l)
    (t : Site l → g.image) :
    framePlaquette x d (gaugeAct t U) = t 0 * framePlaquette x d U * (t 0)⁻¹ := by
  unfold framePlaquette
  rw [plaquette_conjugate,plaquette_conjugate,plaquette_conjugate,rootFrame_gauge]
  group

/-- The factor four takes the square root of the sixteen corner weights.
The matrix trace is normalized by the representation dimension. -/
def cellComponent (x : Site l) (a : CellIndex g) (U : Configuration g l) : ℝ :=
  realMatrixEntry g (gm g (framePlaquette (x + cellOffset a.1 a.2.1) a.1 U) - 1) a.2.2 /
    (4 * Real.sqrt ((g.n + 1 : ℕ) : ℝ))

theorem cellComponent_continuous (x : Site l) (a : CellIndex g) :
    Continuous (cellComponent x a) := by
  have hm : Continuous (gm g) := continuous_subtype_val.comp continuous_subtype_val
  have hc : Continuous (fun U : Configuration g l =>
      gm g (framePlaquette (x + cellOffset a.1 a.2.1) a.1 U) - 1) :=
    (hm.comp (framePlaquette_continuous _ _)).sub continuous_const
  have he := (continuous_apply a.2.2.2.1).comp ((continuous_apply a.2.2.1).comp hc)
  unfold cellComponent realMatrixEntry
  split_ifs
  · exact (Complex.continuous_re.comp he).div_const _
  · exact (Complex.continuous_im.comp he).div_const _

theorem cellComponent_energy (x : Site l) (U : Configuration g l) :
    ∑ a, cellComponent x a U ^ 2 = 2 * cellEnergy x U := by
  rw [cellEnergy,Finset.mul_sum,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Fintype.sum_prod_type,Finset.sum_div,Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  let y := x + cellOffset d b
  change (∑ i : EntryIndex g, (realMatrixEntry g (gm g (framePlaquette y d U) - 1) i /
    (4 * Real.sqrt ((g.n + 1 : ℕ) : ℝ))) ^ 2) = 2 * (plaqEnergy y d U / 16)
  simp only [div_pow,← Finset.sum_div]
  rw [realMatrixEntry_sq,holonomyEnergy_sq,mul_pow,Real.sq_sqrt (by positivity)]
  have e : holonomyEnergy (framePlaquette y d U) = plaqEnergy y d U :=
    plaqEnergy_gauge y d (rootFrame U) U
  rw [e]
  field_simp
  ring

def cellSecond (μ : Measure (Configuration g l)) (x y : Site l) (a b : CellIndex g) :=
  ∫ U, (cellComponent x a U - ∫ V, cellComponent x a V ∂μ) *
    (cellComponent y b U - ∫ V, cellComponent y b V ∂μ) ∂μ

def squareResidual (μ : Measure (Configuration g l)) (x : Site l) (a : CellIndex g)
    (U : Configuration g l) :=
  cellComponent x a U ^ 2 - ∫ V, cellComponent x a V ^ 2 ∂μ

def cellFourthRemainder (μ : Measure (Configuration g l)) (x y : Site l) (a b : CellIndex g) :=
  (∫ U, squareResidual μ x a U * squareResidual μ y b U ∂μ) - 2 * cellSecond μ x y a b ^ 2

theorem sum_squareResidual (μ : Measure (Configuration g l)) [IsProbabilityMeasure μ]
    (x : Site l) (U : Configuration g l) :
    ∑ a, squareResidual μ x a U = 2 * centeredCell μ x U := by
  have hi (a : CellIndex g) : Integrable (fun V => cellComponent x a V ^ 2) μ :=
    ((cellComponent_continuous _ _).pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  unfold squareResidual centeredCell
  rw [Finset.sum_sub_distrib,← integral_finsetSum _ fun a _ => hi a]
  simp_rw [cellComponent_energy,integral_const_mul,mul_sub]

/-- Exact decomposition at arbitrary coupling, mesh and separation. -/
theorem cellPair_components (μ : Measure (Configuration g l)) [IsProbabilityMeasure μ]
    (x y : Site l) :
    4 * cellPair μ x y = 2 * (∑ a, ∑ b, cellSecond μ x y a b ^ 2) +
      ∑ a, ∑ b, cellFourthRemainder μ x y a b := by
  have hc (z : Site l) (a : CellIndex g) : Continuous (squareResidual μ z a) :=
    ((cellComponent_continuous _ _).pow 2).sub continuous_const
  have hi (a b) : Integrable (fun U => squareResidual μ x a U * squareResidual μ y b U) μ :=
    ((hc x a).mul (hc y b)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have e (U : Configuration g l) : 4 * (centeredCell μ x U * centeredCell μ y U) =
      ∑ a, ∑ b, squareResidual μ x a U * squareResidual μ y b U := by
    simp_rw [← Finset.mul_sum,← Finset.sum_mul,sum_squareResidual]
    ring
  rw [cellPair,← integral_const_mul]
  simp_rw [e,integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => hi a b]
  simp_rw [integral_finsetSum _ fun b _ => hi _ b]
  simp only [cellFourthRemainder, Finset.sum_sub_distrib,← Finset.mul_sum]
  ring


def lieEntries (g : GaugeGroup) : g.lieAlgebra →ₗ[ℝ] EuclideanSpace ℝ (EntryIndex g) where
  toFun A := WithLp.toLp 2 (realMatrixEntry g A.val)
  map_add' A B := by
    ext i
    simp [realMatrixEntry]
    split <;> simp
  map_smul' c A := by
    ext i
    simp [realMatrixEntry]


theorem lieEntries_injective (g : GaugeGroup) : Function.Injective (lieEntries g) := by
  intro A B e
  apply Subtype.ext
  ext i j
  apply Complex.ext
  · exact congrArg (fun v : EuclideanSpace ℝ (EntryIndex g) => v (i,j,true)) e
  · exact congrArg (fun v : EuclideanSpace ℝ (EntryIndex g) => v (i,j,false)) e

private theorem projector_square_sum {ι κ : Type} [Fintype ι] [Fintype κ]
    (b : ι → EuclideanSpace ℝ κ) (hb : Orthonormal ℝ b) :
    ∑ i, ∑ j, (∑ a, b a i * b a j)^2 = (Fintype.card ι : ℝ) := by
  classical
  have orth (a c : ι) : ∑ i, b a i * b c i = if a = c then 1 else 0 := by
    have e := orthonormal_iff_ite.mp hb c a
    simpa [PiLp.inner_apply, RCLike.inner_apply,eq_comm] using e
  have row (i : κ) : ∑ j, (∑ a, b a i * b a j)^2 = ∑ a, b a i * b a i := by
    simp_rw [pow_two,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    have e (c : ι) : (∑ j, b a i * b a j * (b c i * b c j)) =
        b a i * b c i * (if a=c then 1 else 0) := by
      rw [← orth,Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    simp_rw [e]
    simp
  simp_rw [row]
  rw [Finset.sum_comm]
  simp [orth]

abbrev LieImage (g : GaugeGroup) := LinearMap.range (lieEntries g)

def lieAxes (g : GaugeGroup) (i : Fin (Module.finrank ℝ (LieImage g))) :
    EuclideanSpace ℝ (EntryIndex g) :=
  (stdOrthonormalBasis ℝ (LieImage g) i).val

def lieProjector (g : GaugeGroup) (i j : EntryIndex g) :=
  ∑ a, lieAxes g a i * lieAxes g a j

/-- The matrix entries retain precisely the real Lie rank after projection. -/
theorem lieProjector_sq (g : GaugeGroup) :
    ∑ i, ∑ j, lieProjector g i j ^ 2 = (Module.finrank ℝ g.lieAlgebra : ℝ) := by
  have orth : Orthonormal ℝ (lieAxes g) := (stdOrthonormalBasis ℝ (LieImage g)).orthonormal
  unfold lieProjector
  rw [projector_square_sum _ orth,Fintype.card_fin]
  exact congrArg Nat.cast (LinearMap.finrank_range_of_inj (lieEntries_injective g))

end
end Foundations.Substitutions.WilsonTick
#print axioms Foundations.Substitutions.WilsonTick.cellPair_components

#print axioms Foundations.Substitutions.WilsonTick.lieProjector_sq

#print axioms Foundations.Substitutions.WilsonTick.framePlaquette_gauge
