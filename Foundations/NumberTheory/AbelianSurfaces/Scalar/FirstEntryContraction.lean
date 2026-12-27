/- Ravel Project, various models
Integral rank-one contractions and their signed readings on first-entry histories. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.HistoryRepresentation
import Foundations.NumberTheory.AbelianSurfaces.Scalar.PrefixLift
import Foundations.NumberTheory.AbelianSurfaces.Scalar.TowerHeightStabilization
import Foundations.NumberTheory.AbelianSurfaces.Scalar.ToricChain
import Mathlib.LinearAlgebra.Dimension.OrzechProperty

namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface

open Matrix Betti TraceComparison Spin AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj

noncomputable section

section MatrixChain

variable (R : Type) [CommRing R]

/-- The chain in the paired order `e₁,e₂,f₁,f₂`. -/
def contractionVector : Fin 4 → Index → R :=
  ![Sum.elim ![1, 0] ![0, 0], Sum.elim ![0, 0] ![1, 0],
    Sum.elim ![1, 1] ![0, 0], Sum.elim ![0, 0] ![0, 1]]

def contractionPair (i j : Fin 4) : R :=
  (Matrix.J (Fin 2) R *ᵥ contractionVector R i) ⬝ᵥ contractionVector R j

def contractionTensor (i j : Fin 4) : Four R :=
  vecMulVec (contractionVector R i) (Matrix.J (Fin 2) R *ᵥ contractionVector R j)

abbrev contractionGenerator (i : Fin 4) := contractionTensor R i i

theorem contractionPair_table (i j : Fin 4) :
    contractionPair R i j = (!![0, 1, 0, 0; -1, 0, -1, 0; 0, 1, 0, 1; 0, 0, -1, 0] : Matrix (Fin 4) (Fin 4) R) i j := by
  fin_cases i <;> fin_cases j <;>
    norm_num [contractionPair, contractionVector, Matrix.J, Matrix.mulVec, dotProduct,
      Fintype.sum_sum_type, Fin.sum_univ_two, Matrix.one_apply]

private theorem contractionPair_edges :
    contractionPair R 0 1 = 1 ∧ contractionPair R 1 0 = -1 ∧
    contractionPair R 1 2 = -1 ∧ contractionPair R 2 1 = 1 ∧
    contractionPair R 2 3 = 1 ∧ contractionPair R 3 2 = -1 :=
  ⟨(contractionPair_table R 0 1).trans rfl, (contractionPair_table R 1 0).trans rfl,
    (contractionPair_table R 1 2).trans rfl, (contractionPair_table R 2 1).trans rfl,
    (contractionPair_table R 2 3).trans rfl, (contractionPair_table R 3 2).trans rfl⟩

theorem contractionTensor_mul (i j k l : Fin 4) :
    contractionTensor R i j * contractionTensor R k l =
      contractionPair R j k • contractionTensor R i l := by
  rw [contractionTensor, contractionTensor, vecMulVec_mul_vecMulVec, vecMulVec_smul]
  rfl

/-- The two edge orientations have opposite signs, before reduction even at two. -/
theorem contraction_threefold (i j : Fin 4) (adjacent : i.val + 1 = j.val ∨ j.val + 1 = i.val) :
    contractionGenerator R i * contractionGenerator R j * contractionGenerator R i =
      -contractionGenerator R i := by
  change contractionTensor R i i * contractionTensor R j j * contractionTensor R i i =
    -contractionTensor R i i
  rw [contractionTensor_mul, smul_mul_assoc, contractionTensor_mul, smul_smul]
  have weight : contractionPair R i j * contractionPair R j i = -1 := by
    obtain ⟨h01, h10, h12, h21, h23, h32⟩ := contractionPair_edges R
    fin_cases i <;> fin_cases j <;> norm_num at adjacent
    all_goals simp [h01, h10, h12, h21, h23, h32]
  rw [weight, neg_one_smul]

/-- Successive vertices of each directed subpath, with its initial vertex omitted. -/
def contractionSteps : Fin 4 → Fin 4 → List (Fin 4) :=
  ![![[], [1], [1, 2], [1, 2, 3]],
    ![[0], [], [2], [2, 3]],
    ![[1, 0], [1], [], [3]],
    ![[2, 1, 0], [2, 1], [2], []]]

private def contractionEnd (i : Fin 4) : List (Fin 4) → Fin 4
  | [] => i
  | j :: w => contractionEnd j w

def contractionWeight (i : Fin 4) : List (Fin 4) → R
  | [] => 1
  | j :: w => contractionPair R i j * contractionWeight j w

/-- All products are computed on original matrix representatives. -/
def directedContraction (i j : Fin 4) : Four R :=
  contractionGenerator R i * ((contractionSteps i j).map (contractionGenerator R)).prod

private theorem contraction_path (i j : Fin 4) (w : List (Fin 4)) :
    contractionTensor R i j * (w.map (contractionGenerator R)).prod =
      contractionWeight R j w • contractionTensor R i (contractionEnd j w) := by
  induction w generalizing j with
  | nil => simp [contractionWeight, contractionEnd]
  | cons k w ih =>
    rw [List.map_cons, List.prod_cons, ← mul_assoc, contractionTensor_mul, smul_mul_assoc, ih]
    simp only [contractionWeight, contractionEnd, smul_smul]

theorem directedContraction_tensor (i j : Fin 4) :
    directedContraction R i j = contractionWeight R i (contractionSteps i j) • contractionTensor R i j := by
  rw [directedContraction, contraction_path]
  have e : contractionEnd i (contractionSteps i j) = j := by
    fin_cases i <;> fin_cases j <;> rfl
  rw [e]

theorem directedContraction_weight_unit (i j : Fin 4) :
    IsUnit (contractionWeight R i (contractionSteps i j)) := by
  obtain ⟨h01, h10, h12, h21, h23, h32⟩ := contractionPair_edges R
  fin_cases i <;> fin_cases j <;>
    simp [contractionWeight, contractionSteps, h01, h10, h12, h21, h23, h32]

private theorem contractionVector_span :
    Submodule.span R (Set.range (contractionVector R)) = ⊤ := by
  let M := Submodule.span R (Set.range (contractionVector R))
  have mem (i : Fin 4) : contractionVector R i ∈ M := Submodule.subset_span ⟨i, rfl⟩
  have single (i : Index) : (Pi.single i (1 : R)) ∈ M := by
    rcases i with i | i <;> fin_cases i
    · convert mem 0 using 1; ext j; rcases j with j | j <;> fin_cases j <;> simp [contractionVector]
    · convert M.sub_mem (mem 2) (mem 0) using 1; ext j; rcases j with j | j <;> fin_cases j <;>
        simp [contractionVector, Pi.sub_apply]
    · convert mem 1 using 1; ext j; rcases j with j | j <;> fin_cases j <;> simp [contractionVector]
    · convert mem 3 using 1; ext j; rcases j with j | j <;> fin_cases j <;> simp [contractionVector]
  apply top_unique
  intro x _
  have e : (∑ i, x i • Pi.single i (1 : R)) = x := by
    simpa only [Pi.basisFun_apply, Pi.basisFun_equivFun, LinearEquiv.refl_apply] using
      (Pi.basisFun R Index).sum_equivFun x
  rw [← e]
  exact Submodule.sum_mem M fun i _ => M.smul_mem _ (single i)

theorem directedContraction_span :
    Submodule.span R (Set.range (fun ij : Fin 4 × Fin 4 => directedContraction R ij.1 ij.2)) =
      ⊤ := by
  let D := Submodule.span R (Set.range (fun ij : Fin 4 × Fin 4 => directedContraction R ij.1 ij.2))
  have tensor (i j : Fin 4) : contractionTensor R i j ∈ D := by
    obtain ⟨u, hu⟩ := directedContraction_weight_unit R i j
    have mem : directedContraction R i j ∈ D := Submodule.subset_span ⟨(i,j), rfl⟩
    rw [directedContraction_tensor, ← hu] at mem
    have e := D.smul_mem (↑u⁻¹ : R) mem
    rwa [smul_smul, Units.inv_mul, one_smul] at e
  have right (i : Fin 4) (y : Index → R) : vecMulVec (contractionVector R i) (Matrix.J (Fin 2) R *ᵥ y) ∈ D := by
    have hy : y ∈ Submodule.span R (Set.range (contractionVector R)) := by
      rw [contractionVector_span]; trivial
    induction hy using Submodule.span_induction with
    | mem y hy => obtain ⟨j, rfl⟩ := hy; exact tensor i j
    | zero => simp
    | add y z _ _ hy hz => rw [mulVec_add, vecMulVec_add]; exact D.add_mem hy hz
    | smul r y _ hy => rw [mulVec_smul, vecMulVec_smul]; exact D.smul_mem r hy
  have left (x y : Index → R) : vecMulVec x (Matrix.J (Fin 2) R *ᵥ y) ∈ D := by
    have hx : x ∈ Submodule.span R (Set.range (contractionVector R)) := by
      rw [contractionVector_span]; trivial
    induction hx using Submodule.span_induction with
    | mem x hx => obtain ⟨i, rfl⟩ := hx; exact right i y
    | zero => simp
    | add x z _ _ hx hz => rw [add_vecMulVec]; exact D.add_mem hx hz
    | smul r x _ hx => rw [smul_vecMulVec]; exact D.smul_mem r hx
  have all (x y : Index → R) : vecMulVec x y ∈ D := by
    have h := left x ((Matrix.J (Fin 2) R)⁻¹ *ᵥ y)
    rwa [mulVec_mulVec, mul_nonsing_inv _ (Matrix.isUnit_det_J (Fin 2) R), one_mulVec] at h
  apply top_unique
  intro M _
  rw [Matrix.matrix_eq_sum_single M]
  refine Submodule.sum_mem D fun i _ => Submodule.sum_mem D fun j _ => ?_
  rw [show single i j (M i j) = M i j • single i j (1 : R) by
    rw [Matrix.smul_single, smul_eq_mul, mul_one], single_eq_single_vecMulVec_single]
  exact D.smul_mem _ (all _ _)


/-- The sixteen actual products, indexed by the two endpoints, form a basis. -/
def directedContractionBasis [Nontrivial R] : Module.Basis (Fin 4 × Fin 4) R (Four R) :=
  basisOfTopLeSpanOfCardEqFinrank
    (fun ij => directedContraction R ij.1 ij.2)
    (directedContraction_span R).ge (by rw [Module.finrank_matrix]; simp [Index])

theorem directedContractionBasis_apply [Nontrivial R] (ij : Fin 4 × Fin 4) :
    directedContractionBasis R ij = directedContraction R ij.1 ij.2 :=
  congrFun (coe_basisOfTopLeSpanOfCardEqFinrank _ _ _) ij

private theorem contractionTensor_map {S : Type} [CommRing S] (φ : R →+* S) (i j : Fin 4) :
    (contractionTensor R i j).map φ = contractionTensor S i j := by
  have vec (k : Fin 4) (a : Index) : φ (contractionVector R k a) = contractionVector S k a := by
    rcases a with a | a <;> fin_cases a <;> fin_cases k <;> simp [contractionVector]
  ext a b
  simp only [contractionTensor, Matrix.map_apply, vecMulVec_apply, map_mul, vec, mulVec, dotProduct,
    map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  exact congrArg (· * contractionVector S j k)
    (congrArg (fun X : Four S => X b k) (Matrix.map_J (Fin 2) φ))

end MatrixChain

section Stable

variable {p : ℕ} [Fact p.Prime] (A : Variety) [GrpObj A] [IsProper A.hom]
  [GeometricallyIntegral A.hom] (d : FirstLevel A p)
local notation "O" => ℤ_[p]
local notation "K" => ZMod p
local notation "D" => readable (integralDual d.basis (action A)) (principalFrame A d.basis)

/-- Reduce a product only after multiplying the original representatives,
then apply the additive stable reading. -/
def stableContraction (e : Four O →+* Four O) (i : Fin 4) :=
  stableDigit A d ((e (contractionGenerator O i)).map (residueMap p))

theorem carrierRank_zero_of_contractionDigits
    (e : Four O ≃ₐ[O] Four O) (e₀ : Four K ≃ₐ[K] Four K)
    (compatible : ∀ X, (e X).map (residueMap p) = e₀ (X.map (residueMap p)))
    (vanish : ∀ i, stableContraction A d e.toRingHom i = 0) :
    carrierRank A d = 0 := by
  have kernel (X : Four K) : stableDigit A d X = 0 ↔ X ∈ D := by
    change X ∈ (stableDigit A d).ker ↔ _
    rw [stable_kernel]
    rfl
  let B := Subring.comap e₀.toRingHom D
  have read (i : Fin 4) : contractionGenerator K i ∈ B := by
    have h := vanish i
    unfold stableContraction at h
    change stableDigit A d ((e (contractionGenerator O i)).map (residueMap p)) = 0 at h
    rw [compatible, contractionTensor_map] at h
    exact (kernel _).mp h
  have path (w : List (Fin 4)) : (w.map (contractionGenerator K)).prod ∈ B := by
    induction w with
    | nil => exact B.one_mem
    | cons i w ih => exact B.mul_mem (read i) ih
  let M : Submodule K (Four K) :=
    { B.toAddSubgroup with
      smul_mem' := fun c X hX => by
        rw [← ZMod.natCast_zmod_val c, Nat.cast_smul_eq_nsmul]
        exact B.nsmul_mem hX c.val }
  have span : Submodule.span K
      (Set.range (fun ij : Fin 4 × Fin 4 => directedContraction K ij.1 ij.2)) ≤ M := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨i,j⟩, rfl⟩
    exact B.mul_mem (read i) (path (contractionSteps i j))
  rw [directedContraction_span] at span
  apply (carrierRank_spec A d).1.mpr
  apply readable_full A d
  apply top_unique
  intro X _
  exact (e₀.apply_symm_apply X) ▸ span (show e₀.symm X ∈ (⊤ : Submodule K (Four K)) from trivial)

/-- Change both indices of the original matrix representative before taking
its first residue. -/
def contractionConjugation {R : Type} [CommRing R] (u : (Four R)ˣ) : Four R ≃ₐ[R] Four R where
  toFun X := u.val * X * ↑u⁻¹
  invFun X := ↑u⁻¹ * X * u.val
  left_inv X := by
    change ↑u⁻¹ * (u.val * X * ↑u⁻¹) * u.val = X
    rw [← mul_assoc (↑u⁻¹ : Four R), ← mul_assoc (↑u⁻¹ : Four R), Units.inv_mul, one_mul,
      mul_assoc, Units.inv_mul, mul_one]
  right_inv X := by
    change u.val * ((↑u⁻¹ : Four R) * X * u.val) * ↑u⁻¹ = X
    rw [← mul_assoc u.val, ← mul_assoc u.val, Units.mul_inv, one_mul, mul_assoc, Units.mul_inv, mul_one]
  map_mul' X Y := by
    change u.val * (X * Y) * ↑u⁻¹ = (u.val * X * ↑u⁻¹) * (u.val * Y * ↑u⁻¹)
    rw [← mul_assoc (u.val * X * ↑u⁻¹), ← mul_assoc (u.val * X * ↑u⁻¹),
      mul_assoc (u.val * X), Units.inv_mul, mul_one, mul_assoc u.val]
    simp only [mul_assoc]
  map_add' X Y := by simp only [mul_add, add_mul]
  commutes' r := by
    change u.val * algebraMap R (Four R) r * ↑u⁻¹ = _
    rw [← Algebra.commutes, mul_assoc, Units.mul_inv, mul_one]

/-- The columns read the paired basis in the coordinates of the existing
arithmetic basis. -/
def contractionBasisChange (b : Module.Basis Index ℤ_[p] (Integral A p)) : (Four ℤ_[p])ˣ where
  val := LinearMap.toMatrix b d.basis LinearMap.id
  inv := LinearMap.toMatrix d.basis b LinearMap.id
  val_inv := by rw [← LinearMap.toMatrix_comp d.basis b d.basis, LinearMap.id_comp,
    LinearMap.toMatrix_id]
  inv_val := by rw [← LinearMap.toMatrix_comp b d.basis b, LinearMap.id_comp,
    LinearMap.toMatrix_id]

theorem carrierRank_zero_of_paired_contractionDigits
    (b : Module.Basis Index ℤ_[p] (Integral A p))
    (vanish : ∀ i, stableContraction A d
      (contractionConjugation (contractionBasisChange A d b)).toRingHom i = 0) :
    carrierRank A d = 0 := by
  let u := contractionBasisChange A d b
  let u₀ := Units.map (residueMap p).mapMatrix.toMonoidHom u
  apply carrierRank_zero_of_contractionDigits A d (contractionConjugation u)
    (contractionConjugation u₀) _ vanish
  intro X
  exact ((residueMap p).mapMatrix.map_mul _ _).trans (by rw [map_mul]; rfl)

end Stable


namespace LatticePool

open PisotSpec PisotSpec.AdelicSadic Foundations.Substitutions.Model
open PairedOccurrenceEnumeration

variable {n : ℕ} {F : AdelicSadic.Family n} (P : LatticePool F) (a : F.ι)
local notation "C" => P.packet a
local notation "V" => Fin n → ℤ
local notation "E" => (ℕ × ℕ) × PairState (Fin n) ℝ

private def liveExtension (f : (C).NC → V → ℝ) (j : P.Node) (z : V) : ℝ :=
  if h : (C).coincidence j = false then f ⟨j, h⟩ z else 0

/-- Restricting the actual indexed children to noncoincident targets gives
the live transfer. Only after the correction is read are the weights grouped
by target. -/
theorem correctedTransfer_liveExtension (f : (C).NC → V → ℝ) (i : (C).NC) (z : V) :
    P.correctedTransfer a (P.liveExtension a f) i.val z = P.liveTransfer a f i z := by
  let den := (C).system.beta * (C).mass i.val
  let g (j : P.Node) := (C).mass j *
    P.liveExtension a f j (F.mat *ᵥ z + P.correction i.val j)
  let h (j : P.Node) : ℝ := ((C).countMatrix i.val j : ℝ) * g j
  have split := Fintype.sum_subtype_add_sum_subtype (fun j : P.Node => (C).coincidence j = false) h
  have dead : (∑ j : (C).Coin, h j.val) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    simp [h, g, liveExtension, j.property]
  rw [dead, add_zero] at split
  calc
    _ = (((C).targets i.val).map g).sum / den := by
      unfold correctedTransfer CompletePacket.targets
      rw [List.map_map]
      congr 2
      apply List.map_congr_left
      intro e he
      exact congrArg (fun t => (C).mass ((C).target i.val e.1) *
        P.liveExtension a f ((C).target i.val e.1) (F.mat *ᵥ z + t))
        (P.correction_indexed a i.val e he).symm
    _ = (∑ j, h j) / den :=
      congrArg (· / den) (CompletePacket.weighted_list_count ((C).targets i.val) g).symm
    _ = _ := by
      rw [← split, Finset.sum_div]
      unfold liveTransfer
      apply Finset.sum_congr rfl
      intro j _
      simp only [h, g, liveExtension, dif_pos j.property, CompletePacket.neutralSurvival,
        CompletePacket.ncCountMatrix, survivalMatrix, den]
      ring

private theorem correctedTransfer_sub (f g : P.Node → V → ℝ) (i : P.Node) (z : V) :
    P.correctedTransfer a (fun j u => f j u - g j u) i z =
      P.correctedTransfer a f i z - P.correctedTransfer a g i z := by
  unfold correctedTransfer
  rw [← sub_div]
  simp only [mul_sub]
  congr 1
  generalize (C).children i = edges
  induction edges with
  | nil => simp
  | cons e edges ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ring

private theorem liveTransfer_sub (f g : (C).NC → V → ℝ) :
    P.liveTransfer a (fun j u => f j u - g j u) =
      fun i z => P.liveTransfer a f i z - P.liveTransfer a g i z := by
  funext i z
  simp only [liveTransfer, mul_sub, Finset.sum_sub_distrib]

private theorem liveSweep_sub (f g : (C).NC → V → ℝ) (k : ℕ) :
    (P.liveTransfer a)^[k] (fun j u => f j u - g j u) =
      fun i z => (P.liveTransfer a)^[k] f i z - (P.liveTransfer a)^[k] g i z := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [Function.iterate_succ_apply', ih, liveTransfer_sub]

/-- At an actual coincident edge, the indexed correction carries the signed
terminal reading to the same inflated lattice position. -/
theorem signed_at_indexed_exit (g : V → ℝ) (i : P.Node) (z : V) (e : E)
    (he : e ∈ (C).children i) (coin : (C).coincidence ((C).target i e.1) = true) :
    g (P.offset ((C).target i e.1) + (F.mat *ᵥ z + P.prefixDifference a i e.1)) =
      g (F.mat *ᵥ (P.offset i + z)) := by
  have h := P.indexed_offset a i e he
  have c := P.at_exit a i e he coin
  rw [c] at h
  have zero : P.offset ((C).target i e.1) = 0 := add_right_cancel (h.trans (zero_add _).symm)
  rw [zero, c, zero_add, mulVec_add, add_comm (F.mat *ᵥ z)]

/-- Follow only live edges for `t` steps, then take one indexed edge to
coincidence. The reading is continued to the common terminal depth `k`. -/
def indexedFirstEntry (g : V → ℝ) (k t : ℕ) : (C).NC → V → ℝ :=
  (P.liveTransfer a)^[t] (fun i z =>
    P.correctedTransfer a (fun j u => if (C).coincidence j = false then 0 else
      g (F.mat^(k - (t+1)) *ᵥ (P.offset j + u))) i.val z)

theorem indexedFirstEntry_exact (g : V → ℝ) {k t : ℕ} (ht : t < k) (i : (C).NC) (z : V) :
    P.indexedFirstEntry a g k t i z =
      ((C).ncKernel.survival () t i - (C).ncKernel.survival () (t+1) i) *
        g (F.mat^k *ᵥ (P.offset i.val + z)) := by
  let G : V → ℝ := fun w => g (F.mat^(k - (t+1)) *ᵥ w)
  let f : (C).NC → V → ℝ := fun j u => G (P.offset j.val + u)
  have extension (j : P.Node) (u : V) :
      (if (C).coincidence j = false then 0 else G (P.offset j + u)) =
        G (P.offset j + u) - P.liveExtension a f j u := by
    by_cases applicable : (C).coincidence j = false
    · simp [applicable, liveExtension, f]
    · simp [applicable, liveExtension]
  have step (j : (C).NC) (u : V) :
      P.correctedTransfer a (fun j u => if (C).coincidence j = false then 0 else
        G (P.offset j + u)) j.val u =
          G (F.mat *ᵥ (P.offset j.val + u)) - P.liveTransfer a f j u := by
    simp_rw [extension]
    rw [correctedTransfer_sub, pullback_transfer, correctedTransfer_liveExtension]
  change (P.liveTransfer a)^[t] (fun j u => P.correctedTransfer a
    (fun j u => if (C).coincidence j = false then 0 else G (P.offset j + u)) j.val u) i z = _
  simp_rw [step]
  rw [liveSweep_sub, ← Function.iterate_succ_apply, P.live_sweep a G (t+1),
    P.live_sweep a (fun v => G (F.mat *ᵥ v)) t]
  change (C).ncKernel.survival () t i *
      g (F.mat^(k-(t+1)) *ᵥ (F.mat *ᵥ (F.mat^t *ᵥ (P.offset i.val + z)))) -
      (C).ncKernel.survival () (t+1) i *
        g (F.mat^(k-(t+1)) *ᵥ (F.mat^(t+1) *ᵥ (P.offset i.val + z))) = _
  have h₁ (v : V) : F.mat *ᵥ (F.mat^t *ᵥ v) = F.mat^(t+1) *ᵥ v := by
    rw [mulVec_mulVec, ← pow_succ']
  have h₂ (v : V) : F.mat^(k-(t+1)) *ᵥ (F.mat^(t+1) *ᵥ v) = F.mat^k *ᵥ v := by
    rw [mulVec_mulVec, ← pow_add, Nat.sub_add_cancel (Nat.succ_le_of_lt ht)]
  rw [h₁, h₂, sub_mul]

/-- The exited contribution is precisely the sum over the indexed first
entries. The surviving term uses the very same initial offset and terminal reading. -/
theorem indexedFirstEntry_split (g : V → ℝ) (k : ℕ) (i : (C).NC) (z : V) :
    P.sweep (List.replicate k a) (fun j u => g (P.offset j + u)) i.val z -
      (P.liveTransfer a)^[k] (fun j u => g (P.offset j.val + u)) i z =
        ∑ t ∈ Finset.range k, P.indexedFirstEntry a g k t i z := by
  rw [P.first_entry_split a]
  apply Finset.sum_congr rfl
  intro t ht
  exact (P.indexedFirstEntry_exact a g (Finset.mem_range.mp ht) i z).symm

/-- Test the aligned cancellation on an integral entry of the original matrix.
The two readings cancel at each first-entry time and on the live part. -/
theorem aligned_contraction_cancels (u v : Index)
    (i j : Fin 4) (neighbors : i.val + 1 = j.val ∨ j.val + 1 = i.val)
    (g : V → ℝ) {k t : ℕ} (ht : t < k) (l : (C).NC) (z : V) :
    let score (X : Four ℤ) (x : V) : ℝ := (X u v : ℝ) * g x
    let X := contractionGenerator ℤ i
    let Y := X * contractionGenerator ℤ j * X
    P.indexedFirstEntry a (score X) k t l z + P.indexedFirstEntry a (score Y) k t l z = 0 ∧
      (P.liveTransfer a)^[k] (fun j c => score X (P.offset j.val + c)) l z +
        (P.liveTransfer a)^[k] (fun j c => score Y (P.offset j.val + c)) l z = 0 := by
  dsimp only
  rw [contraction_threefold _ _ _ neighbors, indexedFirstEntry_exact _ _ _ ht,
    indexedFirstEntry_exact _ _ _ ht,
    P.live_sweep a (fun x => (contractionGenerator ℤ i u v : ℝ) * g x) k,
    P.live_sweep a (fun x => ((-contractionGenerator ℤ i) u v : ℝ) * g x) k]
  simp only [Matrix.neg_apply, Int.cast_neg]
  constructor <;> ring

/-- Follow live edges to the first coincidence, retaining the live
displacement and correction as separate arguments of the terminal reading. -/
def splitIndexedFirstEntry (g : V → V → ℝ) (k t : ℕ) : (C).NC → V → ℝ :=
  (P.liveTransfer a)^[t] (fun i c =>
    P.correctedTransfer a (fun j u => if (C).coincidence j = false then 0 else
      g (F.mat^(k-(t+1)) *ᵥ P.offset j) (F.mat^(k-(t+1)) *ᵥ u)) i.val c)

theorem splitIndexedFirstEntry_zero (g : V → V → ℝ) (killsExit : ∀ c, g 0 c = 0)
    (k t : ℕ) : P.splitIndexedFirstEntry a g k t = 0 := by
  unfold splitIndexedFirstEntry
  have z (j : P.Node) (u : V) :
      (if (C).coincidence j = false then 0 else
        g (F.mat^(k-(t+1)) *ᵥ P.offset j) (F.mat^(k-(t+1)) *ᵥ u)) = 0 := by
    by_cases h : (C).coincidence j = false
    · rw [if_pos h]
    · rw [if_neg h]
      have c := not_not.mp (fun hn => h ((P.nc a j).mpr hn))
      have hz : P.offset j = 0 := P.offset_eq j 0 (by
        rw [c.2]; simp [NonunitReturnSeparation.observedLength])
      rw [hz, mulVec_zero, killsExit]
  simp_rw [z]
  have step : (fun (i : (C).NC) (c : V) => P.correctedTransfer a (fun _ _ => 0) i.val c) = 0 := by
    funext i c
    simp [correctedTransfer]
  rw [step]
  have zero : P.liveTransfer a 0 = 0 := by ext i z; simp [liveTransfer]
  clear z
  induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply', ih, zero]


/-- A live path keeps its node displacement and accumulated correction
separate. The prefix increment is read from the original indexed edge. -/
theorem split_displacement_step (i : P.Node) (e : E) (he : e ∈ (C).children i) (c : V) :
    let b := P.offset i
    let δ := P.prefixDifference a i e.1
    let b' := P.offset ((C).target i e.1)
    let c' := F.mat *ᵥ c + δ
    b' = F.mat *ᵥ b - δ ∧ b' + c' = F.mat *ᵥ (b + c) := by
  dsimp only
  have h := P.indexed_offset a i e he
  refine ⟨eq_sub_of_add_eq h, ?_⟩
  rw [mulVec_add, ← h]
  abel

theorem split_displacement_exit (i : P.Node) (e : E) (he : e ∈ (C).children i)
    (coin : (C).coincidence ((C).target i e.1) = true) (c : V) :
    P.offset ((C).target i e.1) = 0 ∧
      F.mat *ᵥ c + P.prefixDifference a i e.1 = F.mat *ᵥ (P.offset i + c) := by
  have h := P.split_displacement_step a i e he c
  dsimp only at h
  have hp := P.at_exit a i e he coin
  rw [hp, sub_self] at h
  exact ⟨h.1, by simpa only [h.1, zero_add, hp] using h.2⟩

end LatticePool

section SplitTensors
variable {R : Type} [CommRing R]

/-- Keep the two vectors as separate inputs to the outer product. -/
def pairedTensor (b c : Index → R) : Four R :=
  vecMulVec b (Matrix.J (Fin 2) R *ᵥ c)

def quadraticTensor (b : Index → R) : Four R := pairedTensor b b

def mixedTensor (b c : Index → R) : Four R := pairedTensor b c + pairedTensor c b

@[simp] theorem pairedTensor_zero_left (c : Index → R) :
    pairedTensor 0 c = 0 := by simp [pairedTensor]

@[simp] theorem pairedTensor_zero_right (b : Index → R) :
    pairedTensor b 0 = 0 := by simp [pairedTensor]

theorem pairedTensor_add_left (x y z : Index → R) :
    pairedTensor (x+y) z = pairedTensor x z + pairedTensor y z := by
  rw [pairedTensor, add_vecMulVec]; rfl

theorem pairedTensor_add_right (x y z : Index → R) :
    pairedTensor x (y+z) = pairedTensor x y + pairedTensor x z := by
  rw [pairedTensor, mulVec_add, vecMulVec_add]; rfl

theorem pairedTensor_sub_left (x y z : Index → R) :
    pairedTensor (x-y) z = pairedTensor x z - pairedTensor y z := by
  ext i j
  simp [pairedTensor, vecMulVec_apply, sub_mul]

theorem pairedTensor_sub_right (x y z : Index → R) :
    pairedTensor x (y-z) = pairedTensor x y - pairedTensor x z := by
  ext i j
  simp [pairedTensor, vecMulVec_apply, mulVec_sub, mul_sub]

theorem quadraticTensor_split (b c : Index → R) :
    quadraticTensor (b+c) = quadraticTensor b + quadraticTensor c + mixedTensor b c := by
  simp only [quadraticTensor, mixedTensor, pairedTensor_add_left, pairedTensor_add_right]
  abel

theorem mixedTensor_step (b c δ : Index → R) :
    mixedTensor (b-δ) (c+δ) =
      mixedTensor b c + mixedTensor b δ - mixedTensor δ c -
        (quadraticTensor δ + quadraticTensor δ) := by
  simp only [mixedTensor, quadraticTensor, pairedTensor_add_left, pairedTensor_add_right,
    pairedTensor_sub_left, pairedTensor_sub_right]
  abel

theorem quadraticTensor_live_step (b δ : Index → R) :
    quadraticTensor (b-δ) = quadraticTensor b - mixedTensor b δ + quadraticTensor δ := by
  simp only [mixedTensor, quadraticTensor, pairedTensor_sub_left, pairedTensor_sub_right]
  abel

/-- The source terms sum to zero only after the pure live and pure correction
contributions are included. -/
theorem splitTensor_source_balance (b c δ : Index → R) :
    (quadraticTensor (b-δ) - quadraticTensor b) +
      (quadraticTensor (c+δ) - quadraticTensor c) +
      (mixedTensor (b-δ) (c+δ) - mixedTensor b c) = 0 := by
  rw [quadraticTensor_live_step, quadraticTensor_split, mixedTensor_step]
  unfold mixedTensor
  abel

/-- The two pure terms and the mixed term, in that order. -/
def splitTensor (b c : Index → R) : Fin 3 → Four R :=
  ![quadraticTensor b, quadraticTensor c, mixedTensor b c]

theorem splitTensor_sum (b c : Index → R) :
    (∑ i, splitTensor b c i) = quadraticTensor (b+c) := by
  simpa [splitTensor, Fin.sum_univ_three] using (quadraticTensor_split b c).symm

/-- All 27 products for the three split tensor factors, formed before a reading. -/
theorem splitTriple_expand (b₁ c₁ b₂ c₂ b₃ c₃ : Index → R) :
    quadraticTensor (b₁+c₁) * quadraticTensor (b₂+c₂) * quadraticTensor (b₃+c₃) =
      ∑ i, ∑ j, ∑ k, splitTensor b₁ c₁ i * splitTensor b₂ c₂ j * splitTensor b₃ c₃ k := by
  symm
  calc
    _ = ∑ i, ∑ j, splitTensor b₁ c₁ i * splitTensor b₂ c₂ j * quadraticTensor (b₃+c₃) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [← Finset.mul_sum, splitTensor_sum]
    _ = ∑ i, splitTensor b₁ c₁ i * quadraticTensor (b₂+c₂) * quadraticTensor (b₃+c₃) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.sum_mul, ← Finset.mul_sum, splitTensor_sum]
    _ = _ := by rw [← Finset.sum_mul, ← Finset.sum_mul, splitTensor_sum]

theorem mixedTensor_at_exit (c : Index → R) :
    mixedTensor 0 c = 0 ∧ quadraticTensor (0+c) = quadraticTensor c := by
  simp [mixedTensor]

theorem mixedTensor_initial (b : Index → R) : mixedTensor b 0 = 0 := by
  simp [mixedTensor]

/-- Subtract both pure triples. At exit the mixed triple is zero and the pure
correction triple is exactly the full triple. -/
def mixedTriple (b₁ c₁ b₂ c₂ b₃ c₃ : Index → R) : Four R :=
  quadraticTensor (b₁+c₁) * quadraticTensor (b₂+c₂) * quadraticTensor (b₃+c₃) -
    quadraticTensor b₁ * quadraticTensor b₂ * quadraticTensor b₃ -
    quadraticTensor c₁ * quadraticTensor c₂ * quadraticTensor c₃

theorem mixedTriple_at_exit (c₁ c₂ c₃ : Index → R) : mixedTriple 0 c₁ 0 c₂ 0 c₃ = 0 := by
  simp [mixedTriple, quadraticTensor]

theorem mixedTriple_initial (b₁ b₂ b₃ : Index → R) : mixedTriple b₁ 0 b₂ 0 b₃ 0 = 0 := by
  simp [mixedTriple, quadraticTensor]

private theorem paired_self_zero (x : Index → R) :
    (Matrix.J (Fin 2) R *ᵥ x) ⬝ᵥ x = 0 := by
  simp only [Matrix.J, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two,
    Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
    Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.neg_apply, Matrix.one_apply]
  norm_num
  ring

theorem quadraticTensor_square_zero (x : Index → R) :
    quadraticTensor x * quadraticTensor x = 0 := by
  unfold quadraticTensor pairedTensor
  rw [vecMulVec_mul_vecMulVec, vecMulVec_smul, paired_self_zero, zero_smul]

/-- A triple using the same coordinate map in all three factors vanishes
already on the original matrices. Distinct factors are essential here. -/
theorem mixedTriple_same_coordinates (b c : Index → R) :
    mixedTriple b c b c b c = 0 := by
  simp only [mixedTriple, quadraticTensor_square_zero, zero_mul, sub_zero]

/-- Choose the ordered mixed factor with the displacement in its first
slot and the correction in its second slot. -/
def orientedMixedTriple (b₁ c₁ b₂ c₂ b₃ c₃ : Index → R) : Four R :=
  pairedTensor b₁ c₁ * pairedTensor b₂ c₂ * pairedTensor b₃ c₃

theorem orientedMixedTriple_at_exit (c₁ c₂ c₃ : Index → R) :
    orientedMixedTriple 0 c₁ 0 c₂ 0 c₃ = 0 := by simp [orientedMixedTriple]

theorem orientedMixedTriple_initial (b₁ b₂ b₃ : Index → R) :
    orientedMixedTriple b₁ 0 b₂ 0 b₃ 0 = 0 := by simp [orientedMixedTriple]

/-- The ordered mixed product retains the pure displacement triple with
coefficient minus one when each corrected total is zero. -/
theorem orientedMixedTriple_of_zero_total (b₁ c₁ b₂ c₂ b₃ c₃ : Index → R)
    (h₁ : b₁ + c₁ = 0) (h₂ : b₂ + c₂ = 0) (h₃ : b₃ + c₃ = 0) :
    orientedMixedTriple b₁ c₁ b₂ c₂ b₃ c₃ =
      -(quadraticTensor b₁ * quadraticTensor b₂ * quadraticTensor b₃) := by
  have right (b c : Index → R) (h : b+c=0) : pairedTensor b c = -quadraticTensor b := by
    have e := pairedTensor_add_right b b c
    rw [h, pairedTensor_zero_right] at e
    exact add_left_cancel (e.symm.trans (add_neg_cancel _).symm)
  simp only [orientedMixedTriple, right _ _ h₁, right _ _ h₂, right _ _ h₃, mul_neg, neg_mul,
    neg_neg]

/-- Base change of the ordered tensor uses the original outer product. -/
theorem pairedTensor_map {S : Type} [CommRing S] (φ : R →+* S) (b c : Index → R) :
    (pairedTensor b c).map φ = pairedTensor (φ ∘ b) (φ ∘ c) := by
  ext i j
  simp only [pairedTensor, Matrix.map_apply, vecMulVec_apply, map_mul, mulVec,
    dotProduct, Function.comp_apply, map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  exact congrArg (· * φ (c k))
    (congrArg (fun X : Four S => X j k) (Matrix.map_J (Fin 2) φ))

theorem orientedMixedTriple_map {S : Type} [CommRing S] (φ : R →+* S) (b₁ c₁ b₂ c₂ b₃ c₃ : Index → R) :
    (orientedMixedTriple b₁ c₁ b₂ c₂ b₃ c₃).map φ =
      orientedMixedTriple (φ ∘ b₁) (φ ∘ c₁) (φ ∘ b₂) (φ ∘ c₂) (φ ∘ b₃) (φ ∘ c₃) := by
  change φ.mapMatrix (pairedTensor b₁ c₁ * pairedTensor b₂ c₂ * pairedTensor b₃ c₃) = _
  rw [map_mul, map_mul]
  exact congrArg₂ (· * ·)
    (congrArg₂ (· * ·) (pairedTensor_map φ b₁ c₁) (pairedTensor_map φ b₂ c₂))
    (pairedTensor_map φ b₃ c₃)

end SplitTensors

namespace LatticePool

open PisotSpec PisotSpec.AdelicSadic Foundations.Substitutions.Model
open PairedOccurrenceEnumeration

variable {n : ℕ} {F : AdelicSadic.Family n} (P : LatticePool F) (a : F.ι)
local notation "C" => P.packet a
local notation "V" => Fin n → ℤ
local notation "E" => (ℕ × ℕ) × PairState (Fin n) ℝ

/-- The one-step formula in paired integer coordinates. The linear reading
is applied to the inflated displacement and correction separately. -/
theorem read_mixedTensor_step (coord : V →ₗ[ℤ] (Index → ℤ)) (i : P.Node) (e : E)
    (he : e ∈ (C).children i) (c : V) :
    let b := coord (F.mat *ᵥ P.offset i)
    let z := coord (F.mat *ᵥ c)
    let δ := coord (P.prefixDifference a i e.1)
    mixedTensor (coord (P.offset ((C).target i e.1)))
      (coord (F.mat *ᵥ c + P.prefixDifference a i e.1)) =
        mixedTensor b z + mixedTensor b δ - mixedTensor δ z -
          (quadraticTensor δ + quadraticTensor δ) := by
  dsimp only
  have h := (P.split_displacement_step a i e he c).1
  rw [h, map_sub, map_add, mixedTensor_step]

/-- On the same indexed exit the mixed reading vanishes, and the pure
correction tensor carries the entire inflated reading. -/
theorem read_splitTensor_exit (coord : V →ₗ[ℤ] (Index → ℤ)) (i : P.Node) (e : E)
    (he : e ∈ (C).children i) (coin : (C).coincidence ((C).target i e.1) = true) (c : V) :
    let b' := coord (P.offset ((C).target i e.1))
    let c' := coord (F.mat *ᵥ c + P.prefixDifference a i e.1)
    mixedTensor b' c' = 0 ∧
      quadraticTensor c' = quadraticTensor (coord (F.mat *ᵥ (P.offset i+c))) := by
  dsimp only
  obtain ⟨hb,hc⟩ := P.split_displacement_exit a i e he coin c
  simp [hb, hc, mixedTensor]

/-- A live history uses an actual indexed child at each step. Its correction
is updated by that particular prefix, including when several indices have
the same target. -/
def indexedLivePath : ℕ → (C).NC → V → (C).NC → V → Prop
  | 0, i, c, j, z => i = j ∧ c = z
  | k+1, i, c, j, z => ∃ (e : E) (_ : e ∈ (C).children i.val) (l : (C).NC),
      (C).target i.val e.1 = l.val ∧
        indexedLivePath k l (F.mat *ᵥ c + P.prefixDifference a i.val e.1) j z

/-- Recombination along a live indexed path is exact. Neither coordinate is
discarded by the path relation. -/
theorem indexedLivePath_total {k : ℕ} {i j : (C).NC} {c z : V}
    (path : P.indexedLivePath a k i c j z) :
    P.offset j.val + z = F.mat^k *ᵥ (P.offset i.val + c) := by
  induction k generalizing i c with
  | zero =>
    obtain ⟨h, rfl⟩ := path
    simp [h]
  | succ k ih =>
    obtain ⟨e, he, l, hl, rest⟩ := path
    have one := (P.split_displacement_step a i.val e he c).2
    rw [hl] at one
    rw [ih rest, one, mulVec_mulVec, ← pow_succ]

/-- All three tensor pieces recombine at the transported total on a live path. -/
theorem indexedLivePath_tensor_total (coord : V →ₗ[ℤ] (Index → ℤ)) {k : ℕ}
    {i j : (C).NC} {c z : V} (path : P.indexedLivePath a k i c j z) :
    quadraticTensor (coord (P.offset j.val)) + quadraticTensor (coord z) +
      mixedTensor (coord (P.offset j.val)) (coord z) =
        quadraticTensor (coord (F.mat^k *ᵥ (P.offset i.val + c))) := by
  rw [← quadraticTensor_split, ← map_add, indexedLivePath_total _ _ path]

/-- At the end of a particular indexed history the mixed triple is the
transported total triple minus the two pure contributions at that endpoint. -/
theorem indexedLivePath_mixedTriple
    (coord₁ coord₂ coord₃ : V →ₗ[ℤ] (Index → ℤ)) {k : ℕ} {i j : (C).NC} {c z : V}
    (path : P.indexedLivePath a k i c j z) :
    let b := P.offset j.val
    let total := F.mat^k *ᵥ (P.offset i.val + c)
    mixedTriple (coord₁ b) (coord₁ z) (coord₂ b) (coord₂ z) (coord₃ b) (coord₃ z) =
      quadraticTensor (coord₁ total) * quadraticTensor (coord₂ total) *
        quadraticTensor (coord₃ total) -
      quadraticTensor (coord₁ b) * quadraticTensor (coord₂ b) * quadraticTensor (coord₃ b) -
      quadraticTensor (coord₁ z) * quadraticTensor (coord₂ z) * quadraticTensor (coord₃ z) := by
  dsimp only
  unfold mixedTriple
  rw [← map_add, ← map_add, ← map_add, indexedLivePath_total _ _ path]

/-- If the transported total of a live indexed path is zero in the three
residue coordinates, its ordered mixed word reads the signed pure displacement
word. This retains the coefficient at the prime two. -/
theorem indexedLivePath_oriented_residue {K : Type} [CommRing K]
    (φ : ℤ →+* K) (coord₁ coord₂ coord₃ : V →ₗ[ℤ] (Index → ℤ)) {k : ℕ}
    {i j : (C).NC} {c z : V} (path : P.indexedLivePath a k i c j z)
    (h₁ : φ ∘ coord₁ (F.mat^k *ᵥ (P.offset i.val + c)) = 0)
    (h₂ : φ ∘ coord₂ (F.mat^k *ᵥ (P.offset i.val + c)) = 0)
    (h₃ : φ ∘ coord₃ (F.mat^k *ᵥ (P.offset i.val + c)) = 0) :
    let b := P.offset j.val
    (orientedMixedTriple (coord₁ b) (coord₁ z) (coord₂ b) (coord₂ z) (coord₃ b) (coord₃ z)).map φ =
      -(quadraticTensor (φ ∘ coord₁ b) * quadraticTensor (φ ∘ coord₂ b) * quadraticTensor (φ ∘ coord₃ b)) := by
  dsimp only
  rw [orientedMixedTriple_map]
  have aligned := P.indexedLivePath_total a path
  have zero (coord : V →ₗ[ℤ] (Index → ℤ))
      (h : φ ∘ coord (F.mat^k *ᵥ (P.offset i.val + c)) = 0) :
      (φ ∘ coord (P.offset j.val)) + (φ ∘ coord z) = 0 := by
    rw [← aligned, map_add] at h
    funext t
    simpa only [Function.comp_apply, Pi.add_apply, map_add] using congrFun h t
  exact orientedMixedTriple_of_zero_total _ _ _ _ _ _ (zero _ h₁) (zero _ h₂) (zero _ h₃)

/-- The weighted live reading of a nonnegative observable is positive
exactly when an actual live indexed path reaches a positive reading. -/
theorem liveSweep_pos_iff_indexed (f : (C).NC → V → ℝ) (nonneg : ∀ i c, 0 ≤ f i c)
    (k : ℕ) (i : (C).NC) (c : V) :
    0 < (P.liveTransfer a)^[k] f i c ↔
      ∃ j z, P.indexedLivePath a k i c j z ∧ 0 < f j z := by
  have pos (l j : (C).NC) : 0 < (C).neutralSurvival l j ↔
      ∃ e ∈ (C).children l.val, (C).target l.val e.1 = j.val :=
    ⟨fun h => (C).child_of_full_entry_positive _ _ h, fun h => (C).full_entry_positive_of_child _ _ h⟩
  have nonnegSweep (t : ℕ) (l : (C).NC) (z : V) : 0 ≤ (P.liveTransfer a)^[t] f l z := by
    induction t generalizing l z with
    | zero => exact nonneg l z
    | succ t ih =>
      rw [Function.iterate_succ_apply']
      exact Finset.sum_nonneg fun j _ => mul_nonneg ((C).survival_nonnegative l j) (ih _ _)
  induction k generalizing i c with
  | zero =>
    constructor
    · intro h; exact ⟨i, c, ⟨rfl,rfl⟩, h⟩
    · rintro ⟨j,z,⟨rfl,rfl⟩,h⟩; exact h
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    change 0 < ∑ l : (C).NC, (C).neutralSurvival i l *
        ((P.liveTransfer a)^[k] f) l (F.mat *ᵥ c + P.correction i.val l.val) ↔ _
    rw [Finset.sum_pos_iff_of_nonneg
      (fun l _ => mul_nonneg ((C).survival_nonnegative i l) (nonnegSweep k l _))]
    constructor
    · rintro ⟨l,_,hl⟩
      have h₁ := pos_of_mul_pos_left hl (nonnegSweep k l _)
      have h₂ := pos_of_mul_pos_right hl ((C).survival_nonnegative i l)
      obtain ⟨edge, he, target⟩ := (pos i l).mp h₁
      obtain ⟨j,z,path,hz⟩ := (ih l _).mp h₂
      have corr := P.correction_indexed a i.val edge he
      rw [target] at corr
      rw [corr] at path
      exact ⟨j,z,⟨edge,he,l,target,path⟩,hz⟩
    · rintro ⟨j,z,⟨edge,he,l,target,path⟩,hz⟩
      have corr := P.correction_indexed a i.val edge he
      rw [target] at corr
      rw [← corr] at path
      exact ⟨l, Finset.mem_univ l, mul_pos ((pos i l).mpr ⟨edge,he,target⟩)
        ((ih l _).mpr ⟨j,z,path,hz⟩)⟩

/-- The corrected transfer of a normalized signal is bounded by survival
on the same live histories. -/
theorem liveSweep_le_survival (f : (C).NC → V → ℝ) (bounded : ∀ i c, 0 ≤ f i c ∧ f i c ≤ 1)
    (k : ℕ) (i : (C).NC) (c : V) :
    0 ≤ (P.liveTransfer a)^[k] f i c ∧
      (P.liveTransfer a)^[k] f i c ≤ (C).ncKernel.survival () k i := by
  induction k generalizing i c with
  | zero => exact bounded i c
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    change 0 ≤ (∑ j : (C).NC, (C).neutralSurvival i j *
        (P.liveTransfer a)^[k] f j (F.mat *ᵥ c + P.correction i.val j.val)) ∧
      (∑ j : (C).NC, (C).neutralSurvival i j *
        (P.liveTransfer a)^[k] f j (F.mat *ᵥ c + P.correction i.val j.val)) ≤
      ∑ j : (C).NC, (C).neutralSurvival i j * (C).ncKernel.survival () k j
    exact ⟨Finset.sum_nonneg fun j _ => mul_nonneg ((C).survival_nonnegative i j) (ih _ _).1,
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (ih _ _).2 ((C).survival_nonnegative i j)⟩

/-- A particular live indexed path gives its actual telescoping mass as a
lower bound. This bound uses the terminal reading of the same signal. -/
theorem indexedLivePath_mass_lower (f : (C).NC → V → ℝ) (h : ∀ i c, 0 ≤ f i c ∧ f i c ≤ 1)
    {k : ℕ} {i j : (C).NC} {c z : V} (path : P.indexedLivePath a k i c j z) :
    (C).mass j.val / ((C).system.beta^k * (C).mass i.val) * f j z ≤
      (P.liveTransfer a)^[k] f i c := by
  have beta := zero_lt_one.trans_le (C).one_le_beta
  induction k generalizing i c with
  | zero =>
    obtain ⟨rfl,rfl⟩ := path
    simp [div_self ((C).mass_positive i.val).ne']
  | succ k ih =>
    obtain ⟨e,he,l,target,path⟩ := path
    have corr := P.correction_indexed a i.val e he
    rw [target] at corr
    have tail := ih path
    rw [← corr] at tail
    have count : 1 ≤ ((C).countMatrix i.val l.val : ℝ) := by
      have positive : 0 < (C).neutralSurvival i l :=
        (C).full_entry_positive_of_child _ _ ⟨e,he,target⟩
      by_contra! small
      have h : (C).countMatrix i.val l.val < 1 := by exact_mod_cast small
      have zero : (C).countMatrix i.val l.val = 0 := by omega
      simp [CompletePacket.neutralSurvival, CompletePacket.ncCountMatrix, survivalMatrix, zero] at positive
    have weight : (C).mass l.val / ((C).system.beta * (C).mass i.val) ≤
        (C).neutralSurvival i l :=
      div_le_div_of_nonneg_right
        (le_mul_of_one_le_left ((C).mass_positive l.val).le count)
        (mul_nonneg beta.le ((C).mass_positive i.val).le)
    let tailValue := (P.liveTransfer a)^[k] f l (F.mat *ᵥ c + P.correction i.val l.val)
    have nonneg : 0 ≤ tailValue := (P.liveSweep_le_survival a f h k l _).1
    calc
      _ = ((C).mass l.val / ((C).system.beta * (C).mass i.val)) *
          ((C).mass j.val / ((C).system.beta^k * (C).mass l.val) * f j z) := by
        rw [pow_succ]
        field_simp [beta.ne', ((C).mass_positive l.val).ne', ((C).mass_positive i.val).ne']
      _ ≤ ((C).mass l.val / ((C).system.beta * (C).mass i.val)) * tailValue :=
        mul_le_mul_of_nonneg_left tail
          (div_nonneg ((C).mass_positive l.val).le (mul_nonneg beta.le ((C).mass_positive i.val).le))
      _ ≤ (C).neutralSurvival i l * tailValue := mul_le_mul_of_nonneg_right weight nonneg
      _ ≤ _ := by
        rw [Function.iterate_succ_apply']
        exact Finset.single_le_sum (s := Finset.univ) (f := fun t : (C).NC =>
          (C).neutralSurvival i t *
            (P.liveTransfer a)^[k] f t (F.mat *ᵥ c + P.correction i.val t.val))
          (fun t _ => mul_nonneg ((C).survival_nonnegative i t)
            (P.liveSweep_le_survival a f h k t _).1) (Finset.mem_univ l)

private theorem mixedTensor_swap {R : Type} [CommRing R] (b c u v : Index → R)
    (aligned : b+c = u+v) :
    mixedTensor b v + mixedTensor u c - mixedTensor b c - mixedTensor u v =
      quadraticTensor (b-u) + quadraticTensor (b-u) := by
  have e : v = c + (b-u) := by
    calc
      v = (u+v)-u := by abel
      _ = (b+c)-u := by rw [aligned]
      _ = _ := by abel
  rw [e]
  simp only [mixedTensor, quadraticTensor, pairedTensor_add_left, pairedTensor_add_right,
    pairedTensor_sub_left, pairedTensor_sub_right]
  abel

/-- Aggregate the signed swap over independent pairs of indices. The mixed
reading of independent histories differs from the aligned reading by the
weighted quadratic tensor of the displacement differences. -/
theorem weighted_mixedTensor_swap {J : Type*} [Fintype J] (w : J → ℝ)
    (normalized : ∑ i, w i = 1) (b c : J → Index → ℝ) (same : ∀ i j, b i + c i = b j + c j) :
    (∑ i, ∑ j, (w i * w j) • mixedTensor (b i) (c j)) -
      (∑ i, w i • mixedTensor (b i) (c i)) =
      ∑ i, ∑ j, (w i * w j) • quadraticTensor (b i - b j) := by
  let I := ∑ i, ∑ j, (w i * w j) • mixedTensor (b i) (c j)
  let D := ∑ i, w i • mixedTensor (b i) (c i)
  let Q := ∑ i, ∑ j, (w i * w j) • quadraticTensor (b i - b j)
  have swapped : (∑ i, ∑ j, (w i * w j) • mixedTensor (b j) (c i)) = I := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_comm]
  have left : (∑ i, ∑ j, (w i * w j) • mixedTensor (b i) (c i)) = D := by
    apply Finset.sum_congr rfl
    intro i _
    calc
      _ = ∑ j, w j • (w i • mixedTensor (b i) (c i)) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [smul_smul, mul_comm (w j)]
      _ = _ := by rw [← Finset.sum_smul, normalized, one_smul]
  have right : (∑ i, ∑ j, (w i * w j) • mixedTensor (b j) (c j)) = D := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [← Finset.sum_smul, ← Finset.sum_mul, normalized, one_mul]
  have h : I + I - D - D = Q + Q := by
    have term (i j : J) := congrArg ((w i * w j) • ·) (mixedTensor_swap _ _ _ _ (same i j))
    have sum : (∑ i, ∑ j, (w i * w j) •
        (mixedTensor (b i) (c j) + mixedTensor (b j) (c i) -
          mixedTensor (b i) (c i) - mixedTensor (b j) (c j))) =
        ∑ i, ∑ j, (w i * w j) • (quadraticTensor (b i - b j) + quadraticTensor (b i - b j)) := by
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => term i j
    simp only [smul_add, smul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib] at sum
    rwa [swapped, left, right] at sum
  have eq : (I-D) + (I-D) = Q + Q := by
    calc
      _ = I+I-D-D := by abel
      _ = _ := h
  ext i j
  change I i j - D i j = Q i j
  have e := congrArg (fun X : Four ℝ => X i j) eq
  change (I i j - D i j) + (I i j - D i j) = Q i j + Q i j at e
  linarith

/-- Swapping the corrections of two actual children of one node changes the
mixed sum by twice the square tensor of their displacement difference. -/
theorem read_mixedTensor_swap_indexed (coord : V →ₗ[ℤ] (Index → ℤ))
    (i : P.Node) (e f : E) (he : e ∈ (C).children i) (hf : f ∈ (C).children i) (c : V) :
    let b := coord (P.offset ((C).target i e.1))
    let u := coord (P.offset ((C).target i f.1))
    let z := coord (F.mat *ᵥ c + P.prefixDifference a i e.1)
    let v := coord (F.mat *ᵥ c + P.prefixDifference a i f.1)
    mixedTensor b v + mixedTensor u z - mixedTensor b z - mixedTensor u v =
      quadraticTensor (b-u) + quadraticTensor (b-u) := by
  dsimp only
  apply mixedTensor_swap
  rw [← map_add, ← map_add, (P.split_displacement_step a i e he c).2,
    (P.split_displacement_step a i f hf c).2]

/-- The actual child indices, including repetitions of one target, carry
normalized mass for an independent sweep. -/
def indexedWeight (i : P.Node) (e : Fin ((C).children i).length) : ℝ :=
  (C).mass ((C).target i (((C).children i).get e).1) / ((C).system.beta * (C).mass i)

theorem indexedWeight_sum (i : P.Node) : ∑ e, P.indexedWeight a i e = 1 := by
  unfold indexedWeight
  rw [← Finset.sum_div, ← List.sum_ofFn]
  have e := List.ofFn_getElem_eq_map ((C).children i)
    (fun e => (C).mass ((C).target i e.1))
  change List.ofFn (fun j => (C).mass ((C).target i (((C).children i).get j).1)) = _ at e
  have mass := (C).overlap_partition i
  simp only [CompletePacket.targets, List.map_map] at mass
  rw [e]
  exact (congrArg (· / ((C).system.beta * (C).mass i)) mass).trans
    (div_self (mul_pos (zero_lt_one.trans_le (C).one_le_beta) ((C).mass_positive i)).ne')

/-- The independent one-step mixed average differs from the aligned
one-step average by the exact weighted variance of the actual child offsets.
Here the weights act on real matrix entries, after retaining the integral
two-coordinate calculation separately. -/
theorem indexed_mixedTensor_variance (coord : V →ₗ[ℤ] (Index → ℤ))
    (i : P.Node) (c : V) :
    let edge (e : Fin ((C).children i).length) := ((C).children i).get e
    let b (e : Fin ((C).children i).length) (j : Index) : ℝ :=
      coord (P.offset ((C).target i (edge e).1)) j
    let z (e : Fin ((C).children i).length) (j : Index) : ℝ :=
      coord (F.mat *ᵥ c + P.prefixDifference a i (edge e).1) j
    let w := P.indexedWeight a i
    (∑ e, ∑ f, (w e * w f) • mixedTensor (b e) (z f)) -
      (∑ e, w e • mixedTensor (b e) (z e)) =
      ∑ e, ∑ f, (w e * w f) • quadraticTensor (b e - b f) := by
  dsimp only
  apply weighted_mixedTensor_swap _ (P.indexedWeight_sum a i)
  intro e f
  have he := (P.split_displacement_step a i _ (List.get_mem ((C).children i) e) c).2
  have hf := (P.split_displacement_step a i _ (List.get_mem ((C).children i) f) c).2
  have eq : coord (P.offset ((C).target i (((C).children i).get e).1)) +
      coord (F.mat *ᵥ c + P.prefixDifference a i (((C).children i).get e).1) =
    coord (P.offset ((C).target i (((C).children i).get f).1)) +
      coord (F.mat *ᵥ c + P.prefixDifference a i (((C).children i).get f).1) := by
    rw [← map_add, ← map_add, he, hf]
  funext j
  simp only [Pi.add_apply]
  exact_mod_cast (show _ + _ = _ + _ from congrFun eq j)

end LatticePool

section HistoryRead

open PisotSpec PisotSpec.AdelicSadic

variable {n p : ℕ} [Fact p.Prime]
variable (A : Variety) [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
variable (d : FirstLevel A p)

/-- Move an integral matrix from the paired coordinates to the reading basis
before taking its residue at the specified precision. -/
def pairedTensorAtPrecision (e : Four ℤ_[p] ≃ₐ[ℤ_[p]] Four ℤ_[p]) (k : ℕ) (X : Four ℤ) :
    Four (ZMod (p ^ k)) :=
  (e (X.map (Int.castRingHom ℤ_[p]))).map (PadicInt.toZModPow k)

theorem pairedTensorAtPrecision_reduce (e : Four ℤ_[p] ≃ₐ[ℤ_[p]] Four ℤ_[p])
    {j k : ℕ} (le : j ≤ k) (X : Four ℤ) :
    (pairedTensorAtPrecision e k X).map (ZMod.castHom (pow_dvd_pow p le) _) =
      pairedTensorAtPrecision e j X := by
  ext u v
  exact PadicInt.cast_toZModPow j k le _

/-- The first stable digit of an integral representative is precisely the
level-one evaluation of its actual Tate history. -/
theorem stableDigit_eq_history_levelOne (F : AdelicSadic.Family n)
    (H : (Fin n → ℤ) →+ ℤ_[p]) (l : ℕ) (v : Fin n → ℤ) (unit : H v = 1)
    (X : Four ℤ_[p]) :
    ((stableDigit A d (X.map (residueMap p))).val) =
      (matrixHistory F A d H l X (exitEquiv F l v)).val 1 := by
  change stableRead A d (matrixPoints A d.basis 1 (liftDigit (X.map (residueMap p)))) =
    (stableHistory F A d H l (carrierMatrix A d X) (exitEquiv F l v)).val 1
  rw [stable_recovery F A d H l v unit]
  exact congrArg (stableRead A d) (point_digit A d (reduce_lift ((residueMap p).mapMatrix X)))

theorem stableDigit_threefold_signed (e : Four ℤ_[p] ≃ₐ[ℤ_[p]] Four ℤ_[p])
    (i j : Fin 4) (adjacent : i.val + 1 = j.val ∨ j.val + 1 = i.val) :
    stableDigit A d ((e (contractionGenerator ℤ_[p] i * contractionGenerator ℤ_[p] j *
      contractionGenerator ℤ_[p] i)).map (residueMap p)) =
      -stableContraction A d e.toRingHom i := by
  rw [contraction_threefold _ i j adjacent, map_neg, Matrix.map_neg _ (map_neg _), map_neg]
  rfl

private theorem exists_coordinate_residue_one {b : Fin n → ℤ}
    (live : ∃ j, (b j : ZMod p) ≠ 0) :
    ∃ f : (Fin n → ℤ) →ₗ[ℤ] ℤ, (f b : ZMod p) = 1 ∧
      ∀ v, (∀ j, (v j : ZMod p) = 0) → (f v : ZMod p) = 0 := by
  obtain ⟨j,hj⟩ := live
  let c : ℤ := ((b j : ZMod p)⁻¹).val
  let f := c • (LinearMap.proj j : (Fin n → ℤ) →ₗ[ℤ] ℤ)
  have coeff : (c : ZMod p) = (b j : ZMod p)⁻¹ := by
    change ((((b j : ZMod p)⁻¹).val : ℤ) : ZMod p) = _
    rw [Int.cast_natCast]
    exact ZMod.natCast_zmod_val _
  refine ⟨f, ?_, fun v hv => ?_⟩
  · change ((c * b j : ℤ) : ZMod p) = 1
    rw [Int.cast_mul, coeff, inv_mul_cancel₀ hj]
  · change ((c * v j : ℤ) : ZMod p) = 0
    rw [Int.cast_mul, hv j, mul_zero]

/-- A live indexed path with zero corrected total modulo p and nonzero
displacement modulo p supplies coordinates detecting an original generator.
The coordinates are integral, and their ordered triple is reduced only at
the first stable digit. -/
theorem indexedLivePath_detects_contractionDigit {F : AdelicSadic.Family n} (P : LatticePool F)
    (a : F.ι) (e : Four ℤ_[p] ≃ₐ[ℤ_[p]] Four ℤ_[p]) (e₀ : Four (ZMod p) ≃ₐ[ZMod p] Four (ZMod p))
    (compatible : ∀ X, (e X).map (residueMap p) = e₀ (X.map (residueMap p)))
    {k : ℕ} {i j : (P.packet a).NC} {z : Fin n → ℤ} (path : P.indexedLivePath a k i 0 j z)
    (killed : ∀ t, ((F.mat^k *ᵥ (P.offset i.val + 0)) t : ZMod p) = 0)
    (live : ∃ t, (P.offset j.val t : ZMod p) ≠ 0)
    (u v : Fin 4) (neighbors : u.val + 1 = v.val ∨ v.val + 1 = u.val) :
    ∃ c₁ c₂ : (Fin n → ℤ) →ₗ[ℤ] (Index → ℤ),
      stableDigit A d ((e ((orientedMixedTriple (c₁ (P.offset j.val)) (c₁ z)
        (c₂ (P.offset j.val)) (c₂ z) (c₁ (P.offset j.val)) (c₁ z)).map
        (Int.castRingHom ℤ_[p]))).map (residueMap p)) =
        stableDigit A d (e₀ (contractionGenerator (ZMod p) u)) := by
  obtain ⟨f, hf, kills⟩ := exists_coordinate_residue_one live
  let coord (s : Fin 4) := f.smulRight (contractionVector ℤ s)
  refine ⟨coord u, coord v, ?_⟩
  let φ := Int.castRingHom (ZMod p)
  have comp : (residueMap p).comp (Int.castRingHom ℤ_[p]) = φ := RingHom.ext_int _ _
  have read (s : Fin 4) : φ ∘ coord s (P.offset j.val) = contractionVector (ZMod p) s := by
    funext q
    change φ (f (P.offset j.val) * contractionVector ℤ s q) = _
    rw [map_mul, show φ (f (P.offset j.val)) = 1 from hf, one_mul]
    rcases q with q | q <;> fin_cases q <;> fin_cases s <;> simp [φ, contractionVector]
  have vanish (s : Fin 4) :
      φ ∘ coord s (F.mat^k *ᵥ (P.offset i.val + 0)) = 0 := by
    funext q
    change φ (f (F.mat^k *ᵥ (P.offset i.val + 0)) * contractionVector ℤ s q) = 0
    rw [map_mul, show φ (f (F.mat^k *ᵥ (P.offset i.val + 0))) = 0 from kills _ killed, zero_mul]
  apply congrArg (stableDigit A d)
  rw [compatible]
  apply congrArg e₀
  have maps (X : Four ℤ) :
      (X.map (Int.castRingHom ℤ_[p])).map (residueMap p) = X.map φ := by
    ext a b
    exact congrArg (fun h : ℤ →+* ZMod p => h (X a b)) comp
  rw [maps, P.indexedLivePath_oriented_residue a φ (coord u) (coord v) (coord u)
    path (vanish u) (vanish v) (vanish u), read u, read v]
  change -(contractionGenerator (ZMod p) u * contractionGenerator (ZMod p) v *
    contractionGenerator (ZMod p) u) = contractionGenerator (ZMod p) u
  rw [contraction_threefold _ _ _ neighbors, neg_neg]

open Classical in
/-- The normalized test of the ordered mixed word, after integral multiplication
and transport into the arithmetic reading basis. -/
def orientedTripleIndicator (e : Four ℤ_[p] ≃ₐ[ℤ_[p]] Four ℤ_[p])
    (c₁ c₂ : (Fin n → ℤ) →ₗ[ℤ] (Index → ℤ)) (b c : Fin n → ℤ) : ℝ :=
  if stableDigit A d ((e ((orientedMixedTriple (c₁ b) (c₁ c) (c₂ b) (c₂ c) (c₁ b) (c₁ c)).map
    (Int.castRingHom ℤ_[p]))).map (residueMap p)) = 0 then 0 else 1

/-- At zero carrier rank every generator reads zero; conversely a positive
rank supplies a generator for the ordered mixed test. A live path with a
killed total and nonzero displacement gives the indicated exact mass bound. -/
theorem indexedLivePath_rank_detected {F : AdelicSadic.Family n} (P : LatticePool F)
    (a : F.ι) (b : Module.Basis Index ℤ_[p] (Integral A p)) (rank : carrierRank A d ≠ 0)
    {k : ℕ} {i j : (P.packet a).NC} {z : Fin n → ℤ} (path : P.indexedLivePath a k i 0 j z)
    (killed : ∀ t, ((F.mat^k *ᵥ (P.offset i.val + 0)) t : ZMod p) = 0)
    (live : ∃ t, (P.offset j.val t : ZMod p) ≠ 0) :
    ∃ c₁ c₂ : (Fin n → ℤ) →ₗ[ℤ] (Index → ℤ),
      let e := contractionConjugation (contractionBasisChange A d b)
      (P.packet a).mass j.val / ((P.packet a).system.beta^k * (P.packet a).mass i.val) ≤
        (P.liveTransfer a)^[k] (fun t c =>
          orientedTripleIndicator A d e c₁ c₂ (P.offset t.val) c) i 0 := by
  let u := contractionBasisChange A d b
  let e := contractionConjugation u
  let e₀ := contractionConjugation (Units.map (residueMap p).mapMatrix.toMonoidHom u)
  have compatible (X : Four ℤ_[p]) :
      (e X).map (residueMap p) = e₀ (X.map (residueMap p)) :=
    ((residueMap p).mapMatrix.map_mul _ _).trans (by rw [map_mul]; rfl)
  obtain ⟨s, hs⟩ : ∃ s, stableContraction A d e.toRingHom s ≠ 0 := by
    by_contra! h
    exact rank (carrierRank_zero_of_paired_contractionDigits A d b h)
  obtain ⟨t, ht⟩ : ∃ t : Fin 4, s.val + 1 = t.val ∨ t.val + 1 = s.val := by
    fin_cases s
    · exact ⟨1, Or.inl rfl⟩
    · exact ⟨2, Or.inl rfl⟩
    · exact ⟨3, Or.inl rfl⟩
    · exact ⟨2, Or.inr rfl⟩
  obtain ⟨c₁,c₂,read⟩ := indexedLivePath_detects_contractionDigit A d P a e e₀
    compatible path killed live s t ht
  have nonzero : stableDigit A d (e₀ (contractionGenerator (ZMod p) s)) ≠ 0 := by
    intro h
    apply hs
    unfold stableContraction
    change stableDigit A d ((e (contractionGenerator ℤ_[p] s)).map (residueMap p)) = 0
    rw [compatible, contractionTensor_map]
    exact h
  let f := fun (t : (P.packet a).NC) c => orientedTripleIndicator A d e c₁ c₂ (P.offset t.val) c
  have one : f j z = 1 := by
    unfold f orientedTripleIndicator
    rw [if_neg (read ▸ nonzero)]
  refine ⟨c₁,c₂,?_⟩
  have lower := P.indexedLivePath_mass_lower a f
    (fun _ _ => by unfold f orientedTripleIndicator; split <;> norm_num) path
  simpa only [one, mul_one] using lower

def mixedTripleDigit
    (e : Four ℤ_[p] ≃ₐ[ℤ_[p]] Four ℤ_[p])
    (coord₁ coord₂ coord₃ : (Fin n → ℤ) →ₗ[ℤ] (Index → ℤ))
    (b c : Fin n → ℤ) : stableLayer A d 1 :=
  stableDigit A d ((e ((mixedTriple (coord₁ b) (coord₁ c) (coord₂ b) (coord₂ c)
    (coord₃ b) (coord₃ c)).map (Int.castRingHom ℤ_[p]))).map (residueMap p))

open Classical in
/-- Normalize only after computing the integral mixed triple and reading
its first stable digit. -/
def mixedTripleIndicator (e : Four ℤ_[p] ≃ₐ[ℤ_[p]] Four ℤ_[p])
    (coord₁ coord₂ coord₃ : (Fin n → ℤ) →ₗ[ℤ] (Index → ℤ))
    (b c : Fin n → ℤ) : ℝ :=
  if mixedTripleDigit A d e coord₁ coord₂ coord₃ b c = 0 then 0 else 1

abbrev mixedTripleSignal {F : AdelicSadic.Family n} (P : LatticePool F) (a : F.ι)
    (e : Four ℤ_[p] ≃ₐ[ℤ_[p]] Four ℤ_[p])
    (coord₁ coord₂ coord₃ : (Fin n → ℤ) →ₗ[ℤ] (Index → ℤ))
    (i : (P.packet a).NC) (c : Fin n → ℤ) : ℝ :=
  mixedTripleIndicator A d e coord₁ coord₂ coord₃ (P.offset i.val) c

open LatticePool PisotSpec PisotSpec.AdelicSadic in
theorem mixedTripleSignal_initial {F : AdelicSadic.Family n} (P : LatticePool F) (a : F.ι)
    (e : Four ℤ_[p] ≃ₐ[ℤ_[p]] Four ℤ_[p])
    (coord₁ coord₂ coord₃ : (Fin n → ℤ) →ₗ[ℤ] (Index → ℤ)) (i : (P.packet a).NC) :
    mixedTripleSignal A d P a e coord₁ coord₂ coord₃ i 0 = 0 := by
  simp [mixedTripleSignal, mixedTripleIndicator, mixedTripleDigit, mixedTriple_initial,
    Matrix.map_zero]

open LatticePool in
theorem mixedTripleSignal_firstEntry_zero {F : AdelicSadic.Family n} (P : LatticePool F)
    (a : F.ι) (e : Four ℤ_[p] ≃ₐ[ℤ_[p]] Four ℤ_[p])
    (coord₁ coord₂ coord₃ : (Fin n → ℤ) →ₗ[ℤ] (Index → ℤ)) (k t : ℕ) :
    P.splitIndexedFirstEntry a (mixedTripleIndicator A d e coord₁ coord₂ coord₃) k t = 0 := by
  apply P.splitIndexedFirstEntry_zero a
  intro c
  simp [mixedTripleIndicator, mixedTripleDigit, mixedTriple_at_exit, Matrix.map_zero]

private theorem mixedTripleIndicator_bounds
    (e : Four ℤ_[p] ≃ₐ[ℤ_[p]] Four ℤ_[p])
    (coord₁ coord₂ coord₃ : (Fin n → ℤ) →ₗ[ℤ] (Index → ℤ)) (b c : Fin n → ℤ) :
    0 ≤ mixedTripleIndicator A d e coord₁ coord₂ coord₃ b c ∧
      mixedTripleIndicator A d e coord₁ coord₂ coord₃ b c ≤ 1 := by
  unfold mixedTripleIndicator
  split <;> norm_num

open LatticePool PisotSpec PisotSpec.AdelicSadic in
theorem mixedTripleSignal_live_iff {F : AdelicSadic.Family n} (P : LatticePool F) (a : F.ι)
    (e : Four ℤ_[p] ≃ₐ[ℤ_[p]] Four ℤ_[p])
    (coord₁ coord₂ coord₃ : (Fin n → ℤ) →ₗ[ℤ] (Index → ℤ))
    (k : ℕ) (i : (P.packet a).NC) :
    0 < (P.liveTransfer a)^[k] (mixedTripleSignal A d P a e coord₁ coord₂ coord₃) i 0 ↔
      ∃ j c, P.indexedLivePath a k i 0 j c ∧
        mixedTripleDigit A d e coord₁ coord₂ coord₃ (P.offset j.val) c ≠ 0 := by
  rw [P.liveSweep_pos_iff_indexed a _
    (fun j c => (mixedTripleIndicator_bounds A d e coord₁ coord₂ coord₃ (P.offset j.val) c).1)]
  constructor
  · rintro ⟨j,z,path,h⟩
    refine ⟨j,z,path,fun zero => ?_⟩
    simp only [mixedTripleIndicator, if_pos zero, lt_irrefl] at h
  · rintro ⟨j,z,path,h⟩
    exact ⟨j,z,path,by simp only [mixedTripleIndicator, if_neg h, zero_lt_one]⟩

open LatticePool in
/-- Native survival bounds this very mixed-digit signal on the updated
corrections. A uniform lower bound would require a separate persistence proof. -/
theorem mixedTripleSignal_native_bound {F : AdelicSadic.Family n} (P : LatticePool F)
    (a : F.ι) [Nonempty (P.packet a).NC] (hn : 2 ≤ n)
    (e : Four ℤ_[p] ≃ₐ[ℤ_[p]] Four ℤ_[p])
    (coord₁ coord₂ coord₃ : (Fin n → ℤ) →ₗ[ℤ] (Index → ℤ)) :
    ∃ D : ℕ, 0 < D ∧ ∃ q : ℝ, 0 ≤ q ∧ (p : ℝ)^15 * q^2 < 1 ∧
      ∀ k, P.defect a (fun i =>
        (P.liveTransfer a)^[D*k] (mixedTripleSignal A d P a e coord₁ coord₂ coord₃) i 0) ≤
          Fintype.card (P.packet a).NC * (q^k)^2 := by
  obtain ⟨D, hD, q, hq, small, bound⟩ := native_block P a hn p (Fact.out : p.Prime).one_lt
  refine ⟨D,hD,q,hq,small,fun k => bounded_defect P a _ _ fun i => ?_⟩
  have h := P.liveSweep_le_survival a (mixedTripleSignal A d P a e coord₁ coord₂ coord₃)
    (fun j c => mixedTripleIndicator_bounds A d e coord₁ coord₂ coord₃ (P.offset j.val) c)
    (D*k) i 0
  exact ⟨h.1, h.2.trans (bound k i)⟩

end HistoryRead
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
