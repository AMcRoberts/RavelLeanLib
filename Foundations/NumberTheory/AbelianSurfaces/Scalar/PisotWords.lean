/- Ravel Project, various models
Finite precision for the Pisot test, fixed independently of the surface.
A determinant over the integers of the coefficient field suffices. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.SingleReturn
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open Matrix Betti TraceComparison AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj
noncomputable section

section
variable {R : Type} [CommRing R]
def pairWord (T U : Four R) : List Bool → Four R
  | [] => 1
  | b :: w => (if b then T else U) * pairWord T U w

theorem word_map {S : Type} [CommRing S] (f : R →+* S) (T U : Four R) (w : List Bool) :
    f.mapMatrix (pairWord T U w) = pairWord (f.mapMatrix T) (f.mapMatrix U) w := by
  induction w with
  | nil => exact map_one _
  | cons b w ih => cases b <;> simp only [pairWord,Bool.false_eq_true,if_false,if_true,map_mul,ih]

theorem word_det_map {S : Type} [CommRing S] (f : R →+* S) (T U : Four R)
    (a : Fin 16 → List Bool) :
    f (integralGram (pairWord T U ∘ a)).det =
      (integralGram (pairWord (f.mapMatrix T) (f.mapMatrix U) ∘ a)).det := by
  rw [RingHom.map_det]
  congr 1
  ext i j
  change f ((pairWord T U (a j) * pairWord T U (a i)).trace) = _
  rw [AddMonoidHom.map_trace]
  change (f.mapMatrix (pairWord T U (a j) * pairWord T U (a i))).trace = _
  rw [map_mul,word_map,word_map]
  rfl

theorem pair_word_span (T U : Four R) (D : Subalgebra R (Four R))
    (h : T ∈ D) (k : U ∈ D) (w) : pairWord T U w ∈ D := by
  induction w with
  | nil => exact D.one_mem
  | cons b w ih =>
    rw [pairWord]
    exact D.mul_mem (by split <;> assumption) ih

theorem pair_adjoin (T U : Four R) :
    (Algebra.adjoin R (Set.range (pairWord T U))).toSubmodule =
      Submodule.span R (Set.range (pairWord T U)) := by
  have mul (x y : List Bool) : pairWord T U (x++y) = pairWord T U x * pairWord T U y := by
    induction x with
    | nil => simp [pairWord]
    | cons b w ih => rw [List.cons_append,pairWord,pairWord,ih,mul_assoc]
  let W : Submonoid (Four R) := {
    carrier := Set.range (pairWord T U)
    one_mem' := ⟨[],rfl⟩
    mul_mem' := by rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩; exact ⟨x++y,mul x y⟩ }
  rw [Algebra.adjoin_eq_span,show Submonoid.closure (Set.range (pairWord T U)) = W
    from Submonoid.closure_eq W]
  rfl
end

variable {p : ℕ} [Fact p.Prime]
local notation "O" => ℤ_[p]
local notation "K" => ℚ_[p]

def goodDigits (p : ℕ) [Fact p.Prime] (k : ℕ) (T U : Four ℤ_[p]) : Prop :=
  ∃ a : Fin 16 → List Bool, PadicInt.toZModPow k (integralGram (pairWord T U ∘ a)).det ≠ 0

theorem digits_of_pair (T : Four ℤ) (β : ℝ) (pisot : PisotSpec.IsPisotPoly T.charpoly β)
    (det : T.det ≠ 0) (i j : Index) :
    ∃ k, goodDigits p k (T.map (Int.castRingHom O))
      ((T + Matrix.single i j 1).map (Int.castRingHom O)) := by
  let X := T.map (Int.castRingHom O)
  let Y := (T + Matrix.single i j 1).map (Int.castRingHom O)
  let f := algebraMap O K
  let D := Algebra.adjoin K (Set.range (pairWord (f.mapMatrix X) (f.mapMatrix Y)))
  have a : f.mapMatrix X ∈ D := Algebra.subset_adjoin ⟨[true],by simp [pairWord]⟩
  have b : f.mapMatrix Y ∈ D := Algebra.subset_adjoin ⟨[false],by simp [pairWord]⟩
  have hX : f.mapMatrix X = T.map (Int.castRingHom K) := by
    ext u v; change f ((Int.castRingHom O) _) = _; simp
  have hY : f.mapMatrix Y = f.mapMatrix X + Matrix.single i j 1 := by
    ext u v
    change f ((Int.castRingHom O) _) = f ((Int.castRingHom O) _) + _
    simp [Matrix.single_apply,apply_ite]
  have unit : Matrix.single i j (1 : K) ∈ D := by
    rw [hY] at b
    simpa only [add_sub_cancel_left] using D.sub_mem b a
  have nz (u : Index) : (Pi.single u (1 : ℚ) : Index → ℚ) ≠ 0 :=
    fun e => one_ne_zero (α := ℚ) (by simpa using congrFun e u)
  have fullD : D = ⊤ := by
    apply PisotAction.pisot_generates D T β pisot det (hX ▸ a) (nz i) (nz j)
    rw [← single_eq_single_vecMulVec_single]
    simpa using unit
  have sp := pair_adjoin (f.mapMatrix X) (f.mapMatrix Y)
  change D.toSubmodule = _ at sp
  rw [fullD] at sp
  have sel := select_words _ (show Submodule.span K (Set.range (pairWord (f.mapMatrix X)
    (f.mapMatrix Y))) = ⊤ from sp.symm)
  rw [show Fintype.card Index * Fintype.card Index = 16 by simp [Index]] at sel
  obtain ⟨w,hw⟩ := sel
  by_contra bad
  have e : (integralGram (pairWord X Y ∘ w)).det = 0 :=
    PadicInt.ext_of_toZModPow.mp fun k => by
      rw [map_zero]; exact not_not.mp fun nz => bad ⟨k,w,nz⟩
  apply hw
  exact (word_det_map f X Y w).symm.trans (by rw [e,map_zero])

theorem digits_force (T U X Y : Four O) {k : ℕ} (g : goodDigits p k T U)
    (hx : (PadicInt.toZModPow k).mapMatrix X = (PadicInt.toZModPow k).mapMatrix T)
    (hy : (PadicInt.toZModPow k).mapMatrix Y = (PadicInt.toZModPow k).mapMatrix U)
    (D : Subalgebra K (Four K)) (x : X ∈ inside D) (y : Y ∈ inside D) : D = ⊤ := by
  obtain ⟨a,h⟩ := g
  have nz : (integralGram (pairWord X Y ∘ a)).det ≠ 0 := by
    intro e
    apply h
    rw [word_det_map,← hx,← hy,← word_det_map,e,map_zero]
  let f := algebraMap O K
  let V := pairWord (f.mapMatrix X) (f.mapMatrix Y) ∘ a
  have det : (gram V).det ≠ 0 := by
    intro e
    apply nz
    apply FaithfulSMul.algebraMap_injective O K
    rw [word_det_map,map_zero]
    exact e
  apply top_unique
  intro M _
  obtain ⟨c,rfl⟩ := (full V (by simp [Index]) det).2 M
  change (∑ i, c i • V i) ∈ D.toSubmodule
  exact Submodule.sum_mem _ fun i _ => D.toSubmodule.smul_mem _
    (pair_word_span _ _ D x y (a i))
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
