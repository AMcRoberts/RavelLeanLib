/- Ravel Project, various models
Archimedean compact type for prop:classical-section-spin.
Restrict the standard action to the i-eigenspace of J and take
the square of its determinant at every infinite place. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.BettiDomain
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Betti
open Matrix NumberField
noncomputable section

abbrev Plane := Matrix (Fin 2) (Fin 2) ℂ
abbrev Frame := Matrix Index (Fin 2) ℂ
def basisFrame : Frame := fromRows (Complex.I • (1 : Plane)) (1 : Plane)
def bottom (P : Frame) : Plane := P.submatrix Sum.inr id

theorem bottom_basis (D : Plane) : bottom (basisFrame * D) = D := by
  rw [basisFrame,fromRows_mul,one_mul]
  rfl

theorem complex_structure :
    Matrix.J (Fin 2) ℂ * basisFrame = Complex.I • basisFrame := by
  rw [Matrix.J,basisFrame,fromBlocks_mul_fromRows]
  simp only [Matrix.zero_mul,zero_add,Matrix.neg_mul,one_mul,add_zero]
  ext i j
  cases i <;> simp [← mul_assoc,Complex.I_mul_I]

theorem frame_unique (P : Frame) (hp : Matrix.J (Fin 2) ℂ * P = Complex.I • P) :
    P = basisFrame * bottom P := by
  let T : Plane := P.submatrix Sum.inl id
  have split : P = fromRows T (bottom P) := by
    ext i j; cases i <;> rfl
  have h : T = Complex.I • bottom P := by
    have e := congrArg bottom hp
    conv_lhs at e => rw [split,Matrix.J,fromBlocks_mul_fromRows,one_mul,Matrix.zero_mul,Matrix.zero_mul,add_zero]
    exact e
  rw [basisFrame,fromRows_mul,Matrix.smul_mul,one_mul]
  exact split.trans (by rw [h])

variable {R : Type} [CommRing R] (ι : R →+* ℂ)

def atPlace (g : GSp R) : Four ℂ := (standard R g).val.map ι

theorem atPlace_mul (g h : GSp R) : atPlace ι (g*h) = atPlace ι g * atPlace ι h := by
  unfold atPlace
  rw [map_mul,Units.val_mul,Matrix.map_mul]

def compactMatrix (k : compactModCenter R) : Plane :=
  bottom (atPlace ι k.val * basisFrame)

theorem compact_action (k : compactModCenter R) :
    atPlace ι k.val * basisFrame = basisFrame * compactMatrix ι k := by
  apply frame_unique
  have h : (standard R k.val).val * Matrix.J (Fin 2) R =
      Matrix.J (Fin 2) R * (standard R k.val).val := k.property
  have e := congrArg (fun M : Four R => M.map ι) h
  rw [Matrix.map_mul,Matrix.map_mul,Matrix.map_J] at e
  rw [← Matrix.mul_assoc,atPlace,← e,Matrix.mul_assoc,complex_structure,Matrix.mul_smul]

theorem compact_one : compactMatrix ι 1 = 1 := by
  have e : atPlace ι (1 : GSp R) = 1 := by
    unfold atPlace
    rw [map_one,Units.val_one]
    exact map_one ι.mapMatrix
  change bottom (atPlace ι 1 * basisFrame) = _
  rw [e,Matrix.one_mul]
  rfl

theorem compact_mul (g h : compactModCenter R) :
    compactMatrix ι (g*h) = compactMatrix ι g * compactMatrix ι h := by
  change bottom (atPlace ι (g.val*h.val) * basisFrame) = _
  rw [atPlace_mul,Matrix.mul_assoc,compact_action,← Matrix.mul_assoc,compact_action,
    Matrix.mul_assoc,bottom_basis]

def detTwo (k : compactModCenter R) : ℂ := (compactMatrix ι k).det ^ 2

theorem detTwo_mul (g h : compactModCenter R) : detTwo ι (g*h) = detTwo ι g * detTwo ι h := by
  rw [detTwo,compact_mul,det_mul,mul_pow]; rfl

theorem detTwo_ne (g : compactModCenter R) : detTwo ι g ≠ 0 := by
  have e := detTwo_mul ι g g⁻¹
  rw [mul_inv_cancel,show detTwo ι 1 = 1 by simp [detTwo,compact_one]] at e
  exact left_ne_zero_of_mul (e ▸ one_ne_zero)

variable {F : Type} [Field F] [NumberField F]
abbrev Stabilizer (F : Type) [Field F] := ↥(compactModCenter (InfiniteAdeleRing F))

def infiniteRead (v : InfinitePlace F) : InfiniteAdeleRing F →+* ℂ :=
  (InfinitePlace.Completion.extensionEmbedding v).comp (Pi.evalRingHom _ v)

def parallelTwo (F : Type) [Field F] [NumberField F] : Stabilizer F →* ℂ where
  toFun k := ∏ v : InfinitePlace F, detTwo (infiniteRead v) k
  map_one' := by simp [detTwo,compact_one]
  map_mul' g h := by simp only [detTwo_mul,Finset.prod_mul_distrib]

theorem parallelTwo_ne (k : Stabilizer F) : parallelTwo F k ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ _ => detTwo_ne _ _

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Betti
