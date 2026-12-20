/- Ravel Project, various models
The middle-column model of prop:scalar-two-taylor-return after cancellation
of contractible pairs. The compact differential and face matrix live
on the actual jet. No evaluation of the differential off that jet. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.Assembly
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.ArithmeticDiagram
open Matrix
variable {R F K T V W L Q Z : Type} [CommRing R] [CommRing F] [Field K]
    [Fintype V] [DecidableEq V] [Fintype W] [Fintype Q]

section
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y]

def middle (D : X →+ Y) : Resolution X Y where
  M := X
  X := X
  Y := Y
  prev := 0
  d := D
  cycles := ⊤
  chain := by simp
  square := by simp
  FM := fun _ => ⊥
  FX := fun _ => ⊥
  FY := fun j => if j ≤ 1 then ⊤ else ⊥
  decM := antitone_const
  decX := antitone_const
  stop := 2
  length := by decide
  lastX := rfl
  lastY := by simp
  seed := AddMonoidHom.id _
  top := AddMonoidHom.id _
  detect := AddMonoidHom.id _
  top_seed _ := rfl
  top_zero _ := by simp
  initial := by simp
  degree_n := by
    intro j _ _ x hx _
    exact ⟨0,by simp,by simpa using hx⟩
  degree_succ := by
    intro j lo hi y _ _ eq
    have hy : y = 0 := eq (by omega)
    exact ⟨0,by simp,by simp [hy]⟩
end

def singletonRows (s : T → Matrix W W R) (d : W × W) (t : T) := s t d.1 d.2

def weightRows (a : T → Matrix V V R) (h : L → Matrix V V R)
    (d : L × V) (t : T × V) := (h d.1 * a t.1) d.2 t.2

def outputRows (a : T → Matrix V V R) (o : Matrix Q V R)
    (b : Q) (t : T × V) := (o * a t.1) b t.2

def faces (e : L → Matrix Z Q F) : (Q → F) →+ (L → Z → F) where
  toFun x l := e l *ᵥ x
  map_zero' := by funext l; exact mulVec_zero _
  map_add' x y := by funext l; exact mulVec_add _ _ _

/-- The face square can have an error through the compact arrow.
It vanishes on cycles. -/
def build (φ : R →+* F) (a : T → Matrix V V R) (s : T → Matrix W W R)
    (h : L → Matrix V V R) (o : Matrix Q V R)
    (D : Matrix W V F) (u : L → Matrix W W F)
    (e : L → Matrix Z Q F) (r : L → Matrix Z V F) (b : L → Matrix Z W F)
    (inter : ∀ t, D * (a t).map φ = (s t).map φ * D)
    (up : ∀ l, D * (h l).map φ = u l * D)
    (edge : ∀ l, e l * o.map φ = r l * (h l).map φ + b l * D) :
    Diagram (singletonRows s) (weightRows a h) (outputRows a o) φ (faces e) where
  tests t := ((a t).map φ).mulVecLin
  singletons t := ((s t).map φ).mulVecLin
  gen j := Pi.single j 1
  resolution := middle D.mulVecLin.toAddMonoidHom
  linear := D.mulVecLin
  leading _ := rfl
  inter t x := by
    change D *ᵥ ((a t).map φ *ᵥ x) = (s t).map φ *ᵥ D *ᵥ x
    rw [mulVec_mulVec,inter,← mulVec_mulVec]
  entries _ _ _ := rfl
  weight l := ((h l).map φ).mulVecLin
  horizontal t j l k := by
    change ((h l).map φ *ᵥ (a t).map φ *ᵥ Pi.single j 1) k = φ ((h l * a t) k j)
    rw [mulVec_mulVec,← Matrix.map_mul,mulVec_single]
    simp only [Pi.smul_apply,MulOpposite.op_one,one_smul,Matrix.map_apply,Matrix.col_apply]
  out := (o.map φ).mulVecLin
  outEntry t j i := by
    change (o.map φ *ᵥ (a t).map φ *ᵥ Pi.single j 1) i = φ ((o * a t) i j)
    rw [mulVec_mulVec,← Matrix.map_mul,mulVec_single]
    simp only [Pi.smul_apply,MulOpposite.op_one,one_smul,Matrix.map_apply,Matrix.col_apply]
  up l := ((h l).map φ).mulVecLin.toAddMonoidHom
  closedUp l x hx := by
    change V → F at x
    change D *ᵥ x = 0 at hx
    change D *ᵥ (h l).map φ *ᵥ x = 0
    rw [mulVec_mulVec,up,← mulVec_mulVec,hx,mulVec_zero]
  topUp _ _ _ := rfl
  finite := (o.map φ).mulVecLin.toAddMonoidHom
  includeQ := AddMonoidHom.id _
  readout l := (r l).mulVecLin.toAddMonoidHom
  square _ _ := rfl
  edge l x hx := by
    change V → F at x
    change D *ᵥ x = 0 at hx
    change e l *ᵥ o.map φ *ᵥ x = r l *ᵥ (h l).map φ *ᵥ x
    rw [mulVec_mulVec,edge,add_mulVec,← mulVec_mulVec,← mulVec_mulVec,hx,mulVec_zero,add_zero]
  kills l m := mulVec_zero _

end Foundations.NumberTheory.AbelianSurfaces.Scalar.ArithmeticDiagram
