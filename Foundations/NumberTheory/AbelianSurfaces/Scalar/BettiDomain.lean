/- Ravel Project, various models
The group and symmetric domain in prop:native-regular-betti-sources.
The multiplier is retained in the coordinates, including under base change. -/
import Mathlib

namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Betti
open Matrix NumberField IsDedekindDomain
open scoped NumberField.AdeleRing

abbrev Index := Fin 2 ⊕ Fin 2
abbrev Four (R : Type) := Matrix Index Index R

variable {R S : Type} [CommRing R] [CommRing S]

def similitudes (R : Type) [CommRing R] : Subgroup ((Four R)ˣ × Rˣ) where
  carrier := {p | p.1.valᵀ * Matrix.J (Fin 2) R * p.1.val =
    p.2.val • Matrix.J (Fin 2) R}
  one_mem' := by change (1 : Four R)ᵀ * _ * 1 = (1:R) • _; simp
  mul_mem' := by
    rintro ⟨A,a⟩ ⟨B,b⟩ ha hb
    change A.valᵀ * _ * A.val = a.val • Matrix.J (Fin 2) R at ha
    change B.valᵀ * _ * B.val = b.val • Matrix.J (Fin 2) R at hb
    change (A.val * B.val)ᵀ * _ * (A.val * B.val) = (a.val * b.val) • Matrix.J (Fin 2) R
    rw [transpose_mul]
    calc
      _ = B.valᵀ * (A.valᵀ * Matrix.J (Fin 2) R * A.val) * B.val := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [ha,mul_smul_comm,smul_mul_assoc,hb,mul_smul]
  inv_mem' := by
    rintro ⟨A,a⟩ h
    let B : Four R := ↑A⁻¹
    let J := Matrix.J (Fin 2) R
    change A.valᵀ * J * A.val = a.val • J at h
    change Bᵀ * J * B = (↑a⁻¹ : R) • J
    have e := congrArg (fun Y : Four R => Bᵀ * Y * B) h
    change Bᵀ * (A.valᵀ * J * A.val) * B = Bᵀ * (a.val • J) * B at e
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,← transpose_mul,
      show A.val * B = 1 from A.mul_inv,transpose_one,one_mul,Matrix.mul_assoc,
      show A.val * B = 1 from A.mul_inv,mul_one,mul_smul_comm,smul_mul_assoc] at e
    conv_rhs => rw [e,smul_smul,Units.inv_mul,one_smul]

abbrev GSp (R : Type) [CommRing R] := ↥(similitudes R)

def standard (R : Type) [CommRing R] : GSp R →* (Four R)ˣ :=
  (MonoidHom.fst _ _).comp (similitudes R).subtype

def multiplier (R : Type) [CommRing R] : GSp R →* Rˣ :=
  (MonoidHom.snd _ _).comp (similitudes R).subtype

def baseChange (f : R →+* S) : GSp R →* GSp S where
  toFun g := ⟨(Units.map f.mapMatrix.toMonoidHom g.val.1, Units.map f.toMonoidHom g.val.2),by
    have e := congrArg (fun X : Four R => X.map f) g.property
    rw [Matrix.map_mul,Matrix.map_mul,Matrix.transpose_map,Matrix.map_J] at e
    change (g.val.1.val.map f)ᵀ * Matrix.J (Fin 2) S * g.val.1.val.map f =
      f g.val.2.val • Matrix.J (Fin 2) S
    rw [e,← Matrix.map_J (Fin 2) f]
    ext i j
    simp only [Matrix.map_apply,Matrix.smul_apply,smul_eq_mul,map_mul]⟩
  map_one' := by apply Subtype.ext; exact Prod.ext (map_one _) (map_one _)
  map_mul' g h := by apply Subtype.ext; exact Prod.ext (map_mul _ _ _) (map_mul _ _ _)

/-- Stabilizer of the standard compatible complex structure. Keeping
all similitudes in the ambient group retains the components. -/
def compactModCenter (R : Type) [CommRing R] : Subgroup (GSp R) where
  carrier := {g | Commute (standard R g).val (Matrix.J (Fin 2) R)}
  one_mem' := by change Commute (standard R 1).val _; rw [map_one]; exact Commute.one_left _
  mul_mem' := by
    intro g h hg hh
    change Commute (standard R (g*h)).val _
    rw [map_mul]
    exact Commute.mul_left hg hh
  inv_mem' := by
    intro g h
    change Commute (standard R g⁻¹).val _
    rw [map_inv]
    change (standard R g).val * Matrix.J (Fin 2) R = _ at h
    apply (standard R g).isUnit.mul_right_inj.mp
    rw [← Matrix.mul_assoc,Units.mul_inv,one_mul,← Matrix.mul_assoc,h,
      Matrix.mul_assoc,Units.mul_inv,mul_one]

noncomputable section
variable (F : Type) [Field F] [NumberField F]
abbrev Rational := GSp F
abbrev Arch := GSp (InfiniteAdeleRing F)
abbrev FinitePart := GSp 𝔸ᶠ[F]
abbrev Domain := Arch F ⧸ compactModCenter (InfiniteAdeleRing F)
def archMap : Rational F →* Arch F := baseChange (algebraMap F _)
def finiteMap : Rational F →* FinitePart F := baseChange (algebraMap F _)




end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Betti
