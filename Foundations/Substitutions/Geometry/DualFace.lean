import Mathlib
import Foundations.Spectral.PerronCoordinate

/-! Integral dual faces and their stable Perron anchors. -/

namespace Foundations.Substitutions.Geometry

open Foundations.Spectral
open Foundations.WordSubstitution

variable {A : Type*} [Fintype A] [DecidableEq A]

@[ext] structure DualFace (A : Type*) where
  anchor : A → ℤ
  label : A

def DualFace.stableAnchor {σ : Substitution A}
    (P : PerronData σ) (F : DualFace A) : A → ℝ :=
  P.prs (fun a => (F.anchor a : ℝ))

def DualFace.translate (v : A → ℤ) (F : DualFace A) : DualFace A :=
  ⟨v + F.anchor, F.label⟩

theorem DualFace.stableAnchor_translate {σ : Substitution A}
    (P : PerronData σ) (v : A → ℤ) (F : DualFace A) :
    (F.translate v).stableAnchor P =
      P.prs (fun a => (v a : ℝ)) + F.stableAnchor P := by
  unfold DualFace.stableAnchor DualFace.translate
  rw [show (fun a => ((v + F.anchor) a : ℝ)) =
      (fun a => (v a : ℝ)) + (fun a => (F.anchor a : ℝ)) by
        funext a; simp]
  exact perronData_prs_add P _ _

end Foundations.Substitutions.Geometry
