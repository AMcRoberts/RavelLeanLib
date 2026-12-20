/- Ravel Project, various models
Uniqueness of all dominant radial readings from the four shifts at every
place. No density, purity, or simplicity of roots is used. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.ChamberRecursion
import Foundations.NumberTheory.AbelianSurfaces.Scalar.OrbitSpectrum
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Radial
open scoped Classical
noncomputable section
variable {Ω K : Type} [CommRing K]

def Dominant (x : Profile Ω) := ∀ v, Monotone (x v)

theorem zero_crossing (P : Ω → Polynomial K) (x : Profile Ω) (v : Ω)
    (h : Monotone (x v)) (S : Finset (Fin 4)) (bad : ¬ Monotone (advance S (x v))) :
    system P (changeAt x v S) = 0 := by
  rw [system,changeAt,global_split _ (fun w => canonical_origin (P w)),collision _ h S bad,zero_mul]

theorem determine (f g : Profile Ω → K) (a : Ω → ℕ → K)
    (base : f 0 = g 0)
    (law : ∀ x, Dominant x → ∀ v r, r ≤ 4 →
      operator v r f x = a v r * f x ∧ operator v r g x = a v r * g x)
    (boundary : ∀ x, Dominant x → ∀ v S, ¬ Monotone (advance S (x v)) →
      f (changeAt x v S) = g (changeAt x v S)) :
    ∀ x, Dominant x → f x = g x := by
  intro x
  induction x using (measure (fun x : Profile Ω => x.support.card)).wf.induction with
  | h x ih =>
    intro hx
    by_cases h : x = 0
    · subst x; exact base
    obtain ⟨v,hv⟩ := Finsupp.support_nonempty_iff.mpr h
    have initial : f (x.update v 0) = g (x.update v 0) := by
      apply ih
      · change (x.update v 0).support.card < x.support.card
        rw [Finsupp.support_update_zero]
        exact Finset.card_erase_lt_of_mem hv
      · intro w
        rw [Finsupp.update_apply]
        split
        · exact monotone_const
        · exact hx w
    have update (n : Exponents) (hn : Monotone n) : Dominant (x.update v n) := by
      intro w
      rw [Finsupp.update_apply]
      split
      · exact hn
      · exact hx w
    have step (n : Exponents) (S : Finset (Fin 4)) :
        changeAt (x.update v n) v S = x.update v (advance S n) := by
      simp [changeAt,Finsupp.update_apply]
    have u := local_unique (fun n => f (x.update v n)) (fun n => g (x.update v n))
      (a v) initial
    have common : ∀ n, Monotone n → f (x.update v n) = g (x.update v n) := by
      apply u
      · intro n hn r hr
        have e := law _ (update n hn) v r hr
        simp only [operator,LinearMap.coe_mk,AddHom.coe_mk,step] at e
        exact e
      · intro n hn S bad
        have e := boundary _ (update n hn) v S (by simpa [Finsupp.update_apply] using bad)
        rwa [step] at e
    simpa only [Finsupp.update_self] using common (x v) (hx v)

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Radial
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open Radial Matrix CategoryTheory AlgebraicGeometry Betti
open scoped CategoryTheory.MonObj Classical
noncomputable section
variable (A : Variety) [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
    {p : ℕ} [Fact p.Prime] (b : Module.Basis Index ℤ_[p] (Integral A p))
    {F : Type} [Field F] [NumberField F] (bad : Finset (Place F))

theorem spin_determined (W : Profile (Away F p bad) → ℂ)
    (base : W 0 = 1)
    (equations : ∀ x, Dominant x → ∀ v r, r ≤ 4 →
      operator v r W x = ((-1:ℂ)^r * (spinFactor A b bad v).coeff (4-r)) * W x)
    (boundary : ∀ x, Dominant x → ∀ v S, ¬ Monotone (advance S (x v)) →
      W (changeAt x v S) = 0) :
    ∀ x, Dominant x → W x = Radial.system (spinFactor A b bad) x := by
  apply determine W _ (fun v r => (-1:ℂ)^r * (spinFactor A b bad v).coeff (4-r))
    (base.trans (system_unit _).symm)
  · intro x hx v r hr
    exact ⟨equations x hx v r hr,congrFun (spectrum_spin A b bad v r hr) x⟩
  · intro x hx v S h
    rw [boundary x hx v S h,zero_crossing _ x v (hx v) S h]
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
