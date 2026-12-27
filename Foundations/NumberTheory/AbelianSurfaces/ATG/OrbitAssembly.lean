import Foundations.NumberTheory.AbelianSurfaces.ATG.RigidFrame
namespace Foundations.NumberTheory.AbelianSurfaces.ATG
open Scalar Scalar.Betti Scalar.ArithmeticDiagram Scalar.Cusp Matrix NumberField
open Classical
noncomputable section

variable {x y : ℝ} {z w : FrameOrbit ℚ} {h : FinitePart ℚ → ℂ}

/-- The orbit value is extended by zero on the other rational frame
orbits. Its value on the chosen orbit is independent of the presentation. -/
def extend (x y : ℝ) (h : FinitePart ℚ → ℂ) (z : FrameOrbit ℚ) (b : FinitePart ℚ) :=
  if hz : Nonempty (Lift x y z) then (Classical.choice hz).eval h b else 0

theorem on_orbit (indep : IndependentPair x y) (law : CentralLaw h)
    (l : Lift x y z) (b : FinitePart ℚ) : extend x y h z b = l.eval h b := by
  rw [extend,dif_pos (show Nonempty (Lift x y z) from ⟨l⟩)]
  exact Lift.independent indep law _ _ _

def Lift.originLift (x y : ℝ) : Lift x y (point (origin x y)) where
  g := 1
  D := 1
  eq := by
    rw [rational_one,Matrix.one_mul,Matrix.mul_one]
    exact origin_frame x y

theorem at_origin (indep : IndependentPair x y) (law : CentralLaw h)
    (b : FinitePart ℚ) : extend x y h (point (origin x y)) b = h b := by
  rw [on_orbit indep law (Lift.originLift x y),Lift.eval]
  change (normMultiplier ℚ (origin x y) / mu 1)^3 / (1 : Plane).det^2 *
    h ((finiteMap ℚ 1)⁻¹ * b) = _
  simp [origin_mult,mu]

def Lift.shift {a : Arch ℚ} (l : Lift x y (point a)) (g : Rational ℚ) :
    Lift x y (point (archMap ℚ g * a)) where
  g := g*l.g
  D := l.D
  eq := by rw [frame_left,l.eq,rational_mul]; simp only [Matrix.mul_assoc]

theorem extend_rational (indep : IndependentPair x y) (law : CentralLaw h)
    (g : Rational ℚ) (a : Arch ℚ) (b : FinitePart ℚ) :
    extend x y h (point (archMap ℚ g * a)) (finiteMap ℚ g * b) =
      extend x y h (point a) b := by
  by_cases ha : Nonempty (Lift x y (point a))
  · obtain ⟨l⟩ := ha
    rw [on_orbit indep law (l.shift g),on_orbit indep law l,Lift.eval,Lift.eval]
    simp only [Lift.shift,mult_left,mu_mul,map_mul,_root_.mul_inv_rev, mul_assoc,inv_mul_cancel_left]
    rw [show ((multiplier ℚ g).val : ℂ) = mu g from rfl, mul_div_mul_left _ _ (mu_ne g)]
  · have no : ¬ Nonempty (Lift x y (point (archMap ℚ g * a))) := by
      rintro ⟨l⟩
      apply ha
      have c := l.shift g⁻¹
      rw [map_inv,inv_mul_cancel_left] at c
      exact ⟨c⟩
    rw [extend,extend,dif_neg no,dif_neg ha]

def Lift.right (l : Lift x y z) (D : Plane) (eq : w.val.1 infinity = z.val.1 infinity * D) :
    Lift x y w where
  g := l.g
  D := l.D * D
  eq := by rw [eq,l.eq,Matrix.mul_assoc]

theorem extend_change (indep : IndependentPair x y) (law : CentralLaw h)
    (z w : FrameOrbit ℚ) (D : InfinitePlace ℚ → Plane) (m : ℂ)
    (eq : ∀ v, w.val.1 v = z.val.1 v * D v) (mult : w.val.2 = z.val.2 * m)
    (b : FinitePart ℚ) :
    extend x y h w b = (m^3 / (∏ v, (D v).det^2)) * extend x y h z b := by
  rw [Fintype.prod_unique, Subsingleton.elim (default : InfinitePlace ℚ) infinity]
  by_cases hz : Nonempty (Lift x y z)
  · obtain ⟨l⟩ := hz
    rw [on_orbit indep law (l.right _ (eq infinity)),on_orbit indep law l,Lift.eval,Lift.eval]
    simp only [Lift.right,mult,det_mul,mul_pow,div_pow]
    simp only [div_eq_mul_inv,_root_.mul_inv_rev]
    ring
  · have no : ¬ Nonempty (Lift x y w) := by
      rintro ⟨l⟩
      have back : z.val.1 infinity = w.val.1 infinity * (D infinity)⁻¹ := by
        rw [eq,Matrix.mul_assoc,Matrix.mul_nonsing_inv _ (frame_factor_unit _ _ _ (eq infinity)),
          Matrix.mul_one]
      exact hz ⟨l.right _ back⟩
    rw [extend,extend,dif_neg no,dif_neg hz,mul_zero]

/-- Rational descent and weight two on the original frame bundle. -/
def extendSection (K : Subgroup (FinitePart ℚ)) (indep : IndependentPair x y)
    (law : CentralLaw h) (fixed : ∀ b k, k ∈ K → h (b*k) = h b) : sections K := by
  refine ⟨extend x y h,extend_rational indep law,?_,extend_change indep law⟩
  intro z b k hk
  by_cases hz : Nonempty (Lift x y z)
  · obtain ⟨l⟩ := hz
    rw [on_orbit indep law l,on_orbit indep law l,Lift.eval,Lift.eval,
      ← mul_assoc _ b k,fixed _ k hk]
  · rw [extend,extend,dif_neg hz,dif_neg hz]


variable (K : Subgroup (FinitePart ℚ)) {I : Type} (t : I → FinitePart ℚ)
  [∀ i, Fintype (Sheets K (t i))] (c : I → ℂ)

/-- The finite-adelic part retains the rational scalar and level laws. -/
def FiniteProfile (h : FinitePart ℚ → ℂ) : Prop :=
  CentralLaw h ∧ (∀ b k, k ∈ K → h (b*k) = h b) ∧
    ∀ i b, (∑ j, h (b * move K t i j)) = c i * h b

theorem extend_hecke (indep : IndependentPair x y) (profile : FiniteProfile K t c h) (i : I) :
    sectionHecke K (t i) (extendSection K indep profile.1 profile.2.1) =
      c i • extendSection K indep profile.1 profile.2.1 := by
  apply Subtype.ext
  funext z b
  rw [single_action K t i]
  change (∑ j, extend x y h z (b * move K t i j)) = c i * extend x y h z b
  by_cases hz : Nonempty (Lift x y z)
  · obtain ⟨l⟩ := hz
    simp only [on_orbit indep profile.1 l,Lift.eval]
    have eq (j : Fin (sheetCount K t i)) :
        (finiteMap ℚ l.g)⁻¹ * (b * move K t i j) =
          (finiteMap ℚ l.g)⁻¹ * b * move K t i j := (mul_assoc _ _ _).symm
    simp only [eq,← Finset.mul_sum,profile.2.2]
    ring
  · simp [extend,hz]

/-- The frame is fixed before choosing any finite-place data, level,
eigenvalues or place indices. Every profile has exactly its original
values on that frame after extension. -/
theorem marked_extension (indep : IndependentPair x y) (profile : FiniteProfile K t c h) :
    ∃ f : sections K, f.val (point (origin x y)) = h ∧
      ∀ i, sectionHecke K (t i) f = c i • f :=
  ⟨extendSection K indep profile.1 profile.2.1,funext (at_origin indep profile.1),
    extend_hecke K t c indep profile⟩

theorem restrict_finite (f : sections K)
    (eig : ∀ i, sectionHecke K (t i) f = c i • f) (a : Arch ℚ) :
    FiniteProfile K t c (f.val (point a)) := by
  refine ⟨scalar_action f a,f.property.2.1 _,fun i b => ?_⟩
  rw [← single_action K t i f,eig]
  rfl

/-- Exact algebraic occurrence over the rationals needs no search over
archimedean frames. This statement concerns the algebraic space of sections. -/
theorem profile_iff :
    (∃ h : FinitePart ℚ → ℂ, h ≠ 0 ∧ FiniteProfile K t c h) ↔
      ∃ f : sections K, adelic K f ≠ 0 ∧
        (∀ i, sectionHecke K (t i) f = c i • f) ∧ ∃ J, realizes K f J := by
  constructor
  · rintro ⟨h,nz,profile⟩
    obtain ⟨x,y,indep⟩ := exists_pair
    obtain ⟨f,read,eig⟩ := marked_extension K t c indep profile
    have live : adelic K f ≠ 0 := by
      intro zero
      apply nz
      rw [← read]
      exact funext fun b => congrFun zero (origin x y,b)
    exact ⟨f,live,eig,section_constituent K f (fun e => live (by rw [e,map_zero]))⟩
  · rintro ⟨f,nz,eig,_⟩
    obtain ⟨g,live⟩ := Function.ne_iff.mp nz
    exact ⟨_,fun e => live (congrFun e g.2),restrict_finite K t c f eig g.1⟩

theorem fixed_frame_iff (indep : IndependentPair x y) :
    (∃ z b, FiniteTables K t c z b) ↔
      ∃ b, FiniteTables K t c (point (origin x y)) b := by
  refine ⟨?_,fun ⟨b,hb⟩ => ⟨_,b,hb⟩⟩
  rintro ⟨z,b,pass⟩
  obtain ⟨f,nz,eig⟩ := (marked_iff K t c z b).mp ((tables_iff K t c z b).mp pass)
  obtain ⟨_,a,rfl⟩ := z
  obtain ⟨w,read,all⟩ := marked_extension K t c indep (restrict_finite K t c f eig a)
  refine ⟨b,(tables_iff K t c _ b).mpr ((marked_iff K t c _ b).mpr ⟨w,?_,all⟩)⟩
  rw [read]
  exact nz


theorem scalar_finite_central (g : Rational ℚ) (r : ℚ)
    (sc : (standard ℚ g).val = r • (1 : Four ℚ)) :
    finiteMap ℚ g ∈ Subgroup.center (FinitePart ℚ) := by
  rw [Subgroup.mem_center_iff]
  intro u
  apply Subtype.ext
  apply Prod.ext
  · apply Units.ext
    have e : (standard _ (finiteMap ℚ g)).val =
        (algebraMap ℚ (IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ) r) • (1 : Four (IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)) := by
      change (standard ℚ g).val.map (algebraMap ℚ (IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)) = _
      rw [sc]
      ext i j
      by_cases eq : i = j
      · simp [eq]
      · simp [eq]
    change (standard _ u).val * (standard _ (finiteMap ℚ g)).val =
        (standard _ (finiteMap ℚ g)).val * (standard _ u).val
    rw [e,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,Matrix.one_mul]
  · exact mul_comm _ _

theorem shift_profile (P : FiniteProfile K t c h) (u : FinitePart ℚ) :
    FiniteProfile K t c (fun b => h (u*b)) := by
  refine ⟨?_,?_,?_⟩
  · intro g r scalar b
    have comm := Subgroup.mem_center_iff.mp (scalar_finite_central g r scalar) u
    change h (u*b) = _ * h (u*(finiteMap ℚ g*b))
    rw [← mul_assoc,comm,mul_assoc]
    exact P.1 g r scalar (u*b)
  · intro b k hk
    change h (u*(b*k)) = h (u*b)
    rw [← mul_assoc,P.2.1 _ _ hk]
  · intro i b
    simp only [← mul_assoc]
    exact P.2.2 i (u*b)

/-- Both coordinates of the mark can be fixed before the surface or
the level is specified. -/
theorem fixed_mark_iff (indep : IndependentPair x y) :
    (∃ z b, FiniteTables K t c z b) ↔ FiniteTables K t c (point (origin x y)) 1 := by
  refine ⟨?_,fun pass => ⟨_,_,pass⟩⟩
  rintro ⟨z,b,pass⟩
  obtain ⟨f,nz,eig⟩ := (marked_iff K t c z b).mp ((tables_iff K t c z b).mp pass)
  obtain ⟨_,a,rfl⟩ := z
  obtain ⟨w,read,all⟩ := marked_extension K t c indep
    (shift_profile K t c (restrict_finite K t c f eig a) b)
  refine (tables_iff K t c _ 1).mpr ((marked_iff K t c _ 1).mpr ⟨w,?_,all⟩)
  simp only [read,mul_one]
  exact nz
end
end Foundations.NumberTheory.AbelianSurfaces.ATG

