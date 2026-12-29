import Foundations.NumberTheory.AbelianSurfaces.ATG.FrameTransport
namespace Foundations.NumberTheory.AbelianSurfaces.ATG
open Scalar Scalar.Betti Scalar.ArithmeticDiagram Scalar.Cusp Matrix NumberField
open Classical
noncomputable section

variable {x y : ℝ} {z w : FrameOrbit ℚ} {h : FinitePart ℚ → ℂ}

/-- Resolve the source once per orbit, before the finite argument or
Hecke word is chosen. All descendants use the same profile. -/
def extend (x y : ℝ) (h : FinitePart ℚ → ℂ) (z : FrameOrbit ℚ) (b : FinitePart ℚ) :=
  let a := point (origin x y)
  let p : Presentation (source a z) z := Classical.choice (source_mem a z)
  p.eval (profileAt (source a z) h) b

theorem extend_at {u : FrameOrbit ℚ} (e : source (point (origin x y)) z = u)
    (p : Presentation u z) (b : FinitePart ℚ) :
    extend x y h z b = p.eval (profileAt u h) b := by
  subst u
  exact (profileAt_mem _ h).2 z _ p b

theorem on_orbit (indep : IndependentPair x y) (law : CentralLaw h)
    (l : Lift x y z) (b : FinitePart ℚ) : extend x y h z b = l.eval h b := by
  let p := Presentation.ofLift l
  rw [extend_at (source_at p) p,profileAt_value (consistent_mark indep law)]
  rfl

/-- Every finite right-translation equation is transported exactly,
including signed combinations and repeated indices. -/
theorem extend_relation (x y : ℝ) {I : Type} [Fintype I]
    (t : I → FinitePart ℚ) (a : I → ℂ) (c : ℂ)
    (rel : ∀ b, ∑ i, a i * h (b*t i) = c * h b) (z : FrameOrbit ℚ) (b : FinitePart ℚ) :
    ∑ i, a i * extend x y h z (b*t i) = c * extend x y h z b := by
  let u := source (point (origin x y)) z
  let p : Presentation u z := Classical.choice (source_mem _ _)
  have eq := relation_transport t a c h (profileAt u h) (profileAt_mem u h).1 rel
  let r := (z.val.2 / mu p.g)^3 / p.D.det^2
  let w := (finiteMap ℚ p.g)⁻¹ * b
  have term (i : I) : a i * extend x y h z (b*t i) =
      r * (a i * profileAt u h (w*t i)) := by
    rw [extend_at (u := u) rfl p,Presentation.eval,← mul_assoc _ b (t i)]
    exact mul_left_comm _ _ _
  rw [Finset.sum_congr rfl (fun i _ => term i),← Finset.mul_sum,eq,
    extend_at (u := u) rfl p,Presentation.eval]
  exact mul_left_comm _ _ _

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

theorem transport_rational (x y : ℝ) (h : FinitePart ℚ → ℂ)
    (g : Rational ℚ) (a : Arch ℚ) (b : FinitePart ℚ) :
    extend x y h (point (archMap ℚ g * a)) (finiteMap ℚ g * b) =
      extend x y h (point a) b := by
  let m := point (origin x y)
  let u := source m (point a)
  let p : Presentation u (point a) := Classical.choice (source_mem _ _)
  have e := source_eq m ((Presentation.refl (point a)).shift g)
  rw [extend_at e (p.shift g),extend_at (u := u) rfl p,Presentation.eval,Presentation.eval]
  simp only [Presentation.shift,mult_left,mu_mul,map_mul,_root_.mul_inv_rev,mul_assoc,
    inv_mul_cancel_left]
  rw [show ((multiplier ℚ g).val : ℂ) = mu g from rfl,mul_div_mul_left _ _ (mu_ne g)]

theorem extend_rational (_indep : IndependentPair x y) (_law : CentralLaw h)
    (g : Rational ℚ) (a : Arch ℚ) (b : FinitePart ℚ) :
    extend x y h (point (archMap ℚ g * a)) (finiteMap ℚ g * b) =
      extend x y h (point a) b := transport_rational x y h g a b

def Lift.right (l : Lift x y z) (D : Plane) (eq : w.val.1 infinity = z.val.1 infinity * D) :
    Lift x y w where
  g := l.g
  D := l.D * D
  eq := by rw [eq,l.eq,Matrix.mul_assoc]

theorem extend_change (_indep : IndependentPair x y) (_law : CentralLaw h)
    (z w : FrameOrbit ℚ) (D : InfinitePlace ℚ → Plane) (m : ℂ)
    (eq : ∀ v, w.val.1 v = z.val.1 v * D v) (mult : w.val.2 = z.val.2 * m)
    (b : FinitePart ℚ) :
    extend x y h w b = (m^3 / (∏ v, (D v).det^2)) * extend x y h z b := by
  rw [Fintype.prod_unique, Subsingleton.elim (default : InfinitePlace ℚ) infinity]
  let a := point (origin x y)
  let u := source a z
  let p : Presentation u z := Classical.choice (source_mem _ _)
  have e := source_eq a ((Presentation.refl z).right _ (eq infinity))
  rw [extend_at e (p.right _ (eq infinity)),extend_at (u := u) rfl p,
    Presentation.eval,Presentation.eval]
  simp only [Presentation.right,mult,det_mul,mul_pow,div_pow]
  simp only [div_eq_mul_inv,_root_.mul_inv_rev]
  ring

/-- Rational descent and weight two on the original frame bundle. -/
def extendSection (K : Subgroup (FinitePart ℚ)) (indep : IndependentPair x y)
    (law : CentralLaw h) (fixed : ∀ b k, k ∈ K → h (b*k) = h b) : sections K := by
  refine ⟨extend x y h,extend_rational indep law,?_,extend_change indep law⟩
  intro z b k hk
  have rel (a : FinitePart ℚ) : ∑ _i : Unit, (1 : ℂ) * h (a*k) = 1 * h a := by
    rw [Fintype.sum_unique,fixed _ _ hk]
  simpa only [Fintype.sum_unique,one_mul] using
    extend_relation x y (fun _ : Unit => k) (fun _ => 1) 1 rel z b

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
  simpa only [one_mul] using
    extend_relation x y (h := h) (move K t i) (fun _ => 1) (c i)
      (fun a => by simpa only [one_mul] using profile.2.2 i a) z b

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

