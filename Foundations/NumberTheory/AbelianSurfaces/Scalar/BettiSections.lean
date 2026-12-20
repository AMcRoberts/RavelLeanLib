/- Ravel Project, various models
Parallel weight-two frame sections and their adelization.
These spaces impose the algebraic transformation laws. Holomorphy
and extension at the boundary are separate analytic conditions. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.BettiWeight
import Foundations.NumberTheory.AbelianSurfaces.Scalar.BettiAdelization
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Betti
open NumberField Matrix
noncomputable section

variable {F : Type} [Field F] [NumberField F]

def normMultiplier (F : Type) [Field F] [NumberField F] : Arch F →* ℂ where
  toFun g := ∏ v : InfinitePlace F, infiniteRead v (multiplier _ g).val
  map_one' := by simp
  map_mul' a b := by simp [Finset.prod_mul_distrib]

/-- For the frame (i I, I) the bottom block is Ci + D.
Sections use the inverse square on a right basis change.
The cubic multiplier gives the scalar-square central normalization. -/
def weight (F : Type) [Field F] [NumberField F] : Stabilizer F →* ℂ where
  toFun k := (normMultiplier F k.val)^3 / parallelTwo F k
  map_one' := by simp
  map_mul' g h := by
    rw [Subgroup.coe_mul,map_mul,mul_pow,map_mul]
    exact mul_div_mul_comm _ _ _ _

theorem weight_on_derived (k : Stabilizer F) (h : multiplier _ k.val = 1) :
    weight F k = (parallelTwo F k)⁻¹ := by
  change (∏ v, infiniteRead v (multiplier _ k.val).val)^3 / parallelTwo F k = _
  simp [h]

theorem weight_scalar (k : Stabilizer F) (c : InfinitePlace F → ℂ)
    (nc : ∀ v, c v ≠ 0)
    (hc : ∀ v, compactMatrix (infiniteRead v) k = c v • (1 : Plane))
    (hm : ∀ v, infiniteRead v (multiplier _ k.val).val = c v ^ 2) :
    weight F k = ∏ v, c v ^ 2 := by
  change (∏ v, infiniteRead v (multiplier _ k.val).val)^3 /
    (∏ v, detTwo (infiniteRead v) k) = _
  rw [← Finset.prod_pow]
  rw [← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro v _
  rw [detTwo,hc,hm,det_smul,Fintype.card_fin,det_one,mul_one]
  apply (div_eq_iff (pow_ne_zero 2 (pow_ne_zero 2 (nc v)))).mpr
  ring

def movingFrame (a : Arch F) (v : InfinitePlace F) : Frame :=
  atPlace (infiniteRead v) a * basisFrame

omit [NumberField F] in
theorem frame_change (a : Arch F) (k : Stabilizer F) (v : InfinitePlace F) :
    movingFrame (a*k.val) v = movingFrame a v * compactMatrix (infiniteRead v) k := by
  rw [movingFrame,atPlace_mul,Matrix.mul_assoc,compact_action,← Matrix.mul_assoc]
  rfl

def framed (a : Arch F) : (InfinitePlace F → Frame) × ℂ :=
  (movingFrame a,normMultiplier F a)

abbrev FrameOrbit (F : Type) [Field F] [NumberField F] :=
  ↥(Set.range (framed (F := F)))

def point (a : Arch F) : FrameOrbit F := ⟨framed a,a,rfl⟩

variable (K : Subgroup (FinitePart F))

/-- A frame reading is determined on the orbit itself. The homogeneity
law is imposed on changes of basis of the two-plane, not on Hecke
eigenvalues or on a proposed automorphic representation. -/
def sections : Submodule ℂ (FrameOrbit F → FinitePart F → ℂ) where
  carrier := {f |
    (∀ (γ : Rational F) a b, f (point (archMap F γ*a)) (finiteMap F γ*b) = f (point a) b) ∧
    (∀ x b, ∀ k ∈ K, f x (b*k) = f x b) ∧
    ∀ x y : FrameOrbit F, ∀ (D : InfinitePlace F → Plane) (m : ℂ),
      (∀ v, y.val.1 v = x.val.1 v * D v) → y.val.2 = x.val.2*m →
      ∀ b, f y b = (m^3 / (∏ v, (D v).det^2)) * f x b}
  zero_mem' := by refine ⟨?_,?_,?_⟩ <;> intros <;> simp
  add_mem' := by
    rintro f g ⟨hf,lf,cf⟩ ⟨hg,lg,cg⟩
    refine ⟨?_,?_,?_⟩
    · intros; simp only [Pi.add_apply,hf,hg]
    · intro x b k h; simp only [Pi.add_apply,lf x b k h,lg x b k h]
    · intro x y D m h e b; simp only [Pi.add_apply,cf x y D m h e,cg x y D m h e,mul_add]
  smul_mem' := by
    rintro c f ⟨hf,lf,cf⟩
    refine ⟨?_,?_,?_⟩
    · intros; simp only [Pi.smul_apply,hf]
    · intro x b k h; simp only [Pi.smul_apply,lf x b k h]
    · intro x y D m h e b; simp only [Pi.smul_apply,cf x y D m h e,smul_eq_mul,mul_left_comm]

abbrev Global (F : Type) [Field F] [NumberField F] := Arch F × FinitePart F

def adelic : sections K →ₗ[ℂ] (Global F → ℂ) where
  toFun f g := f.val (point g.1) g.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem adelic_injective : Function.Injective (adelic K) := by
  intro f g e
  apply Subtype.ext
  funext x b
  obtain ⟨_,a,rfl⟩ := x
  exact congrFun e (a,b)

theorem adelic_laws (f : sections K) :
    (∀ (γ : Rational F) g, adelic K f (diagonal (archMap F) (finiteMap F) γ * g) = adelic K f g) ∧
    (∀ g, ∀ k ∈ K, adelic K f (g*((1 : Arch F),k)) = adelic K f g) ∧
    ∀ (g : Global F) (k : Stabilizer F), adelic K f (g*(k.val,(1 : FinitePart F))) = weight F k * adelic K f g := by
  refine ⟨fun γ g => f.property.1 γ g.1 g.2,?_,?_⟩
  · rintro ⟨a,b⟩ k hk
    change f.val (point (a*1)) (b*k) = f.val (point a) b
    rw [mul_one,f.property.2.1 _ _ _ hk]
  · rintro ⟨a,b⟩ k
    change f.val (point (a*k.val)) (b*1) = _ * f.val (point a) b
    rw [mul_one]
    exact f.property.2.2 (point a) (point (a*k.val))
      (fun v => compactMatrix (infiniteRead v) k) (normMultiplier F k.val)
      (frame_change a k) (map_mul (normMultiplier F) a k.val) b

theorem adelic_hecke (f : sections K) (t : FinitePart F) [Fintype (Sheets K t)]
    {I : Type} [Fintype I] (rep : I → K)
    (full : Function.Bijective (fun i => (QuotientGroup.mk (rep i) : Sheets K t)))
    (g : Global F) :
    sumAt K t (f.val (point g.1)) (f.property.2.1 _) g.2 =
      ∑ i, adelic K f (g*((1 : Arch F),(rep i).val*t)) := by
  rw [sumAt_representatives K t rep full]
  apply Finset.sum_congr rfl
  intro i _
  change f.val _ (g.2*(rep i).val*t) = f.val (point (g.1*1)) (g.2*((rep i).val*t))
  rw [mul_one,mul_assoc]

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Betti
