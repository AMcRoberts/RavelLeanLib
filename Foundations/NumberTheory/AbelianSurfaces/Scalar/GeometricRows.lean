/- Ravel Project, various models
Global geometric equations for a finite family of local analytic
frame readings. Individual columns need not be automorphic. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.DiagramReturn
import Foundations.NumberTheory.AbelianSurfaces.Scalar.BettiPrimary
import Foundations.NumberTheory.AbelianSurfaces.Scalar.Support

namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.ArithmeticDiagram
open Matrix Betti NumberField
noncomputable section

variable {F Q L Z : Type} [Field F] [NumberField F] [Fintype Q]
    (K : Subgroup (FinitePart F))
    (u : FrameOrbit F → FinitePart F → Q → ℂ)

/-- Covariance defects are rows in the dual of the coefficient
space. The finite-place argument lies in a genuine adelic group. -/
inductive Defect : (Q → ℂ) → Prop where
  | rational (γ : Rational F) (a : Arch F) (b : FinitePart F) :
      Defect (u (point (archMap F γ*a)) (finiteMap F γ*b) - u (point a) b)
  | level (x : FrameOrbit F) (b k : FinitePart F) (hk : k ∈ K) :
      Defect (u x (b*k) - u x b)
  | change (x y : FrameOrbit F) (D : InfinitePlace F → Plane) (m : ℂ)
      (frame : ∀ v, y.val.1 v = x.val.1 v * D v) (scale : y.val.2 = x.val.2*m)
      (b : FinitePart F) :
      Defect (u y b - (m^3 / (∏ v, (D v).det^2)) • u x b)

def assembled (x : Q → ℂ) (z : FrameOrbit F) (b : FinitePart F) := u z b ⬝ᵥ x

def faceRows (e : L → Matrix Z Q ℂ) :=
  Set.range fun i : L × Z => e i.1 i.2

theorem annihilate (e : L → Matrix Z Q ℂ) {x : Q → ℂ} (hx : faces e x = 0)
    {r : Q → ℂ} (hr : r ∈ Submodule.span ℂ (faceRows e)) : r ⬝ᵥ x = 0 := by
  induction hr using Submodule.span_induction with
  | mem r h =>
    obtain ⟨i,rfl⟩ := h
    exact congrFun (congrFun hx i.1) i.2
  | zero => exact zero_dotProduct _
  | add a b _ _ ha hb => rw [add_dotProduct,ha,hb,add_zero]
  | smul c a _ ha => rw [smul_dotProduct,ha,smul_zero]

theorem finite_defects :
    ∃ s : Finset (Q → ℂ), (∀ r ∈ s, Defect K u r) ∧
      ∀ r, Defect K u r → r ∈ Submodule.span ℂ (s : Set (Q → ℂ)) := by
  classical
  obtain ⟨s,inc,h⟩ := finite_tests (R := ℂ) {r | Defect K u r}
  refine ⟨s,fun _ hr => inc hr,?_⟩
  intro r hr
  obtain ⟨c,hc⟩ := h r hr
  rw [← hc]
  exact Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span i.property)

def glue (e : L → Matrix Z Q ℂ)
    (covers : ∀ r, Defect K u r → r ∈ Submodule.span ℂ (faceRows e))
    (analytic : ∀ b j, (fun z => u z b j) ∈ analyticReadings F)
    (x : Q → ℂ) (hx : faces e x = 0) : analyticSections K := by
  have kill (r) (hr : Defect K u r) := annihilate e hx (covers r hr)
  have g : assembled u x ∈ sections K := by
    refine ⟨?_,?_,?_⟩
    · intro γ a b
      have h := kill _ (.rational γ a b)
      rw [sub_dotProduct] at h
      exact sub_eq_zero.mp h
    · intro z b k hk
      have h := kill _ (.level z b k hk)
      rw [sub_dotProduct] at h
      exact sub_eq_zero.mp h
    · intro z y D m frame scale b
      have h := kill _ (.change z y D m frame scale b)
      rw [sub_dotProduct,smul_dotProduct,smul_eq_mul] at h
      exact sub_eq_zero.mp h
  refine ⟨⟨assembled u x,g⟩,?_⟩
  intro b
  have eq : (fun z => assembled u x z b) =
      ∑ j, x j • (fun z => u z b j) := by
    funext z
    simp only [assembled,dotProduct,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_comm]
  change (fun z => assembled u x z b) ∈ analyticReadings F
  rw [eq]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (analytic b j)

theorem glue_live (e : L → Matrix Z Q ℂ)
    (covers : ∀ r, Defect K u r → r ∈ Submodule.span ℂ (faceRows e))
    (analytic : ∀ b j, (fun z => u z b j) ∈ analyticReadings F)
    (x : Q → ℂ) (hx : faces e x = 0) (nz : x ≠ 0)
    (separate : Submodule.span ℂ (faceRows e ∪ Set.range (fun i : FrameOrbit F × FinitePart F =>
      u i.1 i.2)) = ⊤) :
    adelic K (glue K u e covers analytic x hx).val ≠ 0 := by
  classical
  intro bad
  have zero := adelic_injective K (bad.trans (map_zero _).symm)
  have kill (r : Q → ℂ) : r ⬝ᵥ x = 0 := by
    have mem : r ∈ Submodule.span ℂ (faceRows e ∪ Set.range (fun i : FrameOrbit F × FinitePart F =>
        u i.1 i.2)) := by rw [separate]; trivial
    induction mem using Submodule.span_induction with
    | mem y hy =>
      rcases hy with h | ⟨i,rfl⟩
      · exact annihilate e hx (Submodule.subset_span h)
      · exact congrArg (fun f : sections K => f.val i.1 i.2) zero
    | zero => exact zero_dotProduct _
    | add a b _ _ ha hb => rw [add_dotProduct,ha,hb,add_zero]
    | smul c a _ ha => rw [smul_dotProduct,ha,smul_zero]
  apply nz
  funext j
  simpa using kill (Pi.single j 1)

section Triangular
variable {S : Type} (N : S → Matrix Q Q ℂ) (e : L → Matrix Z Q ℂ)

/-- Strict lowering on the primary after subtracting the scalar.
The height and the source vector determine the descent length. -/
theorem terminal (d : Q → ℕ) (lower : ∀ s i j, N s i j ≠ 0 → d i < d j)
    (preserve : ∀ s x, faces e x = 0 → faces e (N s *ᵥ x) = 0)
    (x : Q → ℂ) (nz : x ≠ 0) (hx : faces e x = 0) :
    ∃ y : Q → ℂ, y ≠ 0 ∧ faces e y = 0 ∧ ∀ s, N s *ᵥ y = 0 := by
  classical
  suffices ∀ n : ℕ, ∀ v : Q → ℂ, v ≠ 0 → faces e v = 0 → (∀ j, v j ≠ 0 → d j < n) →
      ∃ y : Q → ℂ, y ≠ 0 ∧ faces e y = 0 ∧ ∀ s, N s *ᵥ y = 0 from
    this (Finset.univ.sup d + 1) x nz hx (fun j _ => Nat.lt_succ_of_le
      (Finset.le_sup (f := d) (Finset.mem_univ j)))
  intro n
  induction n with
  | zero =>
    intro v nv _ lt
    exact (nv (funext fun i => not_ne_iff.mp fun ne => Nat.not_lt_zero _ (lt i ne))).elim
  | succ n ih =>
    intro v nv hv lt
    by_cases h : ∀ s, N s *ᵥ v = 0
    · exact ⟨v,nv,hv,h⟩
    obtain ⟨s,hs⟩ := not_forall.mp h
    refine ih _ hs (preserve s _ hv) ?_
    intro i hit
    by_contra! ge
    apply hit
    apply Finset.sum_eq_zero
    intro j _
    by_cases z : v j = 0
    · simp [z]
    have zero : N s i j = 0 := not_ne_iff.mp fun ne => by
      have := lower s i j ne
      have := lt j z
      omega
    simp [zero]
end Triangular
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.ArithmeticDiagram
