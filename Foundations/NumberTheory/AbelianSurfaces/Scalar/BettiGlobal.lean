/- Ravel Project, various models
Realize finite-level classes in one smooth group representation.
The quotient uses smooth primitives, including all finer levels. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.BettiSmooth
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Betti
variable {B R M N L : Type} [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
  [Field R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup L] [Module R L]
  (ρ : B →* Module.End R M) (σ : B →* Module.End R N)
  (d : M →ₗ[R] N) (e : N →ₗ[R] L)

abbrev boundaries := (smooth ρ).map d

def quotientAction (comm : ∀ b x, d (ρ b x) = σ b (d x)) :
    B →* Module.End R (N ⧸ boundaries ρ d) where
  toFun b := (boundaries ρ d).mapQ _ (σ b) (by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨ρ b x,smooth_translate ρ b x hx,comm b x⟩)
  map_one' := by
    apply LinearMap.ext
    intro x
    induction x using Submodule.Quotient.induction_on with
    | _ x => simp only [Submodule.mapQ_apply,map_one,Module.End.one_apply]
  map_mul' g h := by
    apply LinearMap.ext
    intro x
    induction x using Submodule.Quotient.induction_on with
    | _ x => simp only [Module.End.mul_apply,Submodule.mapQ_apply,map_mul]

def globalClasses := (smooth σ ⊓ LinearMap.ker e).map (boundaries ρ d).mkQ

def translateClass (comm : ∀ b x, d (ρ b x) = σ b (d x))
    (stable : ∀ b x, e x = 0 → e (σ b x) = 0) :
    B →* Module.End R (globalClasses ρ σ d e) where
  toFun b := (quotientAction ρ σ d comm b).restrict (by
    rintro _ ⟨x,⟨hx,he⟩,rfl⟩
    exact ⟨σ b x,⟨smooth_translate σ b x hx,stable b x he⟩,rfl⟩)
  map_one' := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change quotientAction ρ σ d comm 1 x.val = x.val
    rw [map_one,Module.End.one_apply]
  map_mul' g h := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact LinearMap.congr_fun (map_mul (quotientAction ρ σ d comm) g h) x.val

def globalClass (x : N) (sm : x ∈ smooth σ) (closed : e x = 0) :
    globalClasses ρ σ d e :=
  ⟨(boundaries ρ d).mkQ x, x,⟨sm,closed⟩,rfl⟩

theorem translate_representative (comm : ∀ b x, d (ρ b x) = σ b (d x))
    (stable : ∀ b x, e x = 0 → e (σ b x) = 0)
    (b : B) (x : N) (sm : x ∈ smooth σ) (closed : e x = 0) :
    translateClass ρ σ d e comm stable b (globalClass ρ σ d e x sm closed) =
      globalClass ρ σ d e (σ b x) (smooth_translate σ b x sm) (stable b x closed) := rfl

theorem all_smooth (comm : ∀ b x, d (ρ b x) = σ b (d x))
    (stable : ∀ b x, e x = 0 → e (σ b x) = 0)
    (z : globalClasses ρ σ d e) :
    z ∈ smooth (translateClass ρ σ d e comm stable) := by
  rcases z with ⟨_,x,⟨⟨K,op,fix⟩,hx⟩,rfl⟩
  refine ⟨K,op,?_⟩
  intro k hk
  apply Subtype.ext
  exact congrArg (boundaries ρ d).mkQ (fix k hk)

theorem class_zero_iff [CharZero R] (comm : ∀ b x, d (ρ b x) = σ b (d x))
    (K : Subgroup B) (compact : IsCompact (K : Set B)) (op : IsOpen (K : Set B))
    (x : N) (fx : x ∈ fixed σ K) (closed : e x = 0) :
    globalClass ρ σ d e x ⟨K,op,fx⟩ closed = 0 ↔ ∃ y ∈ fixed ρ K, d y = x := by
  rw [Subtype.ext_iff]
  change (boundaries ρ d).mkQ x = 0 ↔ _
  rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact descend_primitive ρ σ K compact d comm y hy fx
  · rintro ⟨y,hy,h⟩
    exact ⟨y,⟨K,op,hy⟩,h⟩

/-- All the eigenrelations hold in the same representation. The
witnesses for the differences can vary with the double coset. -/
theorem eigen_sum (comm : ∀ b x, d (ρ b x) = σ b (d x))
    (stable : ∀ b x, e x = 0 → e (σ b x) = 0)
    (x : N) (sm : x ∈ smooth σ) (closed : e x = 0)
    {I : Type} [Fintype I] (u : I → B) (eigenvalue : R)
    (y : M) (sy : y ∈ smooth ρ) (eq : d y = (∑ i, σ (u i) x) - eigenvalue • x) :
    let z := globalClass ρ σ d e x sm closed
    (∑ i, translateClass ρ σ d e comm stable (u i) z) = eigenvalue • z := by
  intro z
  apply Subtype.ext
  rw [Submodule.coe_sum,Submodule.coe_smul_of_tower]
  change (∑ i, (boundaries ρ d).mkQ (σ (u i) x)) = eigenvalue • (boundaries ρ d).mkQ x
  rw [← map_sum,← map_smul,← sub_eq_zero,← map_sub,Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero]
  exact ⟨y,sy,eq⟩
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Betti
