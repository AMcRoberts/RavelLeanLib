/- Ravel Project, various models
Explicit witness for the old-character comparison. On free deck
orbits the sum on a coordinate detects an individual lifted cell. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.CharacterTower
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.OldCharacters
variable {H R M : Type} [Group H] [CommRing R] [AddCommGroup M] [Module R M]
    {p : ℕ} [Fact p.Prime]

/-- The selector uses only equality and a supplied arithmetic reading. -/
def select {A B : Type} [Zero B] [DecidableEq B] (read : A → B) (xs : List A) :=
  xs.find? (fun x => decide (read x ≠ 0))

variable {B : Type} [AddCommGroup B] [Module R B] [DecidableEq B]

theorem select_complete (read : M →ₗ[R] B) (xs : List M)
    (span : Submodule.span R {x | x ∈ xs} = ⊤) :
    select read xs = none ↔ read = 0 := by
  constructor
  · intro h
    have inc : Submodule.span R {x | x ∈ xs} ≤ LinearMap.ker read := by
      apply Submodule.span_le.mpr
      intro x hx
      have eq := List.find?_eq_none.mp (show xs.find? _ = none from h) x hx
      simpa [LinearMap.mem_ker] using eq
    rw [span] at inc
    exact LinearMap.ker_eq_top.mp (top_unique inc)
  · intro h
    simp [h,select,List.find?_eq_none]

omit [DecidableEq B] in
theorem detect (ρ : H →* Module.End R M) (I : Ideal R) (read : M →ₗ[R] B)
    (inv : ∀ g x, read (ρ g x) = read x)
    (kill : ∀ r ∈ I, ∀ y : B, r • y = 0) :
    reduced ρ 1 I ≤ LinearMap.ker read := by
  apply sup_le
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨g,x⟩,rfl⟩
    simp [LinearMap.mem_ker,inv]
  · apply Submodule.smul_le.mpr
    intro r hr x _
    rw [LinearMap.mem_ker,map_smul]
    exact kill r hr _

theorem select_all (ρ : H →* Module.End R M) (I : Ideal R) (read : M →ₗ[R] B)
    (inv : ∀ g x, read (ρ g x) = read x)
    (kill : ∀ r ∈ I, ∀ y : B, r • y = 0)
    (h : IsPGroup p H) [CharP (R ⧸ I) p] [IsReduced (R ⧸ I)]
    {xs : List M} {x : M} (hit : select read xs = some x) :
    x ∈ xs ∧ ∀ χ : H →* R, ∀ k : ℕ, (reduced ρ χ (I^(k+1))).mkQ x ≠ 0 := by
  unfold select at hit
  have nz : read x ≠ 0 := by simpa using List.find?_some hit
  exact ⟨List.mem_of_find?_eq_some hit,fun χ k =>
    same_witness ρ χ I h x (fun hx => nz (detect ρ I read inv kill hx)) k⟩

section Free
variable [Fintype H] {J : Type}

/-- Multiple lifted cells, with deck action on the sheet coordinate. -/
def regular (H R J : Type) [Group H] [CommRing R] :
    H →* Module.End R (H → J → R) where
  toFun g := {
    toFun := fun v t => v (g⁻¹*t)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  map_one' := by ext v t j; change v ((1:H)⁻¹*t) j = v t j; simp
  map_mul' g k := by
    ext v t j
    change v ((g*k)⁻¹*t) j = v (k⁻¹*(g⁻¹*t)) j
    rw [mul_inv_rev,mul_assoc]

def total (I : Ideal R) (j : J) : (H → J → R) →ₗ[R] R ⧸ I where
  toFun v := Ideal.Quotient.mk I (∑ g, v g j)
  map_add' v w := by simp [Finset.sum_add_distrib]
  map_smul' r v := by
    simp only [Pi.smul_apply,smul_eq_mul,← Finset.mul_sum,map_mul]
    rfl

theorem total_inv (I : Ideal R) (j : J) (g : H) (v : H → J → R) :
    total I j (regular H R J g v) = total I j v := by
  apply congrArg (Ideal.Quotient.mk I)
  exact Equiv.sum_comp (Equiv.mulLeft g⁻¹) (fun t => v t j)

theorem total_kill (I : Ideal R) (r : R) (hr : r ∈ I) (y : R ⧸ I) : r • y = 0 := by
  change Ideal.Quotient.mk I r * y = 0
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr hr,zero_mul]

def cell [DecidableEq H] [DecidableEq J] (g : H) (j : J) : H → J → R :=
  fun t i => if t = g ∧ i = j then 1 else 0

theorem cell_survives [DecidableEq H] [DecidableEq J] (h : IsPGroup p H)
    (I : Ideal R) [CharP (R ⧸ I) p] [IsReduced (R ⧸ I)] [Nontrivial (R ⧸ I)]
    (g : H) (j : J) (χ : H →* R) (k : ℕ) :
    (reduced (regular H R J) χ (I^(k+1))).mkQ (cell g j) ≠ 0 := by
  apply same_witness _ χ I h
  intro bad
  have eq := detect (regular H R J) I (total I j) (total_inv I j) (total_kill I) bad
  rw [LinearMap.mem_ker] at eq
  simp [total,cell] at eq
end Free
end Foundations.NumberTheory.AbelianSurfaces.Scalar.OldCharacters
