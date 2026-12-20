/- Ravel Project, various models
Modularity of abelian surfaces over Q, cor:native-old-character-comparison.
The two residue coordinates and the common reduction of the integral
character specializations. -/
import Mathlib

namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.OldCharacters

section Coordinates
variable {D : Type} [CommGroup D]

def coordinates (a b : D) : D × D := (a / b, a * b)

/-- On a group of exponent dividing 3^k, division by two in the exponent
is multiplication by (3^k + 1)/2. -/
def liftCoordinates (k : ℕ) (x y : D) : D × D :=
  let a := (x*y)^((3^k+1)/2 : ℕ)
  (a, a/x)

theorem liftCoordinates_spec (k : ℕ) (x y : D) (h : (x*y)^(3^k : ℕ) = 1) :
    coordinates (liftCoordinates k x y).1 (liftCoordinates k x y).2 = (x,y) := by
  have odd : Odd ((3:ℕ)^k) := (by decide : Odd (3:ℕ)).pow
  have e : (3^k+1)/2 + (3^k+1)/2 = (3:ℕ)^k+1 := by
    obtain ⟨t,ht⟩ := odd
    omega
  simp only [coordinates,liftCoordinates,Prod.mk.injEq]
  constructor
  · rw [div_div_cancel]
  · rw [← mul_div_assoc,← pow_add,e,pow_succ,h,one_mul]
    rw [mul_comm x y,mul_div_cancel_right]

theorem coordinates_onto (h : IsPGroup 3 D) (x y : D) :
    ∃ a b, coordinates a b = (x,y) := by
  obtain ⟨k,hk⟩ := h (x*y)
  exact ⟨_,_,liftCoordinates_spec k x y hk⟩
end Coordinates

variable {H R M : Type} [Group H] [CommRing R] [AddCommGroup M] [Module R M]
    {p : ℕ} [Fact p.Prime]

/-- No splitting-field hypothesis on the residue ring is needed. -/
theorem residual_one (h : IsPGroup p H) (χ : H →* R) (I : Ideal R)
    [CharP (R ⧸ I) p] [IsReduced (R ⧸ I)] (g : H) :
    Ideal.Quotient.mk I (χ g) = 1 := by
  obtain ⟨k,hk⟩ := h g
  apply iterateFrobenius_inj (R ⧸ I) p k
  rw [iterateFrobenius_def,iterateFrobenius_def,← map_pow,← map_pow,hk,map_one,map_one,one_pow]

/-- Impose the relations before reduction. No eigenbasis or division by
the order of the deck group is used. -/
def relations (ρ : H →* Module.End R M) (χ : H →* R) : Submodule R M :=
  Submodule.span R (Set.range (fun z : H × M => ρ z.1 z.2 - χ z.1 • z.2))

def reduced (ρ : H →* Module.End R M) (χ : H →* R) (I : Ideal R) :=
  relations ρ χ ⊔ I • (⊤ : Submodule R M)

theorem reduced_le (ρ : H →* Module.End R M) (χ ψ : H →* R) (I : Ideal R)
    (eq : ∀ g, Ideal.Quotient.mk I (χ g) = Ideal.Quotient.mk I (ψ g)) :
    reduced ρ χ I ≤ reduced ρ ψ I := by
  apply sup_le _ le_sup_right
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨g,x⟩,rfl⟩
  have diff : ψ g - χ g ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_sub,eq,sub_self])
  have a : ρ g x - ψ g • x ∈ relations ρ ψ :=
    Submodule.subset_span ⟨(g,x),rfl⟩
  have b : (ψ g - χ g) • x ∈ I • (⊤ : Submodule R M) :=
    Submodule.smul_mem_smul diff Submodule.mem_top
  exact Submodule.mem_sup.mpr ⟨_,a,_,b,by simp only [sub_smul]; abel⟩

theorem common_reduction (h : IsPGroup p H) (ρ : H →* Module.End R M) (χ ψ : H →* R)
    (I : Ideal R) [CharP (R ⧸ I) p] [IsReduced (R ⧸ I)] :
    reduced ρ χ I = reduced ρ ψ I := by
  have eq (g) := (residual_one h χ I g).trans (residual_one h ψ I g).symm
  exact le_antisymm (reduced_le ρ χ ψ I eq) (reduced_le ρ ψ χ I fun g => (eq g).symm)

theorem stable (ρ : H →* Module.End R M) (χ : H →* R) (I : Ideal R)
    (T : Module.End R M) (comm : ∀ g, Commute T (ρ g)) :
    reduced ρ χ I ≤ (reduced ρ χ I).comap T := by
  apply sup_le
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨g,x⟩,rfl⟩
    change T (ρ g x - χ g • x) ∈ reduced ρ χ I
    have c : T (ρ g x) = ρ g (T x) := LinearMap.congr_fun (comm g).eq x
    rw [map_sub,map_smul,c]
    exact (show relations ρ χ ≤ reduced ρ χ I from le_sup_left)
      (Submodule.subset_span ⟨(g,T x),rfl⟩)
  · apply Submodule.smul_le.mpr
    intro a ha x _
    change T (a • x) ∈ reduced ρ χ I
    rw [map_smul]
    exact (show I • (⊤ : Submodule R M) ≤ reduced ρ χ I from le_sup_right)
      (Submodule.smul_mem_smul ha Submodule.mem_top)

def action (ρ : H →* Module.End R M) (χ : H →* R) (I : Ideal R)
    (T : Module.End R M) (comm : ∀ g, Commute T (ρ g)) :
    Module.End R (M ⧸ reduced ρ χ I) :=
  (reduced ρ χ I).mapQ _ T (stable ρ χ I T comm)

theorem intertwine (h : IsPGroup p H) (ρ : H →* Module.End R M) (χ ψ : H →* R)
    (I : Ideal R) [CharP (R ⧸ I) p] [IsReduced (R ⧸ I)]
    (T : Module.End R M) (comm : ∀ g, Commute T (ρ g)) (x : M ⧸ reduced ρ χ I) :
    let e := Submodule.quotEquivOfEq _ _ (common_reduction h ρ χ ψ I)
    e (action ρ χ I T comm x) = action ρ ψ I T comm (e x) := by
  induction x using Submodule.Quotient.induction_on with
  | _ x => rfl

theorem survives [Module.Finite R M] (ρ : H →* Module.End R M) (χ : H →* R)
    (I : Ideal R) (jac : I ≤ Ideal.jacobson ⊥) :
    Nontrivial (M ⧸ relations ρ χ) ↔ reduced ρ χ I ≠ ⊤ := by
  rw [Submodule.Quotient.nontrivial_iff]
  constructor
  · intro ne eq
    exact ne (top_unique (Submodule.le_of_le_smul_of_le_jacobson_bot
      Module.Finite.fg_top jac (show ⊤ ≤ reduced ρ χ I by rw [eq])))
  · intro ne eq
    exact ne (by simp [reduced,eq])

theorem simultaneous_nonvanishing [Module.Finite R M] (h : IsPGroup p H)
    (ρ : H →* Module.End R M) (χ ψ : H →* R) (I : Ideal R)
    [CharP (R ⧸ I) p] [IsReduced (R ⧸ I)] (jac : I ≤ Ideal.jacobson ⊥) :
    Nontrivial (M ⧸ relations ρ χ) ↔ Nontrivial (M ⧸ relations ρ ψ) := by
  rw [survives ρ χ I jac,survives ρ ψ I jac,common_reduction h ρ χ ψ I]

end Foundations.NumberTheory.AbelianSurfaces.Scalar.OldCharacters
