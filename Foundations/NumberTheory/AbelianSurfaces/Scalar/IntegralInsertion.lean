/- Ravel Project, various models
Insert a full integral matrix at a single finite prime, with identity
at all remaining places. This is a multiplicative, continuous operation. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.AdeleTopology
import Foundations.NumberTheory.AbelianSurfaces.Scalar.OrbitFrame
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Deck
open NumberField IsDedekindDomain Betti Matrix Filter
open scoped NumberField.AdeleRing Classical
noncomputable section

abbrev Place := HeightOneSpectrum (𝓞 ℚ)
abbrev Loc (v : Place) := v.adicCompletion ℚ
abbrev RingAt (v : Place) := v.adicCompletionIntegers ℚ
abbrev FiniteGL := (Four 𝔸ᶠ[ℚ])ˣ
def ev (v : Place) : 𝔸ᶠ[ℚ] →+* Loc v :=
  RestrictedProduct.evalRingHom (fun w : Place => Loc w)
    (B := fun w => RingAt w) (𝓕 := cofinite) v

def pack (z : ∀ w, RingAt w) : 𝔸ᶠ[ℚ] :=
  RestrictedProduct.structureMap (fun w : Place => Loc w)
    (fun w => (RingAt w : Set (Loc w))) cofinite z

theorem pack_cont : Continuous pack :=
  (RestrictedProduct.isEmbedding_structureMap (R := fun w : Place => Loc w)
    (A := fun w => (RingAt w : Set (Loc w))) (𝓕 := cofinite)).continuous

variable {p : ℕ} [Fact p.Prime]

def here (p : ℕ) [Fact p.Prime] : Place :=
  (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨p,Fact.out⟩

def localInt (p : ℕ) [Fact p.Prime] : ℤ_[p] ≃A[ℤ] RingAt (here p) :=
  PadicInt.adicCompletionIntegersEquiv (𝓞 ℚ) ⟨p,Fact.out⟩

def scalar (p : ℕ) [Fact p.Prime] : ℤ_[p] →+* Loc (here p) :=
  (RingAt (here p)).subtype.comp (localInt p).toRingEquiv.toRingHom

theorem scalar_inj : Function.Injective (scalar p) := by
  intro x y e
  exact (localInt p).injective (Subtype.ext e)

def entry (M : Four ℤ_[p]) (i j : Index) (w : Place) : RingAt w :=
  if h : w = here p then h.symm ▸ localInt p (M i j) else (1 : Four (RingAt w)) i j

def insert (M : Four ℤ_[p]) : Four 𝔸ᶠ[ℚ] :=
  Matrix.of fun i j => pack (entry M i j)

theorem insert_cont : Continuous (insert (p := p)) := by
  apply continuous_matrix
  intro i j
  apply pack_cont.comp
  change Continuous (fun M : Four ℤ_[p] => entry M i j)
  apply continuous_pi
  intro w
  by_cases h : w = here p
  · subst w
    simp only [entry]
    exact (localInt p).continuous.comp (continuous_id.matrix_elem i j)
  · simp only [entry,dif_neg h]; exact continuous_const

theorem at_prime (M : Four ℤ_[p]) :
    (insert M).map (ev (here p)) = M.map (scalar p) := by
  apply Matrix.ext; intro i j
  change (entry M i j (here p)).val = (localInt p (M i j)).val
  unfold entry; rw [dif_pos rfl]

theorem away (M : Four ℤ_[p]) (w : Place) (h : w ≠ here p) :
    (insert M).map (ev w) = 1 := by
  apply Matrix.ext; intro i j
  change (entry M i j w).val = (1 : Four (Loc w)) i j
  rw [entry,dif_neg h]
  by_cases e : i = j <;> simp [Matrix.one_apply,e]

theorem four_places {M N : Four 𝔸ᶠ[ℚ]} (h : ∀ w, M.map (ev w) = N.map (ev w)) : M = N := by
  apply Matrix.ext; intro i j
  apply FiniteAdeleRing.ext
  intro w
  exact congrArg (fun P : Four (Loc w) => P i j) (h w)

def insertHom (p : ℕ) [Fact p.Prime] : Four ℤ_[p] →* Four 𝔸ᶠ[ℚ] where
  toFun := insert
  map_one' := by
    apply four_places; intro w
    by_cases h : w = here p
    · subst w; rw [at_prime]; simp
    · rw [away _ w h]; simp
  map_mul' M N := by
    apply four_places; intro w
    rw [Matrix.map_mul]
    by_cases h : w = here p
    · subst w; rw [at_prime,at_prime,at_prime,Matrix.map_mul]
    · rw [away _ w h,away _ w h,away _ w h,one_mul]

theorem insert_injective : Function.Injective (insert (p := p)) := by
  intro M N eq
  have e := congrArg (fun B : Four 𝔸ᶠ[ℚ] => B.map (ev (here p))) eq
  simp only [at_prime] at e
  exact Matrix.ext fun i j => scalar_inj (congrArg (fun P : Four (Loc (here p)) => P i j) e)

theorem commute_away (M : Four ℤ_[p]) (N : Four 𝔸ᶠ[ℚ]) (h : N.map (ev (here p)) = 1) :
    insert M * N = N * insert M := by
  apply four_places; intro w
  rw [Matrix.map_mul,Matrix.map_mul]
  by_cases e : w = here p
  · subst w; rw [h,one_mul,mul_one]
  · rw [away M w e,one_mul,mul_one]
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Deck
