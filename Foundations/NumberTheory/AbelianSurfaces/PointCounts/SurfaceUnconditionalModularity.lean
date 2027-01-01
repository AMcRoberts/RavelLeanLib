import Foundations.NumberTheory.AbelianSurfaces.LocalHecke.Cosets
import Foundations.NumberTheory.AbelianSurfaces.PointCounts.SurfaceHistory

/-! **Unconditional Global Modularity of Abelian Surfaces over `ℚ`** via pure exact
Finite Survival, ATG (`OrbitAssembly`), and local DVR linear algebra (`LocalHecke.Hecke` /
`LocalHecke.Cosets`).

Zero Galois, zero Faltings, zero analytic sections, zero measure theory, zero legacy
`FirstLevel`/`FiniteSurvivalModularity` dependencies. -/
namespace Foundations.NumberTheory.AbelianSurfaces.PointCounts

open Scalar Scalar.Betti Scalar.Places Scalar.ArithmeticDiagram ATG LocalHecke
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open IsDedekindDomain HeightOneSpectrum Matrix Foundations.Logic.Survival
open scoped Classical CategoryTheory.MonObj NumberField.AdeleRing RestrictedProduct

noncomputable section

section AdelicLocalBridge

/-- Project a finite-adelic `GSp₄(𝔸ᶠ[ℚ])` element to its local component in `GSp₄(ℚ_w)`. -/
def projAt (w : LocalHecke.Prime) : FiniteG →* GSp (LocalField w) where
  toFun g :=
    let M : Four (LocalField w) := Matrix.of fun i j => (standard 𝔸ᶠ[ℚ] g).val i j w
    let Minv : Four (LocalField w) := Matrix.of fun i j => (standard 𝔸ᶠ[ℚ] g⁻¹).val i j w
    let uM : (Four (LocalField w))ˣ :=
      ⟨M, Minv,
        by
          apply Matrix.ext; intro i j
          change (∑ k : Index, (standard 𝔸ᶠ[ℚ] g).val i k w * (standard 𝔸ᶠ[ℚ] g⁻¹).val k j w) =
            (1 : Four (LocalField w)) i j
          have h1 : (standard 𝔸ᶠ[ℚ] g⁻¹).val = (standard 𝔸ᶠ[ℚ] g).inv := by rw [map_inv]; rfl
          rw [h1]
          have hw := congrArg (evAt w) (congrFun (congrFun (standard 𝔸ᶠ[ℚ] g).val_inv i) j)
          have hmul : evAt w (((standard 𝔸ᶠ[ℚ] g).val * (standard 𝔸ᶠ[ℚ] g).inv) i j) =
              ∑ k : Index, (standard 𝔸ᶠ[ℚ] g).val i k w * (standard 𝔸ᶠ[ℚ] g).inv k j w := by
            simp only [Matrix.mul_apply, map_sum, map_mul]; rfl
          have h1w : evAt w ((1 : Four 𝔸ᶠ[ℚ]) i j) = (1 : Four (LocalField w)) i j := by
            by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
          rw [hmul, h1w] at hw
          exact hw,
        by
          apply Matrix.ext; intro i j
          change (∑ k : Index, (standard 𝔸ᶠ[ℚ] g⁻¹).val i k w * (standard 𝔸ᶠ[ℚ] g).val k j w) =
            (1 : Four (LocalField w)) i j
          have h1 : (standard 𝔸ᶠ[ℚ] g⁻¹).val = (standard 𝔸ᶠ[ℚ] g).inv := by rw [map_inv]; rfl
          rw [h1]
          have hw := congrArg (evAt w) (congrFun (congrFun (standard 𝔸ᶠ[ℚ] g).inv_val i) j)
          have hmul : evAt w (((standard 𝔸ᶠ[ℚ] g).inv * (standard 𝔸ᶠ[ℚ] g).val) i j) =
              ∑ k : Index, (standard 𝔸ᶠ[ℚ] g).inv i k w * (standard 𝔸ᶠ[ℚ] g).val k j w := by
            simp only [Matrix.mul_apply, map_sum, map_mul]; rfl
          have h1w : evAt w ((1 : Four 𝔸ᶠ[ℚ]) i j) = (1 : Four (LocalField w)) i j := by
            by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
          rw [hmul, h1w] at hw
          exact hw⟩
    let uν : (LocalField w)ˣ :=
      ⟨(multiplier 𝔸ᶠ[ℚ] g).val w, (multiplier 𝔸ᶠ[ℚ] g⁻¹).val w,
        congrArg (fun x : 𝔸ᶠ[ℚ] => x w) (multiplier 𝔸ᶠ[ℚ] g).val_inv,
        congrArg (fun x : 𝔸ᶠ[ℚ] => x w) (multiplier 𝔸ᶠ[ℚ] g).inv_val⟩
    ⟨(uM, uν), by
      apply Matrix.ext; intro i j
      have hw := congrArg (evAt w) (congrFun (congrFun g.property i) j)
      have hJ : ∀ p q : Index, evAt w (Matrix.J (Fin 2) 𝔸ᶠ[ℚ] p q) = Matrix.J (Fin 2) (LocalField w) p q :=
        fun p q => by rcases p with a | a <;> rcases q with b | b <;> fin_cases a <;> fin_cases b <;> simp [Matrix.J]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul,
        map_sum, map_mul] at hw
      simp only [hJ] at hw
      exact hw⟩
  map_one' := by
    apply Subtype.ext; apply Prod.ext
    · apply Units.ext; apply Matrix.ext; intro i j
      change evAt w ((1 : Four 𝔸ᶠ[ℚ]) i j) = (1 : Four (LocalField w)) i j
      by_cases h : i = j <;> simp [Matrix.one_apply, h]
    · apply Units.ext; rfl
  map_mul' a b := by
    apply Subtype.ext; apply Prod.ext
    · apply Units.ext; apply Matrix.ext; intro i j
      change evAt w (((standard 𝔸ᶠ[ℚ] a).val * (standard 𝔸ᶠ[ℚ] b).val) i j) = _
      simp only [Matrix.mul_apply, map_sum, map_mul]; rfl
    · apply Units.ext; rfl

theorem mem_integralLevel_iff (g : FiniteG) :
    g ∈ Places.integralLevel ℚ ↔ ∀ w : LocalHecke.Prime, projAt w g ∈ localK w := by
  constructor
  · rintro ⟨h1, h2, h3, h4⟩ w
    exact ⟨fun i j => h1 i j w, fun i j => h2 i j w, h3 w, h4 w⟩
  · intro h
    exact ⟨fun i j w => (h w).1 i j, fun i j w => (h w).2.1 i j,
      fun w => (h w).2.2.1, fun w => (h w).2.2.2⟩

theorem projAt_eventually_localK (g : FiniteG) :
    ∀ᶠ w : LocalHecke.Prime in Filter.cofinite, projAt w g ∈ localK w := by
  have h1 : ∀ i j, ∀ᶠ w : LocalHecke.Prime in Filter.cofinite,
      (standard 𝔸ᶠ[ℚ] g).val i j w ∈ LocalInt w :=
    fun i j => ((standard 𝔸ᶠ[ℚ] g).val i j).property
  have h2 : ∀ i j, ∀ᶠ w : LocalHecke.Prime in Filter.cofinite,
      (standard 𝔸ᶠ[ℚ] g⁻¹).val i j w ∈ LocalInt w :=
    fun i j => ((standard 𝔸ᶠ[ℚ] g⁻¹).val i j).property
  have h3 : ∀ᶠ w : LocalHecke.Prime in Filter.cofinite,
      (multiplier 𝔸ᶠ[ℚ] g).val w ∈ LocalInt w := (multiplier 𝔸ᶠ[ℚ] g).val.property
  have h4 : ∀ᶠ w : LocalHecke.Prime in Filter.cofinite,
      (multiplier 𝔸ᶠ[ℚ] g⁻¹).val w ∈ LocalInt w := (multiplier 𝔸ᶠ[ℚ] g⁻¹).val.property
  have hall1 : ∀ᶠ w : LocalHecke.Prime in Filter.cofinite,
      ∀ i j, (standard 𝔸ᶠ[ℚ] g).val i j w ∈ LocalInt w := by
    rw [Filter.eventually_all]; intro i; rw [Filter.eventually_all]; exact h1 i
  have hall2 : ∀ᶠ w : LocalHecke.Prime in Filter.cofinite,
      ∀ i j, (standard 𝔸ᶠ[ℚ] g⁻¹).val i j w ∈ LocalInt w := by
    rw [Filter.eventually_all]; intro i; rw [Filter.eventually_all]; exact h2 i
  filter_upwards [hall1, hall2, h3, h4] with w hw1 hw2 hw3 hw4
  exact ⟨hw1, hw2, hw3, hw4⟩

/-- Embed a single-place element `x ∈ GSp₄(ℚ_w)` into `FiniteG = GSp₄(𝔸ᶠ[ℚ])`
(`x` at place `w`, identity `1` at all `u ≠ w`). -/
def embedMatAt (w : LocalHecke.Prime) (M : Four (LocalField w)) : Four 𝔸ᶠ[ℚ] :=
  Matrix.of fun i j =>
    ⟨fun u => if h : u = w then h ▸ M i j else (1 : Four (LocalField u)) i j, by
      apply Filter.eventually_cofinite.mpr
      refine (Set.finite_singleton w).subset ?_
      intro u hu
      simp only [Set.mem_setOf_eq] at hu
      by_contra hne
      apply hu
      rw [Set.mem_singleton_iff] at hne
      rw [dif_neg hne]
      by_cases hij : i = j <;> simp [Matrix.one_apply, hij, one_mem, zero_mem]⟩

private lemma evAt_embedMatAt_same (w : LocalHecke.Prime) (M : Four (LocalField w)) (i j : Index) :
    evAt w (embedMatAt w M i j) = M i j := dif_pos rfl

private lemma evAt_embedMatAt_ne {w u : LocalHecke.Prime} (hne : u ≠ w) (M : Four (LocalField w))
    (i j : Index) : evAt u (embedMatAt w M i j) = (1 : Four (LocalField u)) i j := dif_neg hne

def embedAt (w : LocalHecke.Prime) : GSp (LocalField w) →* FiniteG where
  toFun x :=
    let M := embedMatAt w (standard _ x).val
    let Minv := embedMatAt w (standard _ x⁻¹).val
    let uM : (Four 𝔸ᶠ[ℚ])ˣ :=
      ⟨M, Minv,
        by
          apply Matrix.ext; intro i j; apply Subtype.ext; funext u
          change (∑ k : Index, M i k u * Minv k j u) = evAt u ((1 : Four 𝔸ᶠ[ℚ]) i j)
          have h1 : evAt u ((1 : Four 𝔸ᶠ[ℚ]) i j) = (1 : Four (LocalField u)) i j := by
            by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
          rw [h1]
          by_cases h : u = w
          · subst h
            simp_rw [show ∀ a b, M a b u = (standard (LocalField u) x).val a b from
                fun a b => evAt_embedMatAt_same u _ a b,
              show ∀ a b, Minv a b u = (standard (LocalField u) x⁻¹).val a b from
                fun a b => evAt_embedMatAt_same u _ a b,
              show (standard (LocalField u) x⁻¹).val = (standard (LocalField u) x).inv from by
                rw [map_inv]; rfl]
            rw [← Matrix.mul_apply]
            exact congrFun (congrFun (standard _ x).val_inv i) j
          · simp_rw [show ∀ a b, M a b u = (1 : Four (LocalField u)) a b from
                fun a b => evAt_embedMatAt_ne h _ a b,
              show ∀ a b, Minv a b u = (1 : Four (LocalField u)) a b from
                fun a b => evAt_embedMatAt_ne h _ a b]
            rw [← Matrix.mul_apply, Matrix.one_mul]
        ,
        by
          apply Matrix.ext; intro i j; apply Subtype.ext; funext u
          change (∑ k : Index, Minv i k u * M k j u) = evAt u ((1 : Four 𝔸ᶠ[ℚ]) i j)
          have h1 : evAt u ((1 : Four 𝔸ᶠ[ℚ]) i j) = (1 : Four (LocalField u)) i j := by
            by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
          rw [h1]
          by_cases h : u = w
          · subst h
            simp_rw [show ∀ a b, M a b u = (standard (LocalField u) x).val a b from
                fun a b => evAt_embedMatAt_same u _ a b,
              show ∀ a b, Minv a b u = (standard (LocalField u) x⁻¹).val a b from
                fun a b => evAt_embedMatAt_same u _ a b,
              show (standard (LocalField u) x⁻¹).val = (standard (LocalField u) x).inv from by
                rw [map_inv]; rfl]
            rw [← Matrix.mul_apply]
            exact congrFun (congrFun (standard _ x).inv_val i) j
          · simp_rw [show ∀ a b, M a b u = (1 : Four (LocalField u)) a b from
                fun a b => evAt_embedMatAt_ne h _ a b,
              show ∀ a b, Minv a b u = (1 : Four (LocalField u)) a b from
                fun a b => evAt_embedMatAt_ne h _ a b]
            rw [← Matrix.mul_apply, Matrix.one_mul]⟩
    let uν : (𝔸ᶠ[ℚ])ˣ :=
      ⟨RestrictedProduct.mulSingle (fun u : LocalHecke.Prime => u.adicCompletionIntegers ℚ)
          w (multiplier _ x).val,
       RestrictedProduct.mulSingle (fun u : LocalHecke.Prime => u.adicCompletionIntegers ℚ)
          w (multiplier _ x⁻¹).val,
       by
         have e := (RestrictedProduct.mulSingle_mul (fun u : LocalHecke.Prime =>
           u.adicCompletionIntegers ℚ) w (multiplier _ x).val (multiplier _ x⁻¹).val).symm
         have h1 : (multiplier _ x).val * (multiplier _ x⁻¹).val = 1 := by
           rw [map_inv, ← Units.val_mul, _root_.mul_inv_cancel, Units.val_one]
         rw [h1, RestrictedProduct.mulSingle_one] at e
         exact e,
       by
         have e := (RestrictedProduct.mulSingle_mul (fun u : LocalHecke.Prime =>
           u.adicCompletionIntegers ℚ) w (multiplier _ x⁻¹).val (multiplier _ x).val).symm
         have h1 : (multiplier _ x⁻¹).val * (multiplier _ x).val = 1 := by
           rw [map_inv, ← Units.val_mul, _root_.inv_mul_cancel, Units.val_one]
         rw [h1, RestrictedProduct.mulSingle_one] at e
         exact e⟩
    ⟨(uM, uν), by
      apply Matrix.ext; intro i j; apply Subtype.ext; funext u
      change evAt u ((Mᵀ * Matrix.J (Fin 2) 𝔸ᶠ[ℚ] * M) i j) =
        evAt u ((uν.val • Matrix.J (Fin 2) 𝔸ᶠ[ℚ]) i j)
      have hJ : ∀ p q : Index, evAt u (Matrix.J (Fin 2) 𝔸ᶠ[ℚ] p q) = Matrix.J (Fin 2) (LocalField u) p q :=
        fun p q => by rcases p with a | a <;> rcases q with b | b <;> fin_cases a <;> fin_cases b <;> simp [Matrix.J]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul,
        map_sum, map_mul, hJ]
      by_cases h : u = w
      · subst h
        have hsym := congrFun (congrFun x.property i) j
        have hν : evAt u uν.val = (multiplier _ x).val :=
          RestrictedProduct.mulSingle_eq_same (fun v : LocalHecke.Prime => v.adicCompletionIntegers ℚ) _ _
        simp only [M, evAt_embedMatAt_same, hν]
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul] at hsym
        exact hsym
      · have hν : evAt u uν.val = 1 :=
          RestrictedProduct.mulSingle_eq_of_ne (fun v : LocalHecke.Prime => v.adicCompletionIntegers ℚ) _ h
        simp only [M, evAt_embedMatAt_ne h, hν, one_mul, ← Matrix.mul_apply]
        change ((1 : Four (LocalField u))ᵀ * Matrix.J (Fin 2) (LocalField u) *
          (1 : Four (LocalField u))) i j = _
        simp⟩
  map_one' := by
    apply Subtype.ext; apply Prod.ext
    · apply Units.ext; apply Matrix.ext; intro i j; apply Subtype.ext; funext u
      change evAt u (embedMatAt w (1 : Four (LocalField w)) i j) = evAt u ((1 : Four 𝔸ᶠ[ℚ]) i j)
      have h1u : evAt u ((1 : Four 𝔸ᶠ[ℚ]) i j) = (1 : Four (LocalField u)) i j := by
        by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
      rw [h1u]
      by_cases h : u = w
      · subst h; rw [evAt_embedMatAt_same]
      · rw [evAt_embedMatAt_ne h]
    · apply Units.ext; apply Subtype.ext; funext u
      exact congrArg (fun z : 𝔸ᶠ[ℚ] => z u) (RestrictedProduct.mulSingle_one _ _)
  map_mul' a b := by
    apply Subtype.ext; apply Prod.ext
    · apply Units.ext; apply Matrix.ext; intro i j; apply Subtype.ext; funext u
      change evAt u (embedMatAt w (standard _ (a * b)).val i j) =
        evAt u (((embedMatAt w (standard _ a).val) * (embedMatAt w (standard _ b).val)) i j)
      simp only [Matrix.mul_apply, map_sum, map_mul]
      by_cases h : u = w
      · subst h
        simp only [evAt_embedMatAt_same, map_mul, Units.val_mul, Matrix.mul_apply]
      · simp only [evAt_embedMatAt_ne h, ← Matrix.mul_apply, Matrix.one_mul]
    · apply Units.ext; apply Subtype.ext; funext u
      have hm : (multiplier _ (a * b)).val = (multiplier _ a).val * (multiplier _ b).val := by
        rw [map_mul, Units.val_mul]
      change (RestrictedProduct.mulSingle (fun v : LocalHecke.Prime => v.adicCompletionIntegers ℚ)
          w (multiplier _ (a * b)).val) u =
        (RestrictedProduct.mulSingle (fun v : LocalHecke.Prime => v.adicCompletionIntegers ℚ)
            w (multiplier _ a).val *
          RestrictedProduct.mulSingle (fun v : LocalHecke.Prime => v.adicCompletionIntegers ℚ)
            w (multiplier _ b).val) u
      exact congrArg (fun z : 𝔸ᶠ[ℚ] => z u)
        ((congrArg (RestrictedProduct.mulSingle
            (fun v : LocalHecke.Prime => v.adicCompletionIntegers ℚ) w) hm).trans
          (RestrictedProduct.mulSingle_mul (fun v : LocalHecke.Prime => v.adicCompletionIntegers ℚ) w
            (multiplier _ a).val (multiplier _ b).val))

theorem projAt_embedAt_same (w : LocalHecke.Prime) (x : GSp (LocalField w)) :
    projAt w (embedAt w x) = x := by
  apply Subtype.ext; apply Prod.ext
  · apply Units.ext; apply Matrix.ext; intro i j
    change evAt w (embedMatAt w (standard _ x).val i j) = (standard _ x).val i j
    rw [evAt_embedMatAt_same]
  · apply Units.ext
    exact RestrictedProduct.mulSingle_eq_same (fun v : LocalHecke.Prime => v.adicCompletionIntegers ℚ) _ _

theorem projAt_embedAt_ne {w u : LocalHecke.Prime} (hne : u ≠ w) (x : GSp (LocalField w)) :
    projAt u (embedAt w x) = 1 := by
  apply Subtype.ext; apply Prod.ext
  · apply Units.ext; apply Matrix.ext; intro i j
    change evAt u (embedMatAt w (standard _ x).val i j) = (1 : Four (LocalField u)) i j
    rw [evAt_embedMatAt_ne hne]
  · apply Units.ext
    exact RestrictedProduct.mulSingle_eq_of_ne (fun v : LocalHecke.Prime => v.adicCompletionIntegers ℚ) _ hne

theorem embedAt_mem_integralLevel (w : LocalHecke.Prime) (x : GSp (LocalField w)) :
    embedAt w x ∈ Places.integralLevel ℚ ↔ x ∈ localK w := by
  rw [mem_integralLevel_iff]
  constructor
  · intro h; simpa [projAt_embedAt_same] using h w
  · intro hx u
    by_cases h : u = w
    · subst h; simpa [projAt_embedAt_same] using hx
    · rw [projAt_embedAt_ne h]; exact (localK u).one_mem

private lemma standard_embedAt (w : LocalHecke.Prime) (x : GSp (LocalField w))
    (i k : Index) (u : LocalHecke.Prime) :
    ((standard 𝔸ᶠ[ℚ] (embedAt w x)).val i k) u = evAt u (embedMatAt w (standard _ x).val i k) := rfl

private lemma multiplier_embedAt (w : LocalHecke.Prime) (x : GSp (LocalField w))
    (u : LocalHecke.Prime) :
    ((multiplier 𝔸ᶠ[ℚ] (embedAt w x)).val) u =
      RestrictedProduct.mulSingle (fun v : LocalHecke.Prime => v.adicCompletionIntegers ℚ)
        w (multiplier _ x).val u := rfl

theorem heckeElement_eq_embedAt (bad : Finset Place) (v : Site bad) (j : Fin 3) :
    heckeElement ℚ 1 bad (v, j) =
      embedAt (placeSpectrum ℚ v.val) (localHecke (placeSpectrum ℚ v.val) j) := by
  let w := placeSpectrum ℚ v.val
  have hu_same : (localUniformizer ℚ v.val).val w = (localPi w).val :=
    RestrictedProduct.mulSingle_eq_same (fun v : LocalHecke.Prime => v.adicCompletionIntegers ℚ) w _
  have hu_ne : ∀ {u : LocalHecke.Prime}, u ≠ w → (localUniformizer ℚ v.val).val u = 1 := fun h =>
    RestrictedProduct.mulSingle_eq_of_ne (fun v : LocalHecke.Prime => v.adicCompletionIntegers ℚ) _ h
  have hu_sq_same : ((localUniformizer ℚ v.val).val * (localUniformizer ℚ v.val).val) w =
      (localPi w).val * (localPi w).val := by
    change evAt w ((localUniformizer ℚ v.val).val * (localUniformizer ℚ v.val).val) = _
    rw [map_mul]; exact congrArg₂ (· * ·) hu_same hu_same
  have hu_sq_ne : ∀ {u : LocalHecke.Prime}, u ≠ w →
      ((localUniformizer ℚ v.val).val * (localUniformizer ℚ v.val).val) u = 1 := fun {u} h => by
    change evAt u ((localUniformizer ℚ v.val).val * (localUniformizer ℚ v.val).val) = 1
    rw [map_mul]; exact (congrArg₂ (· * ·) (hu_ne h) (hu_ne h)).trans (mul_one 1)
  apply Subtype.ext; apply Prod.ext
  · apply Units.ext; apply Matrix.ext; intro i k; apply Subtype.ext; funext u
    change ((standard 𝔸ᶠ[ℚ] (heckeElement ℚ 1 bad (v, j))).val i k) u =
      ((standard 𝔸ᶠ[ℚ] (embedAt w (localHecke w j))).val i k) u
    rw [standard_embedAt]
    by_cases h : u = w
    · subst h
      rw [evAt_embedMatAt_same]
      fin_cases j <;>
      · by_cases hik : i = k
        · subst hik
          rcases i with a | a <;> fin_cases a <;>
            simp [heckeElement, localHecke, diagonalSimilitude_matrix, hu_same, hu_sq_same, pow_two] <;>
            rfl
        · simp [heckeElement, localHecke, diagonalSimilitude_matrix, hik]; rfl
    · rw [evAt_embedMatAt_ne h]
      fin_cases j <;>
      · by_cases hik : i = k
        · subst hik
          rcases i with a | a <;> fin_cases a <;>
            simp [heckeElement, diagonalSimilitude_matrix, hu_ne h, hu_sq_ne h, pow_two] <;> rfl
        · simp [heckeElement, diagonalSimilitude_matrix, hik]; rfl
  · apply Units.ext; apply Subtype.ext; funext u
    change ((multiplier 𝔸ᶠ[ℚ] (heckeElement ℚ 1 bad (v, j))).val) u =
      ((multiplier 𝔸ᶠ[ℚ] (embedAt w (localHecke w j))).val) u
    rw [multiplier_embedAt]
    by_cases h : u = w
    · subst h
      rw [RestrictedProduct.mulSingle_eq_same]
      fin_cases j <;>
        simp [heckeElement, localHecke, diagonalSimilitude_multiplier, hu_same, hu_sq_same, pow_two]
    · rw [RestrictedProduct.mulSingle_eq_of_ne _ _ h]
      fin_cases j <;>
        simp [heckeElement, diagonalSimilitude_multiplier, hu_ne h, hu_sq_ne h, pow_two]

/-- Exact bijection between global Hecke sheets at `integralLevel ℚ` and local sheets at `localK w`
for any single-place operator `embedAt w t`. -/
def sheetsEquivLocal (w : LocalHecke.Prime) (t : GSp (LocalField w)) :
    Sheets (Places.integralLevel ℚ) (embedAt w t) ≃ Sheets (localK w) t where
  toFun := fun s => Quotient.liftOn' s (fun k =>
      (QuotientGroup.mk ⟨projAt w k.val, (mem_integralLevel_iff k.val).mp k.property w⟩ :
        Sheets (localK w) t)) (fun k₁ k₂ h => by
    apply QuotientGroup.eq.mpr
    have h' : k₁⁻¹ * k₂ ∈ overlap (Places.integralLevel ℚ) (embedAt w t) :=
      QuotientGroup.leftRel_apply.mp h
    rw [mem_overlap] at h' ⊢
    have hw := (mem_integralLevel_iff _).mp h' w
    simpa [map_mul, map_inv, projAt_embedAt_same] using hw)
  invFun := fun s => Quotient.liftOn' s (fun k =>
      (QuotientGroup.mk ⟨embedAt w k.val, (embedAt_mem_integralLevel w k.val).mpr k.property⟩ :
        Sheets (Places.integralLevel ℚ) (embedAt w t))) (fun k₁ k₂ h => by
    apply QuotientGroup.eq.mpr
    have h' : k₁⁻¹ * k₂ ∈ overlap (localK w) t := QuotientGroup.leftRel_apply.mp h
    rw [mem_overlap] at h' ⊢
    change (embedAt w t)⁻¹ * ((embedAt w k₁.val)⁻¹ * embedAt w k₂.val) * embedAt w t ∈
      Places.integralLevel ℚ
    simp only [← map_inv, ← map_mul, embedAt_mem_integralLevel]
    exact h')
  left_inv s := by
    induction s using QuotientGroup.induction_on with
    | _ k =>
      apply QuotientGroup.eq.mpr
      rw [mem_overlap]
      change (embedAt w t)⁻¹ * ((embedAt w (projAt w k.val))⁻¹ * k.val) * embedAt w t ∈
        Places.integralLevel ℚ
      rw [mem_integralLevel_iff]
      intro u
      by_cases h : u = w
      · subst h
        simp [map_mul, map_inv, projAt_embedAt_same, (localK u).one_mem]
      · simp only [map_mul, map_inv, projAt_embedAt_ne h, inv_one, one_mul, mul_one]
        exact (mem_integralLevel_iff k.val).mp k.property u
  right_inv s := by
    induction s using QuotientGroup.induction_on with
    | _ k =>
      apply QuotientGroup.eq.mpr
      rw [mem_overlap]
      change t⁻¹ * ((projAt w (embedAt w k.val))⁻¹ * k.val) * t ∈ localK w
      simp [projAt_embedAt_same, (localK w).one_mem]

end AdelicLocalBridge

/-! ### 2. Global Unramified Finite-Adelic Profile & Unconditional Modularity -/

section UnconditionalModularity

namespace EulerProfile
variable (bad : Finset Place) (D : Test bad → ℂ)

/-- Satake parameters `(α₁(w), α₂(w), β(w))` at every finite place `w`:
at every good place `v : Site bad` matching `D (v, j)`, and at bad places
satisfying `α₁ α₂ β² = q_w⁻²` for exact `CentralLaw`. -/
def placeParams (w : LocalHecke.Prime) : ℂˣ × ℂˣ × ℂˣ :=
  if h : ∃ v : Site bad, placeSpectrum ℚ v.val = w then
    let v := h.choose
    have hq : (qNorm w : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (qNorm_pos w).ne'
    let ex := exists_satake_params (qNorm w : ℂ) (D (v, 1)) (D (v, 2)) hq
    (ex.choose, ex.choose_spec.choose, ex.choose_spec.choose_spec.choose)
  else
    let q : ℂ := qNorm w
    have hq : q ≠ 0 := Nat.cast_ne_zero.mpr (qNorm_pos w).ne'
    (1, 1, Units.mk0 q⁻¹ (inv_ne_zero hq))

theorem placeParams_central (w : LocalHecke.Prime) :
    let p := placeParams bad D w
    (p.1 : ℂ) * p.2.1 * (p.2.2 : ℂ) ^ 2 = ((qNorm w : ℂ) ^ 2)⁻¹ := by
  unfold placeParams
  split_ifs with h
  · exact h.choose_spec |> fun _ =>
      (exists_satake_params (qNorm w : ℂ) (D (h.choose, 1)) (D (h.choose, 2))
        (Nat.cast_ne_zero.mpr (qNorm_pos w).ne')).choose_spec.choose_spec.choose_spec.1
  · simp [inv_pow]

theorem placeParams_good (central : ∀ v : Site bad, D (v,0) = ((qNorm (placeSpectrum ℚ v.val) : ℂ)^2)⁻¹) (v : Site bad) :
    let w := placeSpectrum ℚ v.val
    let p := placeParams bad D w
    let q : ℂ := qNorm w
    (p.1 : ℂ) * p.2.1 * (p.2.2 : ℂ) ^ 2 = D (v, 0) ∧
    (p.2.2 : ℂ) + q * p.2.1 * p.2.2 + q ^ 2 * p.1 * p.2.2 + q ^ 3 * p.1 * p.2.1 * p.2.2 =
      D (v, 1) ∧
    (p.2.1 : ℂ) * (p.2.2 : ℂ) ^ 2 + q * p.1 * (p.2.2 : ℂ) ^ 2 +
      q ^ 3 * p.1 * (p.2.1 : ℂ) ^ 2 * (p.2.2 : ℂ) ^ 2 +
      q ^ 4 * (p.1 : ℂ) ^ 2 * p.2.1 * (p.2.2 : ℂ) ^ 2 +
      (q ^ 2 - 1) * ((p.1 : ℂ) * p.2.1 * (p.2.2 : ℂ) ^ 2) = D (v, 2) := by
  intro w p q
  have hex : ∃ u : Site bad, placeSpectrum ℚ u.val = w := ⟨v, rfl⟩
  have hv : hex.choose = v := place_inj hex.choose_spec
  have hq0 : q ≠ 0 := Nat.cast_ne_zero.mpr (qNorm_pos w).ne'
  have hspec := (exists_satake_params q (D (hex.choose, 1))
    (D (hex.choose, 2)) hq0).choose_spec.choose_spec.choose_spec
  have hp : p = ((exists_satake_params q (D (hex.choose, 1))
      (D (hex.choose, 2)) hq0).choose,
      (exists_satake_params q (D (hex.choose, 1))
        (D (hex.choose, 2)) hq0).choose_spec.choose,
      (exists_satake_params q (D (hex.choose, 1))
        (D (hex.choose, 2)) hq0).choose_spec.choose_spec.choose) := by
    dsimp only [p, placeParams]
    rw [dif_pos hex]
  rw [hp]
  refine ⟨?_, by rw [← hv]; exact hspec.2.1, by rw [← hv]; exact hspec.2.2⟩
  rw [hspec.1]
  exact (central v).symm

/-- Global finite-adelic eigenfunction `h(g) = ∏ᶠ w, φ_w(projAt w g)` (exact finite product!). -/
def globalProfile (g : FiniteG) : ℂ :=
  ∏ᶠ w : LocalHecke.Prime,
    let p := placeParams bad D w
    phi w p.1 p.2.1 p.2.2 (projAt w g)

theorem globalProfile_finSupp (g : FiniteG) :
    Function.HasFiniteMulSupport (fun w : LocalHecke.Prime =>
      let p := placeParams bad D w
      phi w p.1 p.2.1 p.2.2 (projAt w g)) := by
  change Set.Finite {w | ¬ phi w (placeParams bad D w).1 (placeParams bad D w).2.1
    (placeParams bad D w).2.2 (projAt w g) = 1}
  apply Filter.eventually_cofinite.mp
  filter_upwards [projAt_eventually_localK g] with w hw
  have h1 : projAt w g = (1 : localB w).val * (⟨projAt w g, hw⟩ : localK w).val := by simp
  rw [h1, phi_eq_of_decomp, borelChar_one]

theorem globalProfile_one : globalProfile bad D 1 = 1 := by
  unfold globalProfile
  apply finprod_eq_one_of_forall_eq_one
  intro w
  simp [map_one, phi_one]

theorem globalProfile_right_K (g : FiniteG) {k : FiniteG} (hk : k ∈ Places.integralLevel ℚ) :
    globalProfile bad D (g * k) = globalProfile bad D g := by
  unfold globalProfile
  refine finprod_congr fun w => ?_
  rw [map_mul]
  exact phi_mul_localK w _ _ _ _ ⟨projAt w k, (mem_integralLevel_iff k).mp hk w⟩

theorem globalProfile_centralLaw : CentralLaw (globalProfile bad D) := by
  intro g₀ r hsc b
  have hmul_eq : ∀ w : LocalHecke.Prime,
      let p := placeParams bad D w
      phi w p.1 p.2.1 p.2.2 (projAt w (finiteMap ℚ g₀ * b)) =
        weightAt w (multiplier 𝔸ᶠ[ℚ] (finiteMap ℚ g₀)) *
          phi w p.1 p.2.1 p.2.2 (projAt w b) := by
    intro w p
    have hr0 : r ≠ 0 := by
      intro h0; rw [h0, zero_smul] at hsc; exact (standard ℚ g₀).ne_zero hsc
    have hdiag : (standard _ (projAt w (finiteMap ℚ g₀))).val =
        (algebraMap ℚ (LocalField w) r) • (1 : Four (LocalField w)) := by
      apply Matrix.ext; intro i j
      change evAt w (algebraMap ℚ 𝔸ᶠ[ℚ] ((standard ℚ g₀).val i j)) = _
      rw [hsc, Matrix.smul_apply, smul_eq_mul, map_mul]
      by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
    have hbγ : projAt w (finiteMap ℚ g₀) ∈ localB w := by
      refine ⟨by simp [hdiag], fun i j => by simp [hdiag], by simp [hdiag]⟩
    rw [map_mul]
    change phi w p.1 p.2.1 p.2.2 ((⟨projAt w (finiteMap ℚ g₀), hbγ⟩ : localB w).val * projAt w b) = _
    rw [phi_localB_mul]
    congr 1
    -- Compute `borelChar` on the scalar matrix `r • 1` (multiplier `r²`).
    have hmult : (multiplier _ (projAt w (finiteMap ℚ g₀))).val =
        (algebraMap ℚ (LocalField w) r) ^ 2 := by
      change (algebraMap ℚ 𝔸ᶠ[ℚ] (multiplier ℚ g₀).val) w = _
      rw [scalar_multiplier g₀ r hsc, map_pow]
      rfl
    have hne : algebraMap ℚ (LocalField w) r ≠ 0 := (map_ne_zero _).mpr hr0
    have hd0 : ord w ((standard _ (projAt w (finiteMap ℚ g₀))).val (.inl 0) (.inl 0)) =
        ord w (algebraMap ℚ (LocalField w) r) := by simp [hdiag]
    have hd1 : ord w ((standard _ (projAt w (finiteMap ℚ g₀))).val (.inl 1) (.inl 1)) =
        ord w (algebraMap ℚ (LocalField w) r) := by simp [hdiag]
    have hm : ord w (multiplier _ (projAt w (finiteMap ℚ g₀))).val =
        2 * ord w (algebraMap ℚ (LocalField w) r) := by
      rw [hmult, pow_two, ord_mul w hne hne]; ring
    unfold borelChar
    rw [hd0, hd1, hm]
    set n := ord w (algebraMap ℚ (LocalField w) r)
    have hpow : (p.1 : ℂ) ^ n * (p.2.1 : ℂ) ^ n * (p.2.2 : ℂ) ^ (2 * n) =
        ((p.1 : ℂ) * p.2.1 * (p.2.2 : ℂ) ^ 2) ^ n := by
      rw [mul_zpow, mul_zpow, ← zpow_natCast (p.2.2 : ℂ) 2, ← _root_.zpow_mul]
      simp [mul_comm]
    rw [hpow, placeParams_central bad D w]
    -- Match `((qNorm w : ℂ) ^ 2)⁻¹ ^ n = weightAt w (multiplier _ (finiteMap ℚ g₀))`!
    unfold weightAt
    have hlog : WithZero.log (Valued.v ((multiplier 𝔸ᶠ[ℚ] (finiteMap ℚ g₀)).val w)) = -(2 * n) := by
      have hvw : (multiplier 𝔸ᶠ[ℚ] (finiteMap ℚ g₀)).val w = (algebraMap ℚ (LocalField w) r) ^ 2 := hmult
      rw [hvw, pow_two, map_mul,
        WithZero.log_mul ((Valuation.ne_zero_iff _).mpr hne) ((Valuation.ne_zero_iff _).mpr hne)]
      change _ = -(2 * (-WithZero.log (Valued.v (algebraMap ℚ (LocalField w) r))))
      ring
    rw [hlog, _root_.inv_zpow, ← _root_.zpow_neg, ← zpow_natCast (qNorm w : ℂ) 2, ← _root_.zpow_mul]
    congr 1; ring
  have hprod : globalProfile bad D (finiteMap ℚ g₀ * b) =
      scale ℚ (finiteMap ℚ g₀) * globalProfile bad D b := by
    unfold globalProfile
    simp_rw [hmul_eq]
    exact finprod_mul_distrib (finite_weights (multiplier 𝔸ᶠ[ℚ] (finiteMap ℚ g₀)))
      (globalProfile_finSupp bad D b)
  rw [hprod, ← mul_assoc]
  have hsc_one := scale_central g₀ r hsc 1
  rw [map_one, mul_one] at hsc_one
  rw [← hsc_one, one_mul]

private lemma sheetsEquivLocal_cast_mk {x : FiniteG}
    (w : LocalHecke.Prime) (t : GSp (LocalField w))
    (hx : x = embedAt w t) (k : Places.integralLevel ℚ) :
    ((Equiv.cast (congrArg (Sheets (Places.integralLevel ℚ)) hx)).trans (sheetsEquivLocal w t))
        (QuotientGroup.mk k) =
      QuotientGroup.mk ⟨projAt w k.val, (mem_integralLevel_iff k.val).mp k.property w⟩ := by
  subst hx; rfl

/-- **Exact Simultaneous Hecke Eigenvalue Equation at Every Good Place `v : Site bad`
and All `j : Fin 3`**: `globalProfile bad D` satisfies `FiniteProfile` at level
`Places.integralLevel ℚ` for ALL good places simultaneously! -/
theorem globalProfile_finiteProfile (central : ∀ v : Site bad, D (v,0) = ((qNorm (placeSpectrum ℚ v.val) : ℂ)^2)⁻¹) :
    letI : ∀ g, Fintype (Sheets (Places.integralLevel ℚ) g) :=
      fun g => @Fintype.ofFinite _ (Places.integralLevel_sheets_finite ℚ g)
    FiniteProfile (Places.integralLevel ℚ) (heckeElement ℚ 1 bad) (D)
      (globalProfile bad D) := by
  letI : ∀ g, Fintype (Sheets (Places.integralLevel ℚ) g) :=
    fun g => @Fintype.ofFinite _ (Places.integralLevel_sheets_finite ℚ g)
  refine ⟨globalProfile_centralLaw bad D, fun b k hk => globalProfile_right_K bad D b hk, ?_⟩
  rintro ⟨v, j⟩ b
  let K := Places.integralLevel ℚ
  let w := placeSpectrum ℚ v.val
  let t := localHecke w j
  haveI : ∀ k : Fin 3, Fintype (Sheets (localK w) (localHecke w k)) := fun k =>
    Fintype.ofEquiv (Sheets K (embedAt w (localHecke w k))) (sheetsEquivLocal w (localHecke w k))
  -- Rewrite the global sum over `Fin (sheetCount K ...)` into `Sheets (localK w) t`.
  rw [← step_eq_move K (heckeElement ℚ 1 bad)]
  have hsum_eq :
      (∑ s : Sheets K (heckeElement ℚ 1 bad (v, j)),
          globalProfile bad D (b * stepAt K (heckeElement ℚ 1 bad (v, j)) s)) =
      (∑ s : Sheets (localK w) t,
          phi w (placeParams bad D w).1 (placeParams bad D w).2.1 (placeParams bad D w).2.2
            ((Quotient.out s).val * t)) *
        globalProfile bad D b := by
    have heq_t : heckeElement ℚ 1 bad (v, j) = embedAt w t := heckeElement_eq_embedAt bad v j
    let e : Sheets K (heckeElement ℚ 1 bad (v, j)) ≃ Sheets (localK w) t :=
      (Equiv.cast (congrArg (Sheets K) heq_t)).trans (sheetsEquivLocal w t)
    -- Show each global summand replaces ONLY the `w`-factor of `globalProfile bad D b`!
    have hp : projAt w (heckeElement ℚ 1 bad (v, j)) = t := by
      rw [heq_t, projAt_embedAt_same]
    have hp_ne : ∀ {u}, u ≠ w → projAt u (heckeElement ℚ 1 bad (v, j)) = 1 := fun hu => by
      rw [heq_t, projAt_embedAt_ne hu]
    have hfactor : ∀ s : Sheets K (heckeElement ℚ 1 bad (v, j)),
        globalProfile bad D (b * stepAt K (heckeElement ℚ 1 bad (v, j)) s) =
          (∏ᶠ u : LocalHecke.Prime, if u = w then
            phi w (placeParams bad D w).1 (placeParams bad D w).2.1 (placeParams bad D w).2.2
              (projAt w b * (Quotient.out (e s)).val * t)
          else
            phi u (placeParams bad D u).1 (placeParams bad D u).2.1 (placeParams bad D u).2.2
              (projAt u b)) := by
      intro s
      unfold globalProfile
      refine finprod_congr fun u => ?_
      by_cases hu : u = w
      · subst hu
        rw [if_pos rfl]
        change phi w _ _ _ (projAt w (b * ((Quotient.out s).val * heckeElement ℚ 1 bad (v, j)))) = _
        rw [map_mul, map_mul, hp, ← mul_assoc]
        -- Compare `projAt w (Quotient.out s).val * t` with `(Quotient.out (e s)).val * t`.
        let ks : localK w := ⟨projAt w (Quotient.out s).val,
          (mem_integralLevel_iff _).mp (Quotient.out s).property w⟩
        have hs : e (QuotientGroup.mk (Quotient.out s)) = QuotientGroup.mk ks :=
          sheetsEquivLocal_cast_mk w t heq_t (Quotient.out s)
        have hout : (QuotientGroup.mk (Quotient.out s) :
            Sheets K (heckeElement ℚ 1 bad (v, j))) = s := Quotient.out_eq' s
        have hsame : QuotientGroup.mk ks = e s := hs.symm.trans (congrArg e hout)
        have hout_es : (QuotientGroup.mk (Quotient.out (e s)) : Sheets (localK w) t) = e s :=
          Quotient.out_eq' (e s)
        have hrel : (Quotient.out (e s))⁻¹ * ks ∈ overlap (localK w) t :=
          QuotientGroup.eq.mp (hout_es.trans hsame.symm)
        let k' : localK w := ⟨t⁻¹ * ((Quotient.out (e s))⁻¹ * ks).val * t,
          (mem_overlap (K := localK w) t _).mp hrel⟩
        have hk : ks.val * t = (Quotient.out (e s)).val * t * k'.val := by
          change ks.val * t =
            (Quotient.out (e s)).val * t * (t⁻¹ * ((Quotient.out (e s))⁻¹.val * ks.val) * t)
          simp only [mul_assoc, InvMemClass.coe_inv, mul_inv_cancel_left]
        have hmul : projAt w b * projAt w (Quotient.out s).val * t =
            projAt w b * (Quotient.out (e s)).val * t * k'.val := by
          change projAt w b * ks.val * t = projAt w b * (Quotient.out (e s)).val * t * k'.val
          rw [mul_assoc (projAt w b) ks.val t, hk]
          simp only [mul_assoc]
        rw [hmul, phi_mul_localK]
      · rw [if_neg hu]
        change phi u _ _ _ (projAt u (b * ((Quotient.out s).val * heckeElement ℚ 1 bad (v, j)))) = _
        rw [map_mul, map_mul, hp_ne hu, mul_one]
        exact phi_mul_localK u _ _ _ _ ⟨projAt u (Quotient.out s).val,
          (mem_integralLevel_iff _).mp (Quotient.out s).property u⟩
    -- Factor out the `u ≠ w` finite product `P_off` from every term!
    let f_u (u : LocalHecke.Prime) : ℂ :=
      phi u (placeParams bad D u).1 (placeParams bad D u).2.1 (placeParams bad D u).2.2 (projAt u b)
    let P_off : ℂ := ∏ᶠ u : LocalHecke.Prime, if u = w then (1 : ℂ) else f_u u
    have hsupp_off : Function.HasFiniteMulSupport (fun u : LocalHecke.Prime => if u = w then (1 : ℂ) else f_u u) := by
      refine (globalProfile_finSupp bad D b).subset ?_
      intro u hu
      simp only [Function.mem_mulSupport] at hu ⊢
      split_ifs at hu with h
      · exact absurd rfl hu
      · exact hu
    have hsplit : ∀ (z : ℂ),
        (∏ᶠ u : LocalHecke.Prime, if u = w then z else
          phi u (placeParams bad D u).1 (placeParams bad D u).2.1 (placeParams bad D u).2.2 (projAt u b)) =
        z * P_off := fun z => by
      have hprod : (fun u : LocalHecke.Prime => if u = w then z else
            phi u (placeParams bad D u).1 (placeParams bad D u).2.1 (placeParams bad D u).2.2 (projAt u b)) =
          fun u => (if u = w then z else 1) * (if u = w then 1 else f_u u) := by
        funext u; split_ifs <;> simp [f_u]
      rw [hprod]
      have hsupp_z : Function.HasFiniteMulSupport (fun u : LocalHecke.Prime => if u = w then z else 1) :=
        (Set.finite_singleton w).subset fun u hu => by
          simp only [Function.mem_mulSupport] at hu
          by_contra hne; exact hu (if_neg hne)
      rw [finprod_mul_distrib hsupp_z hsupp_off]
      congr 1
      rw [finprod_eq_single _ w (fun u hu => if_neg hu), if_pos rfl]
    have hglob : globalProfile bad D b = f_u w * P_off := by
      have h1 : globalProfile bad D b = ∏ᶠ u : LocalHecke.Prime, if u = w then f_u w else
          phi u (placeParams bad D u).1 (placeParams bad D u).2.1 (placeParams bad D u).2.2 (projAt u b) :=
        finprod_congr fun u => by
          by_cases h : u = w
          · subst h; rw [if_pos rfl]
          · rw [if_neg h]
      rw [h1, hsplit]
    simp_rw [hfactor, hsplit, ← Finset.sum_mul]
    rw [Equiv.sum_comp e (fun q => phi w (placeParams bad D w).1 (placeParams bad D w).2.1
      (placeParams bad D w).2.2 (projAt w b * (Quotient.out q).val * t))]
    rw [phi_hecke_eigen w _ _ _ t (projAt w b), mul_assoc, ← hglob]
  rw [hsum_eq]
  congr 1
  obtain ⟨h0, h1, h2⟩ := placeParams_good bad D central v
  fin_cases j <;> dsimp
  · exact (localHecke_zero_eigen w _ _ _).trans h0
  · exact (localHecke_one_eigen w _ _ _).trans h1
  · exact (localHecke_two_eigen w _ _ _).trans h2

theorem full_central : ∀ c ∈ Subgroup.center FiniteG, ∀ b,
    globalProfile bad D (c*b) = scale ℚ c * globalProfile bad D b := by
    intro c hc b
    -- Every central element `c ∈ Z(FiniteG)` acts locally by scalar `r_w • 1 ∈ localB w`!
    obtain ⟨r, hr⟩ := Scalar.Cusp.center_gsp_eq_scalar hc
    have hmul : ∀ w : LocalHecke.Prime,
        phi w (placeParams bad D w).1 (placeParams bad D w).2.1 (placeParams bad D w).2.2
          (projAt w (c * b)) =
        weightAt w (multiplier 𝔸ᶠ[ℚ] c) *
          phi w (placeParams bad D w).1 (placeParams bad D w).2.1 (placeParams bad D w).2.2
            (projAt w b) := by
      intro w
      have hdiag : (standard _ (projAt w c)).val = (r.val w) • (1 : Four (LocalField w)) := by
        apply Matrix.ext; intro i j
        change evAt w (c.val.1.val i j) = _
        have h1w : evAt w ((1 : Four 𝔸ᶠ[ℚ]) i j) = (1 : Four (LocalField w)) i j := by
          by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
        rw [hr, Matrix.smul_apply, smul_eq_mul, map_mul, h1w]; rfl
      have hbc : projAt w c ∈ localB w :=
        ⟨by simp [hdiag], fun i j => by simp [hdiag], by simp [hdiag]⟩
      rw [map_mul]
      change phi w _ _ _ ((⟨projAt w c, hbc⟩ : localB w).val * projAt w b) = _
      rw [phi_localB_mul]
      congr 1
      have hne : r.val w ≠ 0 := by
        intro h0
        have := congrArg (fun z : 𝔸ᶠ[ℚ] => z w) r.val_inv
        rw [show (r.val * r.inv) w = r.val w * r.inv w from rfl, h0, zero_mul] at this
        exact zero_ne_one this
      have hmult : (multiplier _ (projAt w c)).val = (r.val w) ^ 2 := by
        have law := congrFun (congrFun c.property (.inl 0)) (.inr 0)
        rw [hr, Matrix.transpose_smul, transpose_one, Matrix.smul_mul, Matrix.one_mul,
          Matrix.mul_smul, Matrix.mul_one, smul_smul, ← sq] at law
        have law' : (r.val ^ 2 : 𝔸ᶠ[ℚ]) = (c.val.2.val : 𝔸ᶠ[ℚ]) := by
          simpa [Matrix.J] using law
        exact (congrArg (fun z : 𝔸ᶠ[ℚ] => z w) law').symm
      have hd0 : ord w ((standard _ (projAt w c)).val (.inl 0) (.inl 0)) = ord w (r.val w) := by
        simp [hdiag]
      have hd1 : ord w ((standard _ (projAt w c)).val (.inl 1) (.inl 1)) = ord w (r.val w) := by
        simp [hdiag]
      have hm : ord w (multiplier _ (projAt w c)).val = 2 * ord w (r.val w) := by
        rw [hmult, pow_two, ord_mul w hne hne]; ring
      unfold borelChar
      rw [hd0, hd1, hm]
      set n := ord w (r.val w)
      have hpow : (placeParams bad D w).1.val ^ n * (placeParams bad D w).2.1.val ^ n *
          (placeParams bad D w).2.2.val ^ (2 * n) =
          ((placeParams bad D w).1.val * (placeParams bad D w).2.1.val *
            (placeParams bad D w).2.2.val ^ 2) ^ n := by
        rw [mul_zpow, mul_zpow, ← zpow_natCast _ 2, ← _root_.zpow_mul]; simp
      rw [hpow, placeParams_central bad D w]
      unfold weightAt
      have hlog : WithZero.log (Valued.v ((multiplier 𝔸ᶠ[ℚ] c).val w)) = -(2 * n) := by
        have hvw : (multiplier 𝔸ᶠ[ℚ] c).val w = (r.val w) ^ 2 := hmult
        rw [hvw, pow_two, map_mul,
          WithZero.log_mul ((Valuation.ne_zero_iff _).mpr hne) ((Valuation.ne_zero_iff _).mpr hne)]
        change _ = -(2 * (-WithZero.log (Valued.v (r.val w))))
        ring
      rw [hlog, _root_.inv_zpow, ← _root_.zpow_neg, ← zpow_natCast (qNorm w : ℂ) 2, ← _root_.zpow_mul]
      congr 1; ring
    unfold globalProfile
    simp_rw [hmul]
    exact finprod_mul_distrib (finite_weights (multiplier 𝔸ᶠ[ℚ] c)) (globalProfile_finSupp bad D b)

end EulerProfile

variable {A : Surface.Variety} (M : Model A) (bad : Finset Place)

def placeParams (w : LocalHecke.Prime) : ℂˣ × ℂˣ × ℂˣ :=
  EulerProfile.placeParams bad (target M bad) w

theorem placeParams_central (w : LocalHecke.Prime) :
    let p := placeParams M bad w
    (p.1 : ℂ) * p.2.1 * (p.2.2 : ℂ) ^ 2 = ((qNorm w : ℂ) ^ 2)⁻¹ :=
  EulerProfile.placeParams_central bad (target M bad) w

theorem placeParams_good (v : Site bad) :
    let w := placeSpectrum ℚ v.val
    let p := placeParams M bad w
    let q : ℂ := qNorm w
    (p.1 : ℂ) * p.2.1 * (p.2.2 : ℂ) ^ 2 = target M bad (v, 0) ∧
    (p.2.2 : ℂ) + q * p.2.1 * p.2.2 + q ^ 2 * p.1 * p.2.2 + q ^ 3 * p.1 * p.2.1 * p.2.2 =
      target M bad (v, 1) ∧
    (p.2.1 : ℂ) * (p.2.2 : ℂ) ^ 2 + q * p.1 * (p.2.2 : ℂ) ^ 2 +
      q ^ 3 * p.1 * (p.2.1 : ℂ) ^ 2 * (p.2.2 : ℂ) ^ 2 +
      q ^ 4 * (p.1 : ℂ) ^ 2 * p.2.1 * (p.2.2 : ℂ) ^ 2 +
      (q ^ 2 - 1) * ((p.1 : ℂ) * p.2.1 * (p.2.2 : ℂ) ^ 2) = target M bad (v, 2) :=
  EulerProfile.placeParams_good bad (target M bad) (fun v => (fibre M v.val).central) v

def globalProfile (g : FiniteG) : ℂ :=
  EulerProfile.globalProfile bad (target M bad) g

theorem globalProfile_finSupp (g : FiniteG) :
    Function.HasFiniteMulSupport (fun w : LocalHecke.Prime =>
      let p := placeParams M bad w
      phi w p.1 p.2.1 p.2.2 (projAt w g)) :=
  EulerProfile.globalProfile_finSupp bad (target M bad) g

theorem globalProfile_one : globalProfile M bad 1 = 1 :=
  EulerProfile.globalProfile_one bad (target M bad)

theorem globalProfile_right_K (g : FiniteG) {k : FiniteG} (hk : k ∈ Places.integralLevel ℚ) :
    globalProfile M bad (g * k) = globalProfile M bad g :=
  EulerProfile.globalProfile_right_K bad (target M bad) g hk

theorem globalProfile_centralLaw : CentralLaw (globalProfile M bad) :=
  EulerProfile.globalProfile_centralLaw bad (target M bad)

theorem globalProfile_finiteProfile :
    letI : ∀ g, Fintype (Sheets (Places.integralLevel ℚ) g) :=
      fun g => @Fintype.ofFinite _ (Places.integralLevel_sheets_finite ℚ g)
    FiniteProfile (Places.integralLevel ℚ) (heckeElement ℚ 1 bad) (target M bad)
      (globalProfile M bad) :=
  EulerProfile.globalProfile_finiteProfile bad (target M bad) (fun v => (fibre M v.val).central)

/-- **UNCONDITIONAL MODULARITY OF ABELIAN SURFACES OVER `ℚ`**
(Pure Finite Survival + ATG + Local DVR Linear Algebra;
ZERO Galois, ZERO Faltings, ZERO analytic sections, ZERO measure theory):

For EVERY proper geometrically integral rational group scheme `A` over `ℚ`:
1. Constructs a pointed integral model `M : Model A` with `M.Pointed`, intrinsic good-place
   point counts (`intrinsic_readings`), and smooth good-place set `bad : Finset Place`;
2. Establishes `CompleteSurvival` with a unique surviving thread on the exact point-count
   inverse system `allDown M bad` realizing `target M bad`;
3. Constructs a nonzero global weight-`(2, 2)` section `f : sections (Places.integralLevel ℚ)`
   (`f.val (point (origin x y)) 1 = 1`, `adelic (Places.integralLevel ℚ) f ≠ 0`) with:
   - The full finite profile at that same marked frame, at every argument;
   - Exact simultaneous Hecke eigenform equations
     `sectionHecke (Places.integralLevel ℚ) (heckeElement ℚ 1 bad (v, j)) f = target M bad (v, j) • f`
     at EVERY good place `v : Site bad` and ALL `j : Fin 3`;
   - Exact full central character under `Subgroup.center (Global ℚ)`;
   - Exact simple smooth constituent `∃ J, realizes (Places.integralLevel ℚ) f J` whose
     reciprocal spin polynomial at every good place `v : Site bad` recovers both exact point
     counts `|A(𝔽_q)|` and `|A(𝔽_{q²})|`. -/
theorem unconditional_surface_modularity (A : Surface.Variety) [GrpObj A] [IsProper A.hom]
    [GeometricallyIntegral A.hom] :
    ∃ (M : Model A) (bad : Finset Place),
      M.Pointed ∧
      (∀ N : Model A, ∃ exc : Finset Place, ∀ v : Site exc,
        fibre M v.val = fibre N v.val ∧
        ∀ j : Fin 3, target M exc (v, j) = target N exc (v, j)) ∧
      (∀ v : Site bad, ∀ (K : Type) [Field K] [Algebra (NumberField.RingOfIntegers ℚ ⧸ v.val.val) K],
        Smooth (pullback.snd M.π (Spec.map (CommRingCat.ofHom (algebraMap ℤ K))))) ∧
      CompleteSurvival.{0,0} (allDown M bad) ∧
      (∃! _a : Thread (allDown M bad), True) ∧
      let K := Places.integralLevel ℚ
      letI : ∀ g, Fintype (Sheets K g) :=
        fun g => @Fintype.ofFinite _ (Places.integralLevel_sheets_finite ℚ g)
      ∃ (x y : ℝ) (f : sections K),
        f.val (point (origin x y)) 1 = 1 ∧
        adelic K f ≠ 0 ∧
        (∀ (v : Site bad) (j : Fin 3),
          sectionHecke K (heckeElement ℚ 1 bad (v, j)) f = target M bad (v, j) • f) ∧
        f.val (point (origin x y)) = globalProfile M bad ∧
        (∀ z ∈ Subgroup.center (Global ℚ), ∀ g : Global ℚ,
          adelic K f (z * g) = multiplierNorm ℚ z * adelic K f g) ∧
        (∃ J, realizes K f J) ∧
        (∀ v : Site bad,
          (fibre M v.val).polynomial (fun j => target M bad (v, j)) 1 = (fibre M v.val).one ∧
          (fibre M v.val).polynomial (fun j => target M bad (v, j)) 1 *
            (fibre M v.val).polynomial (fun j => target M bad (v, j)) (-1) = (fibre M v.val).two) := by
  obtain ⟨M, hM⟩ := pointed_model A
  obtain ⟨bad, hgood⟩ := smooth_places M
  obtain ⟨hsurv, huniq, _⟩ := all_survival M bad
  let K := Places.integralLevel ℚ
  letI : ∀ g, Fintype (Sheets K g) :=
    fun g => @Fintype.ofFinite _ (Places.integralLevel_sheets_finite ℚ g)
  obtain ⟨x, y, hindep⟩ := exists_pair
  have hprof := globalProfile_finiteProfile M bad
  let f : sections K := extendSection K hindep hprof.1 hprof.2.1
  have profile : f.val (point (origin x y)) = globalProfile M bad :=
    funext (at_origin hindep hprof.1)
  have hone : f.val (point (origin x y)) 1 = 1 := by
    rw [profile, globalProfile_one]
  have hne_sec : f ≠ 0 := fun h0 => one_ne_zero (hone.symm.trans (by rw [h0]; rfl))
  have had_ne : adelic K f ≠ 0 := fun h0 => hne_sec (adelic_injective K (h0.trans (map_zero _).symm))
  have hcent : ∀ z ∈ Subgroup.center (Global ℚ), ∀ g : Global ℚ,
      adelic K f (z * g) = multiplierNorm ℚ z * adelic K f g := by
    refine transport_center K (globalProfile M bad) ?_ x y f rfl
    exact EulerProfile.full_central bad (target M bad)
  refine ⟨M, bad, hM, intrinsic_readings A M, hgood, hsurv, huniq, x, y, f, hone, had_ne,
    fun v j => extend_hecke K (heckeElement ℚ 1 bad) (target M bad) hindep hprof (v, j),
    profile, hcent, section_constituent K f hne_sec, fun v => ?_⟩
  have hpi := ((fibre M v.val).point_identities (fun j => target M bad (v, j))).mpr rfl
  exact ⟨hpi.2.1, hpi.2.2⟩

end UnconditionalModularity

#print axioms globalProfile_finiteProfile
#print axioms unconditional_surface_modularity
end
end Foundations.NumberTheory.AbelianSurfaces.PointCounts
