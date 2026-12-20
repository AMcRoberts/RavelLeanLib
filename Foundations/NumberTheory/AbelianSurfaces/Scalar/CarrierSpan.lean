/- Ravel Project, various models
The carrier step of the Pisot proof, on Galois spans.

In `PisotCarrier.no_carrier_of_irreducible` a rational carrier `δ` is cyclic for
`ℚ[M]`, so an equivariant functional vanishing on it vanishes. Here the carrier is
a rank-one element `w φᵀ` of the span of a multiplicative family, for instance a
monodromy logarithm at a toric place. The family spans all matrices exactly when
the orbit of `w` and the co-orbit of `φ` span. For a symplectic family the co-orbit
condition follows from the orbit condition. Hence the frame condition
`uniformFrames` fails on a finite-index subgroup exactly when that subgroup
stabilizes a proper subspace containing the carrier vector. Nothing here depends
on the coefficient prime. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.DeepDescent

namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.TraceComparison
open Matrix
noncomputable section

variable {K n G : Type} [Field K] [Fintype n] [DecidableEq n]

section Monoid
variable [Monoid G]

theorem span_mul_mem (ρ : G →* Matrix n n K) {X Y : Matrix n n K}
    (hX : X ∈ Submodule.span K (Set.range ρ)) (hY : Y ∈ Submodule.span K (Set.range ρ)) :
    X * Y ∈ Submodule.span K (Set.range ρ) := by
  induction hX using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨g, rfl⟩ := hx
    induction hY using Submodule.span_induction with
    | mem y hy => obtain ⟨h, rfl⟩ := hy; exact Submodule.subset_span ⟨g * h, map_mul ρ g h⟩
    | zero => simp
    | add a c _ _ ha hc => rw [mul_add]; exact Submodule.add_mem _ ha hc
    | smul r a _ ha => rw [mul_smul_comm]; exact Submodule.smul_mem _ r ha
  | zero => simp
  | add a c _ _ ha hc => rw [add_mul]; exact Submodule.add_mem _ ha hc
  | smul r a _ ha => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r ha

private theorem vmv_add_left (x x' y : n → K) :
    vecMulVec (x + x') y = vecMulVec x y + vecMulVec x' y := by
  ext i j; simp [vecMulVec_apply, add_mul]
private theorem vmv_add_right (x y y' : n → K) :
    vecMulVec x (y + y') = vecMulVec x y + vecMulVec x y' := by
  ext i j; simp [vecMulVec_apply, mul_add]
private theorem vmv_smul_left (c : K) (x y : n → K) :
    vecMulVec (c • x) y = c • vecMulVec x y := by
  ext i j; simp [vecMulVec_apply, mul_assoc]
private theorem vmv_smul_right (c : K) (x y : n → K) :
    vecMulVec x (c • y) = c • vecMulVec x y := by
  ext i j; simp [vecMulVec_apply, mul_left_comm]
private theorem vmv_sandwich (A B : Matrix n n K) (w φ : n → K) :
    A * vecMulVec w φ * B = vecMulVec (A *ᵥ w) (φ ᵥ* B) := by
  ext i j
  simp only [mul_apply, vecMulVec_apply, mulVec, vecMul, dotProduct, Finset.sum_mul,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

/-- **Carrier span.** A rank-one carrier in the span with spanning orbit and co-orbit
forces the span of the family to be the full matrix algebra. -/
theorem span_of_carrier (ρ : G →* Matrix n n K) (w φ : n → K)
    (carrier : vecMulVec w φ ∈ Submodule.span K (Set.range ρ))
    (orbit : Submodule.span K (Set.range fun g => ρ g *ᵥ w) = ⊤)
    (coorbit : Submodule.span K (Set.range fun g => φ ᵥ* ρ g) = ⊤) :
    Submodule.span K (Set.range ρ) = ⊤ := by
  set D := Submodule.span K (Set.range ρ)
  have base (g h : G) : vecMulVec (ρ g *ᵥ w) (φ ᵥ* ρ h) ∈ D := by
    rw [← vmv_sandwich]
    exact span_mul_mem ρ (span_mul_mem ρ (Submodule.subset_span ⟨g, rfl⟩) carrier)
      (Submodule.subset_span ⟨h, rfl⟩)
  have right (g : G) (y : n → K) : vecMulVec (ρ g *ᵥ w) y ∈ D := by
    have hy : y ∈ Submodule.span K (Set.range fun h => φ ᵥ* ρ h) := by rw [coorbit]; trivial
    induction hy using Submodule.span_induction with
    | mem y hy => obtain ⟨h, rfl⟩ := hy; exact base g h
    | zero => convert D.zero_mem using 1; ext; simp [vecMulVec_apply]
    | add a c _ _ ha hc => rw [vmv_add_right]; exact D.add_mem ha hc
    | smul r a _ ha => rw [vmv_smul_right]; exact D.smul_mem r ha
  have all (x y : n → K) : vecMulVec x y ∈ D := by
    have hx : x ∈ Submodule.span K (Set.range fun g => ρ g *ᵥ w) := by rw [orbit]; trivial
    induction hx using Submodule.span_induction with
    | mem x hx => obtain ⟨g, rfl⟩ := hx; exact right g y
    | zero => convert D.zero_mem using 1; ext; simp [vecMulVec_apply]
    | add a c _ _ ha hc => rw [vmv_add_left]; exact D.add_mem ha hc
    | smul r a _ ha => rw [vmv_smul_left]; exact D.smul_mem r ha
  rw [eq_top_iff]
  intro M _
  rw [Matrix.matrix_eq_sum_single M]
  refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => ?_
  rw [show single i j (M i j) = M i j • single i j (1 : K) by
    rw [Matrix.smul_single, smul_eq_mul, mul_one], single_eq_single_vecMulVec_single]
  exact D.smul_mem _ (all _ _)

/-- Evaluation at a vector. -/
def evalAt (w : n → K) : Matrix n n K →ₗ[K] n → K where
  toFun X := X *ᵥ w
  map_add' X Y := Matrix.add_mulVec X Y w
  map_smul' c X := Matrix.smul_mulVec c X w

/-- Evaluation of a covector. -/
def coevalAt (φ : n → K) : Matrix n n K →ₗ[K] n → K where
  toFun X := φ ᵥ* X
  map_add' X Y := Matrix.vecMul_add X Y φ
  map_smul' c X := Matrix.vecMul_smul φ c X

/-- Conversely, a spanning family moves any nonzero vector onto a spanning set. -/
theorem orbit_of_span (ρ : G →* Matrix n n K) (w : n → K) (hw : w ≠ 0)
    (span : Submodule.span K (Set.range ρ) = ⊤) :
    Submodule.span K (Set.range fun g => ρ g *ᵥ w) = ⊤ := by
  have img : Submodule.map (evalAt w) (Submodule.span K (Set.range ρ)) =
      Submodule.span K (Set.range fun g => ρ g *ᵥ w) := by
    rw [Submodule.map_span, ← Set.range_comp]; rfl
  rw [← img, span, Submodule.map_top, LinearMap.range_eq_top]
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hw
  intro v
  refine ⟨Matrix.of fun i k => if k = j then v i / w j else 0, ?_⟩
  change (Matrix.of fun i k => if k = j then v i / w j else 0) *ᵥ w = v
  funext i
  simp [mulVec, dotProduct, ite_mul, zero_mul, Finset.sum_ite_eq', div_mul_cancel₀ _ hj]

theorem coorbit_of_span (ρ : G →* Matrix n n K) (φ : n → K) (hφ : φ ≠ 0)
    (span : Submodule.span K (Set.range ρ) = ⊤) :
    Submodule.span K (Set.range fun g => φ ᵥ* ρ g) = ⊤ := by
  have img : Submodule.map (coevalAt φ) (Submodule.span K (Set.range ρ)) =
      Submodule.span K (Set.range fun g => φ ᵥ* ρ g) := by
    rw [Submodule.map_span, ← Set.range_comp]; rfl
  rw [← img, span, Submodule.map_top, LinearMap.range_eq_top]
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hφ
  intro v
  refine ⟨Matrix.of fun k i => if k = j then v i / φ j else 0, ?_⟩
  change φ ᵥ* (Matrix.of fun k i => if k = j then v i / φ j else 0) = v
  funext i
  simp [vecMul, dotProduct, mul_ite, mul_zero, Finset.sum_ite_eq',
    mul_div_cancel₀ _ hj]

/-- **The carrier dichotomy.** With a nonzero rank-one carrier in the span, the family
spans all matrices exactly when the carrier vector and covector are cyclic. -/
theorem span_iff_carrier (ρ : G →* Matrix n n K) (w φ : n → K) (hw : w ≠ 0) (hφ : φ ≠ 0)
    (carrier : vecMulVec w φ ∈ Submodule.span K (Set.range ρ)) :
    Submodule.span K (Set.range ρ) = ⊤ ↔
      Submodule.span K (Set.range fun g => ρ g *ᵥ w) = ⊤ ∧
        Submodule.span K (Set.range fun g => φ ᵥ* ρ g) = ⊤ :=
  ⟨fun s => ⟨orbit_of_span ρ w hw s, coorbit_of_span ρ φ hφ s⟩,
    fun h => span_of_carrier ρ w φ carrier h.1 h.2⟩

end Monoid

section Symplectic
variable [Group G]

/-- For a family of symplectic similitudes and the transvection covector `φ = J w`,
the co-orbit condition is the orbit condition. -/
theorem coorbit_of_orbit (ρ : G →* Matrix n n K) (J : Matrix n n K) (hJ : IsUnit J.det)
    (μ : G → K) (hμ : ∀ g, μ g ≠ 0) (sympl : ∀ g, (ρ g)ᵀ * J * ρ g = μ g • J) (w : n → K)
    (orbit : Submodule.span K (Set.range fun g => ρ g *ᵥ w) = ⊤) :
    Submodule.span K (Set.range fun g => (J *ᵥ w) ᵥ* ρ g) = ⊤ := by
  have key (g : G) : (J *ᵥ w) ᵥ* ρ g = μ g • (J *ᵥ (ρ g⁻¹ *ᵥ w)) := by
    have e : (ρ g)ᵀ * J = μ g • (J * ρ g⁻¹) := by
      have := congrArg (· * ρ g⁻¹) (sympl g)
      simp only [Matrix.mul_assoc, ← map_mul, mul_inv_cancel, map_one, Matrix.mul_one,
        Matrix.smul_mul] at this
      exact this
    rw [← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, e, Matrix.smul_mulVec,
      ← Matrix.mulVec_mulVec]
  have sur : Function.Surjective (Matrix.mulVecLin J) := by
    intro v
    refine ⟨J⁻¹ *ᵥ v, ?_⟩
    change J *ᵥ (J⁻¹ *ᵥ v) = v
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hJ, Matrix.one_mulVec]
  have img : Submodule.map (Matrix.mulVecLin J)
      (Submodule.span K (Set.range fun g => ρ g *ᵥ w)) ≤
      Submodule.span K (Set.range fun g => (J *ᵥ w) ᵥ* ρ g) := by
    rw [Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨g, rfl⟩, rfl⟩
    have : Matrix.mulVecLin J (ρ g *ᵥ w) = (μ g⁻¹)⁻¹ • ((J *ᵥ w) ᵥ* ρ g⁻¹) := by
      rw [key, inv_inv, smul_smul, inv_mul_cancel₀ (hμ _), one_smul]; rfl
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨g⁻¹, rfl⟩)
  rw [orbit, Submodule.map_top, LinearMap.range_eq_top.mpr sur] at img
  exact top_unique img

/-- **Symplectic carrier dichotomy.** For a group of symplectic similitudes whose span
contains the transvection carrier `w (J w)ᵀ` with `w ≠ 0`, the span is everything
exactly when the orbit of the carrier vector spans. -/
theorem span_iff_orbit (ρ : G →* Matrix n n K) (J : Matrix n n K) (hJ : IsUnit J.det)
    (μ : G → K) (hμ : ∀ g, μ g ≠ 0) (sympl : ∀ g, (ρ g)ᵀ * J * ρ g = μ g • J) (w : n → K)
    (hw : w ≠ 0) (carrier : vecMulVec w (J *ᵥ w) ∈ Submodule.span K (Set.range ρ)) :
    Submodule.span K (Set.range ρ) = ⊤ ↔
      Submodule.span K (Set.range fun g => ρ g *ᵥ w) = ⊤ :=
  ⟨fun s => orbit_of_span ρ w hw s,
    fun o => span_of_carrier ρ w _ carrier o (coorbit_of_orbit ρ J hJ μ hμ sympl w o)⟩

end Symplectic
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.TraceComparison

namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open Matrix Betti Spin TraceComparison CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
noncomputable section
attribute [local instance] absoluteGalois
variable {p : ℕ} [Fact p.Prime] (A : Variety) [GrpObj A] [IsProper A.hom]
    [GeometricallyIntegral A.hom] (b : Module.Basis Index ℤ_[p] (Integral A p))

/-- The Galois action restricted to a subgroup. -/
def restrictAction (H : Subgroup Galois) : H →* Matrix Index Index ℚ_[p] :=
  (matrixAction b (action A)).comp H.subtype

/-- **Frames from carriers.** If every finite-index subgroup has a rank-one carrier in
its span whose vector and covector are cyclic, the frame condition holds at `p`. -/
theorem frames_of_carrier
    (h : ∀ H : Subgroup Galois, H.FiniteIndex → ∃ w φ : Index → ℚ_[p],
      vecMulVec w φ ∈ Submodule.span ℚ_[p] (Set.range (restrictAction A b H)) ∧
      Submodule.span ℚ_[p] (Set.range fun g => restrictAction A b H g *ᵥ w) = ⊤ ∧
      Submodule.span ℚ_[p] (Set.range fun g => φ ᵥ* restrictAction A b H g) = ⊤) :
    uniformFrames A b := by
  intro H fin
  obtain ⟨w, φ, c, o, co⟩ := h H fin
  have sel := select_words (restrictAction A b H) (span_of_carrier _ w φ c o co)
  rw [show Fintype.card Index * Fintype.card Index = 16 by simp [Index]] at sel
  exact sel

/-- **The positive branch is a carrier subspace.** On a finite-index subgroup whose span
contains a nonzero rank-one carrier, failure of the 16-word frame is equivalent to a
proper invariant span of the carrier vector or covector. -/
theorem no_frame_iff_carrier (H : Subgroup Galois) (w φ : Index → ℚ_[p]) (hw : w ≠ 0)
    (hφ : φ ≠ 0)
    (carrier : vecMulVec w φ ∈ Submodule.span ℚ_[p] (Set.range (restrictAction A b H))) :
    (¬ ∃ a : Fin 16 → H, (gram (fun i => matrixAction b (action A) (a i))).det ≠ 0) ↔
      (Submodule.span ℚ_[p] (Set.range fun g => restrictAction A b H g *ᵥ w) ≠ ⊤ ∨
        Submodule.span ℚ_[p] (Set.range fun g => φ ᵥ* restrictAction A b H g) ≠ ⊤) := by
  rw [← not_and_or, ← span_iff_carrier _ w φ hw hφ carrier, not_iff_not]
  constructor
  · rintro ⟨a, ha⟩
    rw [eq_top_iff]
    intro M _
    obtain ⟨c, rfl⟩ := (full (fun i => restrictAction A b H (a i))
      (by simp [Index]) ha).2 M
    change (∑ i, c i • restrictAction A b H (a i)) ∈ _
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨a i, rfl⟩)
  · intro s
    have sel := select_words (restrictAction A b H) s
    rw [show Fintype.card Index * Fintype.card Index = 16 by simp [Index]] at sel
    exact sel

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
