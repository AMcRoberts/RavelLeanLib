import Foundations.NumberTheory.AbelianSurfaces.ATG.Rank

/-! Exact recovery from the very same sums over ordered Hecke occurrences.
Keep the integral polynomial before specialization at any finite precision. -/
namespace Foundations.NumberTheory.AbelianSurfaces.ATG
open Scalar Scalar.Betti Scalar.ArithmeticDiagram Matrix Polynomial AlgebraicGeometry
open Classical
open scoped CategoryTheory.MonObj
noncomputable section
variable {F : Type} [Field F] [NumberField F]
  (K : Subgroup (FinitePart F)) (A : Surface.Variety)
  [CategoryTheory.GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
  {p : ℕ} [Fact p.Prime] (d : Surface.FirstLevel A p) (bad : Finset (Surface.Place F))
  [∀ i, Fintype (Sheets K (heckeElement F p bad i))]

def eigenvalues := Surface.readback bad (Radial.system (Surface.spinFactor A d.basis bad))

def value (f : sections K) (z : FrameOrbit F) (b : FinitePart F)
    (i : Surface.Away F p bad × Fin 3) : ℂ :=
  (∑ r, f.val z (b * path K (heckeElement F p bad) i 1 r)) / f.val z b

theorem value_at (f : sections K)
    (eig : ∀ i, sectionHecke K (heckeElement F p bad i) f = eigenvalues A d bad i • f)
    (z : FrameOrbit F) (b : FinitePart F) (live : f.val z b ≠ 0) :
    value K bad f z b = eigenvalues A d bad := by
  funext i
  rw [value, (path_eq_iff K _ i f _).mpr (eig i) z b, mul_div_cancel_right₀ _ live]

/-- The four coefficients are retained as a single integral polynomial.
The ratios recover the middle coefficient and the negative cubic
coefficient without a polarization or eigenvalue splitting assumption. -/
theorem recovered (f : sections K)
    (eig : ∀ i, sectionHecke K (heckeElement F p bad i) f = eigenvalues A d bad i • f)
    (z : FrameOrbit F) (b : FinitePart F) (live : f.val z b ≠ 0)
    (v : Surface.Away F p bad) :
    let q : ℂ := Surface.placesNorm F p bad v
    let a := value K bad f z b
    let P := Surface.integralFactor A d.basis bad v
    (∀ n, P.map (PadicInt.toZModPow n) = Surface.finiteFactor A d.basis bad n v) ∧
      a (v,0) = (q^2)⁻¹ ∧
      a (v,1) = -Surface.complexRead p (P.coeff 3) ∧
      q*a (v,2)+(q^3+q)*a (v,0) = Surface.complexRead p (P.coeff 2) := by
  rw [value_at K A d bad f eig z b live]
  intro q a P
  have qs : q ≠ 0 := by
    unfold q
    exact_mod_cast (Surface.positive F p bad v).ne'
  have lift (k : ℕ) :
      Surface.complexRead p (P.coeff k) = (Surface.spinFactor A d.basis bad v).coeff k := by
    rw [← Polynomial.coeff_map,Surface.factor_complex]
  have trace : Radial.operator v 1 (Radial.system (Surface.spinFactor A d.basis bad)) 0 =
      -Surface.complexRead p (P.coeff 3) := by
    rw [lift,Surface.spectrum_spin A d.basis bad v 1 (by decide)]
    simp [Radial.system_unit]
  have middle : Radial.operator v 2 (Radial.system (Surface.spinFactor A d.basis bad)) 0 =
      Surface.complexRead p (P.coeff 2) := by
    rw [lift,Surface.spectrum_spin A d.basis bad v 2 (by decide)]
    norm_num [Radial.system_unit]
  refine ⟨fun n => Surface.factor_reduction A d.basis bad n v,?_⟩
  apply (spin_iff q _ _ _ _ _ qs).mpr
  simp only [a,eigenvalues,Surface.readback,trace,middle,q]
  rfl

theorem polarized_factor (f : sections K)
    (eig : ∀ i, sectionHecke K (heckeElement F p bad i) f = eigenvalues A d bad i • f)
    (z : FrameOrbit F) (b : FinitePart F) (live : f.val z b ≠ 0)
    (v : Surface.Away F p bad) :
    let M := Surface.localMatrix A d.basis (Surface.placesFrob F p bad) v
    let q := Surface.placesNorm F p bad v
    Mᵀ * Matrix.J (Fin 2) ℚ_[p] * M = (q : ℚ_[p]) • Matrix.J (Fin 2) ℚ_[p] →
    let a := value K bad f z b
    ∀ x, fullSpin (q : ℂ) (a (v,0)) (a (v,1)) (a (v,2)) x =
      (Surface.spinFactor A d.basis bad v).eval x := by
  rw [value_at K A d bad f eig z b live,eigenvalues,Surface.readings_recovered]
  intro M q law a x
  exact Surface.spin_at A d.basis (Surface.placesFrob F p bad) (Surface.placesNorm F p bad)
    (Surface.coefficientEmbedding p) v (Surface.positive F p bad v) law x

/-- A finite family of unweighted state readings encounters a finite
linear obstruction even though every indexed slot matrix has full rank.
The same finite test works at all finite adelic translates of this frame. -/
theorem finite_state_obstruction (v : Surface.Away F p bad)
    {n : ℕ} (u : Fin n → FrameOrbit F → FinitePart F → ℂ)
    (z : FrameOrbit F) {B : Type} [Finite B] (state : FinitePart F → B)
    (out : B → Fin n → ℂ) (labels : ∀ j x, u j z x = out (state x) j) :
    ∃ U : Finset (FormalRow F), (∀ r ∈ U, Test K (heckeElement F p bad) (eigenvalues A d bad) r) ∧
      ∀ b, (samples u (insert (atPoint z b) U)).rank = (samples u U).rank := by
  classical
  obtain ⟨U,valid,marks⟩ := all_marks K (heckeElement F p bad) (eigenvalues A d bad) u
  refine ⟨U,valid,fun b => ?_⟩
  have fails : ¬ RankTest K (heckeElement F p bad) (eigenvalues A d bad) u z b := by
    intro pass
    obtain ⟨a,live,kill⟩ := simultaneous _ _ _ _ _ _ pass
    obtain ⟨f,eq,all⟩ := section_of_rows _ _ _ _ kill
    have value_ne : f.val z b ≠ 0 := by rw [eq]; exact live
    have eig := all
    rw [eigenvalues,Surface.readings_recovered] at eig
    apply no_finite_table_value K A d bad v f eig z b value_ne
    refine (Set.finite_range (fun j : B => ∑ k, a k * out j k)).subset ?_
    rintro _ ⟨x,rfl⟩
    exact ⟨state x,by rw [eq,combine_unroll];simp only [labels]⟩
  have hit : sample u (atPoint z b) ∈ imageSpan u U :=
    not_not.mp (fun outside => fails ((marks z b).mpr ((samples_strict u U _).mpr outside)))
  have spans : imageSpan u (insert (atPoint z b) U) = imageSpan u U := by
    rw [imageSpan,Finset.coe_insert,Set.image_insert_eq,Submodule.span_insert_eq_span hit]
    rfl
  rw [samples_rank,samples_rank,spans]

/-- Exact algebraic realization, with one fixed mark. The input is
tested by finite sparse systems after the central readback. A separate
geometric step is required for holomorphy and cusp conditions. -/
theorem algebraic_surface_criterion :
    (∃ z b, FiniteTables K (heckeElement F p bad) (eigenvalues A d bad) z b) ↔
      ∃ f : sections K, adelic K f ≠ 0 ∧ (∃ J, realizes K f J) ∧
        ∀ i m z b, ∑ r, f.val z (b * path K (heckeElement F p bad) i m r) =
          eigenvalues A d bad i ^ m * f.val z b := by
  have algebra := algebraic_occurrence K (heckeElement F p bad) (eigenvalues A d bad)
  constructor
  · rintro ⟨z,b,pass⟩
    obtain ⟨f,nf,eig,real⟩ := algebra.mp ⟨z,b,(tables_iff _ _ _ _ _).mp pass⟩
    exact ⟨f,nf,real,fun i m => ((powers K _ i f _).mp (eig i) m).2⟩
  · rintro ⟨f,nf,real,read⟩
    have eqn : ∀ i, sectionHecke K (heckeElement F p bad i) f = eigenvalues A d bad i • f :=
      fun i => (powers K (heckeElement F p bad) i _ _).mpr
        (fun m => ⟨indexed_rank _ _ _ _,read i m⟩)
    obtain ⟨z,b,pass⟩ := algebra.mpr ⟨f,nf,eqn,real⟩
    exact ⟨z,b,(tables_iff _ _ _ _ _).mpr pass⟩
end
end Foundations.NumberTheory.AbelianSurfaces.ATG

