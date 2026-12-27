import Foundations.NumberTheory.AbelianSurfaces.ATG.Fresh
namespace Foundations.NumberTheory.AbelianSurfaces.ATG
open Scalar Scalar.Betti Scalar.ArithmeticDiagram Scalar.Cusp Matrix NumberField
open Classical
noncomputable section

open AlgebraicGeometry
open scoped CategoryTheory.MonObj
variable (K : Subgroup FiniteG) [∀ a, Fintype (Sheets K a)]
    (compact : IsCompact (K : Set FiniteG)) (A : Surface.Variety)
    [CategoryTheory.GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
    {p : ℕ} [Fact p.Prime] (d : Surface.FirstLevel A p) (bad : Finset (Surface.Place ℚ))

theorem surface_central : CentralData K (eigenvalues A d bad) :=
  fun v => (count_central K A d bad v).symm

include compact in
theorem marked_surface {x y : ℝ} (indep : IndependentPair x y) :
    let z := point (origin x y)
    let t := heckeElement ℚ p bad
    let c := eigenvalues A d bad
    ∃ f : sections K, f.val z 1 = 1 ∧ adelic K f ≠ 0 ∧ (∃ J, realizes K f J) ∧
      (∀ v : Good p bad, sectionHecke K (t (v,0)) f = c (v,0) • f) ∧
      (∀ (v : Good p bad) (j : Fin 3) (b : FiniteG), FiniteUse K p bad b → Unused K v b →
        (sectionHecke K (t (v,j)) f).val z b = c (v,j) * f.val z b) ∧
      (∀ w : List (Label p bad), DistinctPlaces w →
        ∑ u, f.val z (endpoint K (w.map t) u) = (w.map c).prod) := by
  intro z t c
  have central : CentralData K c := surface_central K A d bad
  let op (v : Good p bad) := t (v,0)
  let target (v : Good p bad) := c (v,0)
  have P : FiniteProfile K op target (amplitude K c) := by
    refine ⟨amplitude_rational K c,amplitude_level K compact c,fun v b => ?_⟩
    rw [← step_eq_move]
    exact central_sum K compact c central b v
  obtain ⟨f,read,eig⟩ := marked_extension K op target indep P
  have one : f.val z 1 = 1 := (congrFun read 1).trans (amplitude_one K c central)
  have nz : adelic K f ≠ 0 := by
    intro e
    have zero : f.val z 1 = 0 := congrFun e (origin x y,1)
    exact one_ne_zero (one.symm.trans zero)
  refine ⟨f,one,nz,section_constituent K f (fun e => nz (by rw [e,map_zero])),eig,?_,?_⟩
  · intro v j b fin base
    change (sectionHecke K (heckeElement ℚ p bad (v,j)) f).val (point (origin x y)) b =
      c (v,j) * f.val (point (origin x y)) b
    rw [single_action K (heckeElement ℚ p bad),read,← step_eq_move]
    exact fresh_sum K compact c central b fin v j base
  · intro w legal
    change (∑ u, f.val (point (origin x y)) (endpoint K (w.map (heckeElement ℚ p bad)) u)) = _
    rw [read]
    simpa only [one_mul,amplitude_one K c central,mul_one] using
      fresh_word K compact c central w 1 (finite_one K) legal (fun i _ => unused_one K i.1)

/-- The mark is enough to recover the local coefficients. The input
contains no eigenvector assumption away from this mark. -/
theorem readings_at_mark (f : sections K) (z : FrameOrbit ℚ)
    (one : f.val z 1 = 1)
    (hit : ∀ i, (sectionHecke K (heckeElement ℚ p bad i) f).val z 1 = eigenvalues A d bad i) :
    value K bad f z 1 = eigenvalues A d bad := by
  funext i
  rw [value,← hecke_unfold,pow_one,hit,one,div_one]

section CompactOpen
variable (L : Subgroup FiniteG) (closedLevel : IsCompact (L : Set FiniteG))
    (opened : IsOpen (L : Set FiniteG))

/-- A single algebraic section over Q. All place tests are made on
the same frame at the identity, and arbitrary orders of distinct places
are evaluated on the same section. -/
theorem squarefree_surface {x y : ℝ} (indep : IndependentPair x y) :
    let _ : ∀ a, Fintype (Sheets L a) := localSheets L closedLevel opened
    let z := point (origin x y)
    let t := heckeElement ℚ p bad
    let c := eigenvalues A d bad
    ∃ f : sections L, f.val z 1 = 1 ∧ adelic L f ≠ 0 ∧ (∃ J, realizes L f J) ∧
      (∀ v : Good p bad, sectionHecke L (t (v,0)) f = c (v,0) • f) ∧
      (∀ w : List (Label p bad), DistinctPlaces w →
        ∑ u, f.val z (endpoint L (w.map t) u) = (w.map c).prod) ∧
      value L bad f z 1 = c ∧
      ∀ v : Good p bad,
        let M := Surface.localMatrix A d.basis (Surface.placesFrob ℚ p bad) v
        let q : ℂ := Surface.placesNorm ℚ p bad v
        let a := value L bad f z 1
        let P := Surface.integralFactor A d.basis bad v
        (∀ n, P.map (PadicInt.toZModPow n) = Surface.finiteFactor A d.basis bad n v) ∧
        a (v,0) = (q^2)⁻¹ ∧
        a (v,1) = Surface.coefficientEmbedding p M.trace ∧
        q*a (v,2)+(q^3+q)*a (v,0) = Surface.coefficientEmbedding p (M.charpoly.coeff 2) ∧
        (Mᵀ * Matrix.J (Fin 2) ℚ_[p] * M =
          (Surface.placesNorm ℚ p bad v : ℚ_[p]) • Matrix.J (Fin 2) ℚ_[p] →
          ∀ X, fullSpin q (a (v,0)) (a (v,1)) (a (v,2)) X =
            (Surface.spinFactor A d.basis bad v).eval X) := by
  intro inst z t c
  obtain ⟨f,one,live,rep,central,step,words⟩ := marked_surface L closedLevel A d bad indep
  have hit : ∀ i, (sectionHecke L (t i) f).val z 1 = c i := by
    rintro ⟨v,j⟩
    exact (step v j 1 (finite_one L) (unused_one L v)).trans (by rw [one,mul_one])
  have eq := readings_at_mark L A d bad f z one hit
  refine ⟨f,one,live,rep,central,words,eq,?_⟩
  intro v
  rw [eq,eigenvalues,Surface.readings_recovered]
  intro M q a P
  refine ⟨fun n => Surface.factor_reduction A d.basis bad n v,?_,?_,?_,?_⟩
  · simp [a,Surface.readings,Spin.tested,recoverSpin,q]
  · simp [a,Surface.readings,Spin.tested,recoverSpin,M]
  · have hq : q ≠ 0 := by
      unfold q
      exact_mod_cast (Surface.positive ℚ p bad v).ne'
    simp [a,Surface.readings,Spin.tested,recoverSpin,M]
    unfold q at hq ⊢
    field_simp
    ring
  · intro law X
    exact Surface.spin_at A d.basis (Surface.placesFrob ℚ p bad) (Surface.placesNorm ℚ p bad)
      (Surface.coefficientEmbedding p) v (Surface.positive ℚ p bad v) law X
end CompactOpen
end
end Foundations.NumberTheory.AbelianSurfaces.ATG

