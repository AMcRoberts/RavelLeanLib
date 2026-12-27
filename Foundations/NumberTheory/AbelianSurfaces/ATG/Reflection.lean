import Foundations.NumberTheory.AbelianSurfaces.ATG.Recut
namespace Foundations.NumberTheory.AbelianSurfaces.ATG
open Scalar Scalar.Betti Scalar.ArithmeticDiagram Scalar.Cusp Matrix NumberField
open Classical
noncomputable section

open IsDedekindDomain HeightOneSpectrum
open scoped NumberField.AdeleRing RestrictedProduct

variable {p : ℕ} {bad : Finset (Surface.Place ℚ)}

/-- Locations may repeat freely. At each place the noncentral labels
must occur in the prescribed local order. -/
def Follows (o : Ordering p bad) (w : List (Label p bad)) :=
  ∃ s, SameCuts (noncentral w) (o.word s)

/-- Arbitrarily many uses of one noncentral operator at each place.
The choice of operator can be different at different places. -/
def OnePerPlace (w : List (Label p bad)) :=
  ∀ v, ∃ j : Fin 3, ∀ i ∈ atPrime v (noncentral w), i = (v,j)

theorem follows_repeated (o : Ordering p bad) (w : List (Label p bad)) (h : OnePerPlace w) :
    Follows o w := by
  obtain ⟨s,hs⟩ := order_row o _ (filtered_ordinary w)
  refine ⟨s,fun v => ?_⟩
  obtain ⟨j,hj⟩ := h v
  have perm : (atPrime v (o.word s)).Perm (atPrime v (noncentral w)) := hs.filter _
  have a : atPrime v (noncentral w) =
      List.replicate (atPrime v (noncentral w)).length (v,j) :=
    List.eq_replicate_length.mpr hj
  have b : atPrime v (o.word s) =
      List.replicate (atPrime v (o.word s)).length (v,j) :=
    List.eq_replicate_length.mpr (fun i hi => hj i (perm.mem_iff.mp hi))
  exact a.trans (by rw [← perm.length_eq]; exact b.symm)

variable (K : Subgroup FiniteG) [∀ g, Fintype (Sheets K g)]
    (c : Label p bad → ℂ) (o : Ordering p bad) (z : FrameOrbit ℚ) (f : sections K)

theorem follows_action (ok : MarkedLaws K c o z f) (w : List (Label p bad)) (ord : Follows o w) :
    (actWord K w f).val z 1 = (w.map c).prod := by
  obtain ⟨s,eq⟩ := ord
  apply restore K c f ok.2.2.2.1 w z
  rw [recut_operator K _ _ eq,((recut_perm _ _ eq).map c).prod_eq]
  apply ok.2.2.2.2.2.2
  exact ⟨s,List.filter_eq_self.mpr (fun i hi => decide_eq_true (o.ordinary s i hi))⟩

theorem follows_histories (ok : MarkedLaws K c o z f) (w : List (Label p bad))
    (ord : Follows o w) :
    ∑ i, f.val z (endAt K w i) = (w.map c).prod := by
  simpa only [act_expansion,one_mul] using follows_action K c o z f ok w ord

theorem power_rows (ok : MarkedLaws K c o z f) (i : Label p bad) (m : ℕ) :
    ∑ r, f.val z (path K (heckeElement ℚ p bad) i m r) = c i ^ m := by
  simpa only [hecke_unfold K (heckeElement ℚ p bad) i f z 1 m,one_mul] using ok.2.2.2.2.1 i m

theorem repeated_histories (ok : MarkedLaws K c o z f) (w : List (Label p bad))
    (h : OnePerPlace w) :
    ∑ i, f.val z (endAt K w i) = (w.map c).prod :=
  follows_histories K c o z f ok w (follows_repeated o w h)

/-- Full population at each substitution depth and the signed sum on
precisely the same slots. Neither rank statement asserts a global
eigenvector at unmarked inputs. -/
theorem population_and_reading (ok : MarkedLaws K c o z f) (i : Label p bad) (m : ℕ) :
    let t := heckeElement ℚ p bad
    ((PisotSpec.IntrinsicTiling.slotMatrix (fan (sheetCount K t i)) (row K t i m)).map
        (Int.castRingHom ℚ)).rank = sheetCount K t i ^ (m+1) ∧
      ∑ r, f.val z (path K t i m r) = c i ^ m :=
  ⟨indexed_rank K _ i m,power_rows K c o z f ok i m⟩

section Surface
open AlgebraicGeometry
open scoped CategoryTheory.MonObj
variable (A : Surface.Variety) [CategoryTheory.GrpObj A] [IsProper A.hom]
    [GeometricallyIntegral A.hom] [Fact p.Prime] (d : Surface.FirstLevel A p)
    (places : Finset (Surface.Place ℚ))

theorem surface_recovery (ord : Ordering p places)
    (h : MarkedLaws K (eigenvalues A d places) ord z f) (v : Good p places) :
    let M := Surface.localMatrix A d.basis (Surface.placesFrob ℚ p places) v
    let q : ℂ := Surface.placesNorm ℚ p places v
    let a := value K places f z 1
    let P := Surface.integralFactor A d.basis places v
    (∀ n, P.map (PadicInt.toZModPow n) = Surface.finiteFactor A d.basis places n v) ∧
    a (v,0) = (q^2)⁻¹ ∧
    a (v,1) = Surface.coefficientEmbedding p M.trace ∧
    q*a (v,2)+(q^3+q)*a (v,0) = Surface.coefficientEmbedding p (M.charpoly.coeff 2) ∧
    (Mᵀ * Matrix.J (Fin 2) ℚ_[p] * M =
      (Surface.placesNorm ℚ p places v : ℚ_[p]) • Matrix.J (Fin 2) ℚ_[p] →
      ∀ X, fullSpin q (a (v,0)) (a (v,1)) (a (v,2)) X =
        (Surface.spinFactor A d.basis places v).eval X) := by
  rw [laws_readings K _ ord z f h,eigenvalues,Surface.readings_recovered]
  intro M q a P
  refine ⟨fun n => Surface.factor_reduction A d.basis places n v,?_,?_,?_,?_⟩
  · simp [a,Surface.readings,Spin.tested,recoverSpin,q]
  · simp [a,Surface.readings,Spin.tested,recoverSpin,M]
  · have hq : q ≠ 0 := by
      unfold q
      exact_mod_cast (Surface.positive ℚ p places v).ne'
    simp [a,Surface.readings,Spin.tested,recoverSpin,M]
    unfold q at hq ⊢
    field_simp
    ring
  · intro law X
    exact Surface.spin_at A d.basis (Surface.placesFrob ℚ p places) (Surface.placesNorm ℚ p places)
      (Surface.coefficientEmbedding p) v (Surface.positive ℚ p places v) law X

variable (L : Subgroup FiniteG) (lc : IsCompact (L : Set FiniteG)) (lo : IsOpen (L : Set FiniteG))

/-- Fix the local order before constructing the section. At the integral
refinement, one marked section realizes every power and every interleaving
respecting that order. The place set is unchanged. -/
theorem surface_reflection (ord : Ordering p places) {x y : ℝ} (indep : IndependentPair x y) :
    let H := L ⊓ integralLevel
    let _ : ∀ g, Fintype (Sheets H g) :=
      localSheets H (integral_refinement L lc lo).1 (integral_refinement L lc lo).2
    let z₀ := point (origin x y)
    let a := eigenvalues A d places
    ∃ F : sections H, MarkedLaws H a ord z₀ F ∧ value H places F z₀ 1 = a ∧
      (∀ i m, ∑ r, F.val z₀ (path H (heckeElement ℚ p places) i m r) = a i ^ m) ∧
      (∀ w, Follows ord w → ∑ r, F.val z₀ (endAt H w r) = (w.map a).prod) ∧
      (∀ w, OnePerPlace w → ∑ r, F.val z₀ (endAt H w r) = (w.map a).prod) := by
  intro H inst z₀ a
  obtain ⟨F,h⟩ := marked_laws H (integral_refinement L lc lo).1 inf_le_right a
    (surface_central H A d places) ord indep
  exact ⟨F,h,laws_readings H a ord z₀ F h,power_rows H a ord z₀ F h,
    follows_histories H a ord z₀ F h,repeated_histories H a ord z₀ F h⟩
end Surface
end
end Foundations.NumberTheory.AbelianSurfaces.ATG

