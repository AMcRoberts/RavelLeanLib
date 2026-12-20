/- Ravel Project, various models
Detect a congruence jump inside the symplectic action itself. One
torsion difference works simultaneously for all classes at the old
level in every smooth positive degree, including the middle degree. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.SymplecticMarks
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Deck
open CategoryTheory AlgebraicGeometry Matrix Betti Surface NumberField
open scoped CategoryTheory.MonObj Classical
noncomputable section
variable (A : Variety) [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
    {p : ℕ} [Fact p.Prime] (b : Module.Basis Index ℤ_[p] (Integral A p))

def quiet (χ : FiniteGL →* ℂ) (n : ℕ) :=
  ∀ (g : Galois) (t : FinitePart ℚ), forgetFinite t = act A b g →
    stageAction A b n g = 1 → χ (forgetFinite t) = 1

theorem first_change (χ : FiniteGL →* ℂ) (L : Subgroup FiniteGL)
    (op : IsOpen (L : Set FiniteGL)) (tr : ∀ t ∈ L, χ t = 1)
    (N : ℕ) (live : ¬ quiet A b χ N) :
    ∃ n ≥ N, quiet A b χ (n+1) ∧
      ∃ g t, forgetFinite t = act A b g ∧ stageAction A b n g = 1 ∧ χ (forgetFinite t) ≠ 1 := by
  obtain ⟨k,hk⟩ := stage_in_open A b L op
  have ex : ∃ n, quiet A b χ n := ⟨k,fun g t e hg => e.symm ▸ tr _ (hk g hg)⟩
  have lt : N < Nat.find ex := by
    by_contra! le
    exact live fun g t e h => Nat.find_spec ex g t e (kernel_le A b le g h)
  obtain ⟨n,en⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) lt))
  have pass := Nat.find_spec ex
  rw [en] at pass
  have fail : ¬ quiet A b χ n := Nat.find_min ex (by omega)
  unfold quiet at fail; push Not at fail
  exact ⟨n,by omega,pass,fail⟩

variable {M : Type} [AddCommGroup M] [Module ℂ M]
    (π : FinitePart ℚ →* Module.End ℂ M) (χ : FiniteGL →* ℂ)

theorem sym_read_twist (T : Module.End ℂ M)
    (tw : ∀ u z, π u (T z) = χ (forgetFinite u) • T (π u z))
    (N n : ℕ) (le : N ≤ n) (fine : quiet A b χ (n+1))
    (g : Galois) (t : FinitePart ℚ) (ht : forgetFinite t = act A b g)
    (fix : stageAction A b n g = 1) (ne : χ (forgetFinite t) ≠ 1)
    (z : M) (hz : atSymLevel A b π N z) :
    atSymLevel A b π (n+1) (T z) ∧
    symSend A b π (n+1) (T z) (pairVector A b n g (χ (forgetFinite t))) = T z := by
  have h : atSymLevel A b π (n+1) (T z) := by
    intro a u e ha
    rw [tw,hz a u e (kernel_le A b (le.trans (Nat.le_succ _)) a ha),fine a u e ha,one_smul]
  exact ⟨h,read_pair A b π n _ h g t ht _ ne
    (by rw [tw,hz g t ht (kernel_le A b le g fix)])⟩

abbrev symTower {V : Type} [AddCommGroup V] [Module ℂ V]
    (τ : Rational ℚ →* Module.End ℂ V) (d : ℕ) :=
  towerAction (archMap ℚ) (finiteMap ℚ) τ (Domain ℚ) d

def recovery (N n : ℕ) (y : Stage A b (n+1) → ℂ) : Prop :=
  ∃ (T U : Module.End ℂ M),
    (∀ u z, π u (T z) = χ (forgetFinite u) • T (π u z)) ∧
    (∀ z, U (T z) = z) ∧
    ∀ z, atSymLevel A b π N z →
      atSymLevel A b π (n+1) (T z) ∧
      symSend A b π (n+1) (T z) y = T z ∧ U (symSend A b π (n+1) (T z) y) = z

set_option maxHeartbeats 1300000 in
theorem tower_recovery (L : Subgroup FiniteGL) (op : IsOpen (L : Set FiniteGL))
    (rat : ∀ r, χ (finiteGL r) = 1) (tr : ∀ u ∈ L, χ u = 1)
    (N n : ℕ) (le : N ≤ n) (fine : quiet A b χ (n+1))
    (g : Galois) (t : FinitePart ℚ) (ht : forgetFinite t = act A b g)
    (fix : stageAction A b n g = 1) (ne : χ (forgetFinite t) ≠ 1)
    {V : Type} [AddCommGroup V] [Module ℂ V] (τ : Rational ℚ →* Module.End ℂ V) (d : ℕ) :
    recovery A b (symTower τ d) χ N n (pairVector A b n g (χ (forgetFinite t))) := by
  let ξ := χ.comp forgetFinite
  have r : ∀ x, ξ (finiteMap ℚ x) = 1 := fun x => rat (forgetRat x)
  have l : ∀ t ∈ L.comap forgetFinite, ξ t = 1 := fun _ h => tr _ h
  let T := twist (archMap ℚ) (finiteMap ℚ) τ (Domain ℚ) ξ (L.comap forgetFinite)
    r (restrict_level_open L op) l d
  have left := twist_left (archMap ℚ) (finiteMap ℚ) τ (Domain ℚ) ξ
    r _ (restrict_level_open L op) l d
  have tw := twist_shift (archMap ℚ) (finiteMap ℚ) τ (Domain ℚ) ξ
    r _ (restrict_level_open L op) l d
  refine ⟨T,_,tw,left,?_⟩
  intro z hz
  obtain ⟨a,e⟩ := sym_read_twist A b (symTower τ d) χ T tw N n le fine g t ht fix ne z hz
  exact ⟨a,e,(congrArg _ e).trans (left z)⟩

variable {F : Type} [Field F] [NumberField F] (bad : Finset (Surface.Place F))
    (v : Away F p bad)
    (law : (localMatrix A b (placesFrob F p bad) v)ᵀ * Matrix.J (Fin 2) ℚ_[p] *
      localMatrix A b (placesFrob F p bad) v = (placesNorm F p bad v : ℚ_[p]) • Matrix.J (Fin 2) ℚ_[p])

include law in
theorem symplectic_return (N : ℕ) :
    ∃ (ξ : FiniteGL →* ℂ) (L : Subgroup FiniteGL), IsOpen (L : Set FiniteGL) ∧
      (∀ r, ξ (finiteGL r) = 1) ∧ (∀ t ∈ L, ξ t = 1) ∧ (∀ t, ‖ξ t‖ = 1) ∧
      ∃ n ≥ N, ∃ y : Stage A b (n+1) → ℂ, y ≠ 0 ∧
        projOp A b n ℂ *ᵥ y = 0 ∧ H A b n *ᵥ y = 0 ∧
        ∀ {V : Type} [AddCommGroup V] [Module ℂ V] (τ : Rational ℚ →* Module.End ℂ V) (d : ℕ),
          recovery A b (symTower τ d) ξ N n y := by
  obtain ⟨k,_,fixed,det⟩ := deep_motion A b (placesFrob F p bad v) (placesNorm F p bad v)
    (cardinal_gt_one F v.val) (Spin.multiplier_det _ _ (by exact_mod_cast (positive F p bad v).ne') law) N
  obtain ⟨eta,L,op,r,tr,ne,nm⟩ := detects A b _ det
  let ξ := eta.comp detGL
  have live : ¬ quiet A b ξ N := by
    intro he
    have e : forgetFinite (frobDeck A b bad v law ^ k) = act A b (placesFrob F p bad v ^ k) := by
      rw [map_pow,map_pow]; rfl
    have a := he _ _ e fixed
    rw [e] at a
    exact ne a
  obtain ⟨n,le,h,g,t,ht,fix,hit⟩ := first_change A b ξ L op tr N live
  let y := pairVector A b n g (ξ (forgetFinite t))
  have nz : y ≠ 0 := by
    intro zero
    have e : mark A b (n+1) g ≠ mark A b (n+1) 1 := by
      intro m
      apply hit
      exact h g t ht (((mark_faithful A b _ _ _).mp m).trans (map_one _))
    have he : stageAction A b (n+1) g (mark A b (n+1) 1) = mark A b (n+1) g :=
      (mark_mul A b _ g 1).symm.trans (by rw [mul_one])
    have val := congrFun zero (mark A b (n+1) g)
    simp [y,pairVector,he,e,sub_ne_zero.mpr hit] at val
  exact ⟨ξ,L,op,r,tr,fun x => nm _,n,le,y,nz,pair_closed A b n g _ fix,pair_new A b n g _ fix,
    fun τ d => tower_recovery A b ξ L op r tr N n le h g t ht fix hit τ d⟩
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Deck
