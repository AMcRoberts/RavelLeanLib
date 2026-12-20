/- Ravel Project, various models
The exact backward loss count on common-matrix prefix readings.
The threshold is independent of the isogeny stage and lifts. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.ResiduePlacement
import Foundations.NumberTheory.AbelianSurfaces.Scalar.ReturnCost
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open PisotSpec PisotSpec.AdelicSadic PisotSpec.OrderedResidueSupport
open Matrix Betti CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
noncomputable section
variable {n p : ℕ} [Fact p.Prime]
variable (F : AdelicSadic.Family n) (a : F.ι) (i : Fin n)
variable (A : Variety) [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
  (d : FirstLevel A p)
local notation "Q" => projectOrbit A d.basis (principalFrame A d.basis)
local notation "U" => Index → Integral A p
local notation "O" => ℤ_[p]

def matchingIndices (W : List (Fin n)) :=
  {jk : Fin W.length × Fin W.length // W[jk.1] = W[jk.2]}

def prefixTable (s : ℕ) (c : O) (m k : ℕ) (w : List F.ι)
    (x : U) (b : Fin n) (jk : matchingIndices ((F.block w).img i)) :=
  let W := (F.block w).img i
  positionPhase A d x (F.subst a) b s c m 0 (n*k+w.length)
    (cut W jk.val.1.val - cut W jk.val.2.val)

theorem loss_lifts (m k : ℕ) :
    ∃ T : lost A d m k → (U), ∀ x, (Q) (m+k) (strand A (T x) k) = x.val := by
  have rep (x : lost A d m k) : ∃ y : U, (Q) (m+k) (strand A y k) = x.val := by
    obtain ⟨v,hv,e⟩ := x.property
    obtain ⟨y,hy⟩ := lift_quad A d k v hv
    exact ⟨y,(congrArg ((Q) (m+k)) hy).trans e⟩
  choose T h using rep
  exact ⟨T,h⟩

theorem phase_difference (σ : Subst n) (u v : U) (b : Fin n) (s : ℕ) (c : O)
    (m l : ℕ) (z : Fin n → ℤ) :
    positionPhase A d (u-v) σ b s c m 0 l z =
      positionPhase A d u σ b s c m 0 l z - positionPhase A d v σ b s c m 0 l z := by
  have eq : strand A (fun i => c^l • (u-v) i) (0+s*l) =
      strand A (fun i => c^l • u i) (0+s*l) - strand A (fun i => c^l • v i) (0+s*l) := by
    funext i
    simp only [strand,Pi.sub_apply,smul_sub]
    rfl
  simp only [positionPhase,AddMonoidHom.coe_mk,ZeroHom.coe_mk,liftedDigit,eq,map_sub]
  exact smul_sub ((σ.mat.adjugate^l *ᵥ z) b : ℤ) (liftedDigit A d u s c m 0 l) (liftedDigit A d v s c m 0 l)

theorem prefix_separation (hn : 2 ≤ n) (bad : (p : ℤ) ∣ F.mat.det) :
    ∃ (s : ℕ) (c : O), ∀ k : ℕ, ∃ N : ℕ, ∀ m (w : List F.ι), N ≤ w.length →
    ∀ u v : U, prefixTable F a i A d s c m k w u = prefixTable F a i A d s c m k w v →
      (Q) m (strand A u k) = (Q) m (strand A v k) := by
  obtain ⟨s,c,h,detect⟩ := adelic_tate_detection A d (F.subst a) (by omega)
    (by rw [F.same_mat]; exact F.nonsingular) (by rw [F.same_mat]; exact bad)
  refine ⟨s,c,fun k => ?_⟩
  obtain ⟨N,place⟩ := cylinder_matches F a hn (n*k) i
  refine ⟨N,fun m w hw u v tables => ?_⟩
  by_contra ne
  have live : (Q) m (strand A (u-v) k) ≠ 0 := by
    change (Q) m (strand A u k - strand A v k) ≠ 0
    rwa [map_sub,sub_ne_zero]
  obtain ⟨b,z,hit⟩ := detect (u-v) m k live
  have usePlace : ∀ y : Residue (F.subst a).mat (n*k), ∃ t : Fin n → ℤ,
      residue (F.subst a).mat (n*k) t = y ∧
      let W := (F.block w).img i
      ∃ j l : ℕ, ∃ hj : j < W.length, ∃ hl : l < W.length,
        W[j] = W[l] ∧ cut W j - cut W l = F.mat^w.length *ᵥ t := by
    rw [F.same_mat]
    intro y
    obtain ⟨t,e,_,_,g⟩ := place y
    exact ⟨t,e,g w hw⟩
  obtain ⟨t,e,j,l,hj,hl,matchEq,pos⟩ := usePlace (read (F.subst a).mat (n*k) z)
  let W := (F.block w).img i
  let pair : matchingIndices W := ⟨(⟨j,hj⟩,⟨l,hl⟩),matchEq⟩
  have zero := sub_eq_zero.mpr (congrFun (congrFun tables b) pair)
  change positionPhase A d u (F.subst a) b s c m 0 (n*k+w.length) (cut W j - cut W l) -
    positionPhase A d v (F.subst a) b s c m 0 (n*k+w.length) (cut W j - cut W l) = 0 at zero
  rw [← phase_difference,show cut W j - cut W l = _ from pos,← F.same_mat a] at zero
  rw [← e,← read_diag,← residue_transport A d (u-v) (F.subst a) b s c h m (n*k) w.length,
    act_diag,read_diag] at hit
  exact hit zero

theorem prefix_growth (hn : 2 ≤ n) (bad : (p : ℤ) ∣ F.mat.det) :
    ∃ (M r s : ℕ) (c : O), (r = 0 ↔ uniformFrames A d.basis) ∧
    ∀ k : ℕ, ∃ N : ℕ, ∀ m ≥ M, ∀ w : List F.ι, N ≤ w.length →
    ∀ T : lost A d m k → (U), (∀ x, (Q) (m+k) (strand A (T x) k) = x.val) →
    Nat.card (Set.range (prefixTable F a i A d s c (m+k) k w ∘ T)) = p^(r*k) := by
  obtain ⟨M,r,hr,count⟩ := exact_growth A d
  obtain ⟨s,c,sep⟩ := prefix_separation F a i A d hn bad
  refine ⟨M,r,s,c,hr,fun k => ?_⟩
  obtain ⟨N,hN⟩ := sep k
  refine ⟨N,fun m hm w hw T rep => ?_⟩
  have inj : Function.Injective (prefixTable F a i A d s c (m+k) k w ∘ T) := by
    intro x y e
    exact Subtype.ext ((rep x).symm.trans ((hN (m+k) w hw _ _ e).trans (rep y)))
  exact (Nat.card_congr (Equiv.ofInjective _ inj).symm).trans (count m hm k)
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
