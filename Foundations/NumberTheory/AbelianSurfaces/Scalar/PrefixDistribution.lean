/- Ravel Project, various models
Factor the lifted readings on the entire packet through a single
arithmetic class. Coefficients are chosen before any surface. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.PrefixMass
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open PisotSpec PisotSpec.AdelicSadic Matrix Betti CategoryTheory AlgebraicGeometry
open Foundations.Substitutions.Model
open scoped CategoryTheory.MonObj
noncomputable section
variable {n p : ℕ} [Fact p.Prime] (F : AdelicSadic.Family n) (a : F.ι) (i : Fin n)
local notation "V" => Fin n → ℤ

theorem complete_decoder (hn : 2 ≤ n) :
    ∃ N : ℕ, ∀ (p : ℕ) [Fact p.Prime], (p : ℤ) ∣ F.mat.det →
    ∃ (s : ℕ) (c : ℤ_[p]), (F.mat.det : ℤ_[p])*c = (p:ℤ_[p])^s ∧
    ∀ k : ℕ, ∃ (b : Fin n) (D : ℤ) (h : (V) → ℤ), ∀ w : List F.ι, N ≤ w.length →
    ∃ pair : matchingIndices ((F.block w).img i), placedPair F i w pair ∧
    ∀ (A : Variety) [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
      (d : FirstLevel A p) (m : ℕ) (u : Index → Integral A p),
      let y := projectOrbit A d.basis (principalFrame A d.basis) m (strand A u k)
      D • prefixTable F a i A d s c m k w u b pair = y ∧
      ∀ z, prefixRow F a A d s c m k w b D u z = h z • y := by
  obtain ⟨S,N,ne,gen,matches'⟩ := fixed_matches F a i hn
  refine ⟨N,?_⟩
  intro p hp bad
  obtain ⟨r,hr⟩ := bad
  have nz : r ≠ 0 := fun e => F.nonsingular (by rw [hr,e,mul_zero])
  obtain ⟨s,c,hc⟩ := clear_multiplier (p:=p) r nz
  let σ := F.subst a
  have hr' : σ.mat.det = (p:ℤ)*r := by rw [F.same_mat,hr]
  have scale : (F.mat.det : ℤ_[p])*c = (p:ℤ_[p])^(s+1) := by
    rw [hr,Int.cast_mul,Int.cast_natCast,mul_assoc,hc,pow_succ']
  refine ⟨s+1,c,scale,fun k => ?_⟩
  obtain ⟨b,v,hv,B,C,bez,span⟩ := one_entry_complete (p:=p) σ.mat (by omega)
    S ne gen k ((s+1)*(n*k))
  choose h t e using span
  refine ⟨b,r^k*B,h,fun w hw => ?_⟩
  obtain ⟨pair,cut⟩ := matches' w hw v hv
  refine ⟨pair,⟨v,cut⟩,?_⟩
  intro A _ _ _ d m u y
  let R := prefixRow F a A d (s+1) c m k w b (r^k*B) u
  have dec : R v = y := by
    unfold R
    rw [prefixRow_transport F a A d _ _ scale]
    exact decode_scalar A d σ r s c hr' hc (by omega) k b v B C bez m u
  constructor
  · unfold prefixTable
    dsimp only
    rw [cut]
    exact dec
  intro z
  rw [← dec]
  unfold R
  rw [prefixRow_transport F a A d _ _ scale]
  let Y := liftedDigit A d u (s+1) c m 0 (n*k)
  have kill : (↑(p^((s+1)*(n*k)) : ℕ) : ℤ) • Y = 0 := by
    unfold Y
    rw [natCast_zsmul,liftedDigit,zero_add,← map_nsmul,strand_kill,map_zero]
  change (r^k*B) • (((σ.mat.adjugate^(n*k) *ᵥ z) b) • Y) =
    h z • ((r^k*B) • (((σ.mat.adjugate^(n*k) *ᵥ v) b) • Y))
  rw [e z,add_smul (_ : ℤ) (_ : ℤ) Y,mul_smul (t z),kill,smul_zero,add_zero,mul_smul (h z)]
  exact smul_comm _ _ _

theorem stationary_factorization (hn : 2 ≤ n) :
    ∃ N : ℕ, ∀ (p : ℕ) [Fact p.Prime], (p : ℤ) ∣ F.mat.det →
    ∃ (s : ℕ) (c : ℤ_[p]), (F.mat.det : ℤ_[p])*c = (p:ℤ_[p])^s ∧
    ∀ w : List F.ι, N ≤ w.length →
    ∃ (b : Fin n) (pair : matchingIndices ((F.block w).img i))
      (l : ℕ → ℕ) (B : ℕ → ℤ) (h : ℕ → (V) → ℤ),
      placedPair F i w pair ∧ ∀ k, k ≤ l k ∧
      ∀ (A : Variety) [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
        (d : FirstLevel A p) (m : ℕ) (u : Index → Integral A p),
        let y := projectOrbit A d.basis (principalFrame A d.basis) m (strand A u k)
        B k • prefixTable F a i A d s c m (l k) w u b pair = y ∧
        ∀ z, prefixRow F a A d s c m (l k) w b (B k) u z = h k z • y := by
  classical
  obtain ⟨N,dec⟩ := complete_decoder F a i hn
  refine ⟨N,?_⟩
  intro p hp bad
  obtain ⟨s,c,scale,get⟩ := dec p bad
  refine ⟨s,c,scale,fun w hw => ?_⟩
  choose b D h hit using get
  choose pair placed eq using fun k => hit k w hw
  have : Finite (matchingIndices ((F.block w).img i)) := by unfold matchingIndices; infer_instance
  obtain ⟨⟨r,t⟩,ht⟩ := cofinal_color (fun k => (b k,pair k))
  choose l hl color using ht
  have loc := placed (l 0)
  rw [show pair (l 0) = t from congrArg Prod.snd (color 0)] at loc
  refine ⟨r,t,l,fun k => (p:ℤ)^(l k-k)*D (l k),fun k => h (l k),loc,fun k => ⟨hl k,?_⟩⟩
  intro A _ _ _ d m u y
  have e := eq (l k) A d m u
  rw [show b (l k) = r from congrArg Prod.fst (color k),
      show pair (l k) = t from congrArg Prod.snd (color k)] at e
  have drop : (p:ℤ)^(l k-k) • projectOrbit A d.basis (principalFrame A d.basis) m
      (strand A u (l k)) = y := by
    rw [← map_zsmul,← Int.natCast_pow,natCast_zsmul]
    exact congrArg _ (by simpa only [Nat.add_sub_of_le (hl k)] using strand_drop A u (l k-k) k)
  constructor
  · rw [mul_smul,e.1,drop]
  intro z
  change ((p:ℤ)^(l k-k)*D (l k)) • positionPhase A d u (F.subst a) r s c m 0 (n*l k+w.length) (F.mat^w.length *ᵥ z) = _
  rw [mul_smul]
  change (p:ℤ)^(l k-k) • prefixRow F a A d s c m (l k) w r (D (l k)) u z = _
  rw [e.2 z,smul_comm ((p:ℤ)^(l k-k)) (h (l k) z),drop]
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
