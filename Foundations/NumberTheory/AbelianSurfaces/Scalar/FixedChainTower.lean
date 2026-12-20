/- Ravel Project, various models
One fixed balanced pair, one compatible thread, and all sufficiently
deep refinements. The two readings use the same expansionRead. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.ReturnCollision
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open PisotSpec PisotSpec.Subst PisotSpec.TileChains PisotSpec.SlowSpan
open Betti CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
noncomputable section
variable {n : ℕ} (sigma : Subst n) (a b : Fin n) {ell : Fin n → ℝ} {beta : ℝ}
variable {p : ℕ} [Fact p.Prime] (A : Variety) [GrpObj A] [IsProper A.hom]
  [GeometricallyIntegral A.hom] (d : FirstLevel A p)
local notation "H" => principalFrame A d.basis
local notation "Q" => projectOrbit A d.basis (H)
local notation "Pos" => Fin n → ℤ

theorem tag_split {G : Type} [AddCommGroup G] (y : List (Fin n))
    (z : G) (v u : Pos) (hv : returnPhase b y z v = 1) (hu : returnPhase b y z u = 0) :
    v b • z ≠ u b • z := by
  intro e
  unfold returnPhase at hv hu
  rw [e] at hv
  exact zero_ne_one (hu.symm.trans hv)

theorem arithmetic_collision (y : List (Fin n)) (X : Fin n → Lau n)
    (x : Index → Integral A p) (t m k : ℕ)
    (h : oppositeTags sigma X k (returnPhase b y ((Q) m (strand A x t)))) :
    ∃ (c : Fin n) (w : Pos) (i : Fin n) (v : Pos) (j : Fin n) (u : Pos),
      0 < contribution sigma X k i v c w ∧ contribution sigma X k j u c w < 0 ∧
      ∀ l : ℕ, backRead A d m l
        ((v b - u b) • (Q) (m+l) (strand A x (t+l))) ≠ 0 := by
  obtain ⟨c,w,i,v,j,u,pos,one,neg,zero⟩ := h
  refine ⟨c,w,i,v,j,u,pos,neg,fun l => ?_⟩
  rw [map_zsmul,back_read,strand_drop,sub_smul,sub_ne_zero]
  exact tag_split b y _ v u one zero

theorem fixed_chain_tower (ne : a ≠ b) (hn : 2 ≤ n) (root : Fin n)
    (pisot : IsPisotPoly sigma.mat.charpoly beta) (det : sigma.mat.det ≠ 0)
    (len : sigma.LengthVec beta ell) (sc : scalarEndomorphisms A) :
    ∃ (s : ℕ) (l u tail : List (Fin n)), b ∈ u ∧
      sigma.iter s root = l ++ ((a :: u) ++ [a]) ++ tail ∧
      let y := a :: u
      let X := returnPair a y
      bd X = 0 ∧ Slow sigma beta X ∧
      ∃ M r : ℕ, (∀ m ≥ M, ∀ k, lossCount A d m k = p^(r*k)) ∧
      ((r = 0 ∧ allComparisons A d.basis ∧
         ∃ n' m, m < n' ∧ geometricReturn A d.basis (H) n' m) ∨
       (3 ≤ r ∧ ∃ (x : Index → Integral A p) (t K : ℕ), ∀ m : ℕ, ∀ k ≥ K,
          let tag := returnPhase b y ((Q) m (strand A x t))
          expansionRead sigma ell X k (fun _ v _ _ => tag v) = beta^k * ell a ∧
          (∀ h : Fin n → (Pos) → ℝ, (∀ c w, |h c w| ≤ 1) →
            |expansionRead sigma ell X k (fun _ _ => h)| ≤ beta^k * ell a / 2) ∧
          ∃ (c : Fin n) (w : Pos) (i : Fin n) (v : Pos) (j : Fin n) (z : Pos),
            0 < contribution sigma X k i v c w ∧ contribution sigma X k j z c w < 0 ∧
            ∀ q : ℕ, backRead A d m q
              ((v b - z b) • (Q) (m+q) (strand A x (t+q))) ≠ 0)) := by
  obtain ⟨s,l,u,tail,hu,e⟩ := return_segment sigma a b ne ⟨det,beta,pisot⟩ root
  refine ⟨s,l,u,tail,hu,e,?_⟩
  intro y X
  obtain ⟨M,r,hr,g⟩ := exact_growth A d
  refine ⟨pair_closed a y,pair_slow sigma a hn pisot det len y,M,r,g,?_⟩
  by_cases fr : uniformFrames A d.basis
  · obtain ⟨m,h⟩ := ((eventual_return_iff A d sc).mp fr).exists
    exact Or.inl ⟨hr.mpr fr,compare_frames A d.basis fr,m+1,m,Nat.lt_succ_self _,h⟩
  obtain ⟨x,t,live,_⟩ := phase_lift b A d fr y (List.mem_cons_of_mem _ hu)
  obtain ⟨K,hK⟩ := phase_gap sigma len hn pisot det a b ne y
  refine Or.inr ⟨(three_or_zero A d M r g).resolve_left (fun e => fr (hr.mp e)),
    x,t,K,fun m k hk => ?_⟩
  obtain ⟨fast,slow,hit⟩ := hK k hk _ _ (live m)
  exact ⟨fast,fun h cap => (child_cap sigma len X k h cap).trans slow,
    arithmetic_collision sigma b A d y X x t m k hit⟩
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
