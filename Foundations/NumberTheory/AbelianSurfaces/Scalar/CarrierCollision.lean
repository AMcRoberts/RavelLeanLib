/- Ravel Project, various models
The carrier and the signed coefficient at the same placed child.
The letter projection and the prefix-corrected arithmetic reading
both lose the entire parent distinction at that child. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.PhaseTransport
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open PisotSpec PisotSpec.Subst PisotSpec.TileChains PisotSpec.SlowSpan
open PisotSpec.NoRealTrap PisotSpec.OrderedResidueSupport PisotSpec.NonunitReturnSeparation
open Betti CategoryTheory AlgebraicGeometry Matrix
open scoped CategoryTheory.MonObj
noncomputable section
variable {n p : ℕ} [Fact p.Prime] (sigma : Subst n) (a b : Fin n)
variable (A : Variety) [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
  (d : FirstLevel A p)
local notation "V" => Fin n → ℤ
local notation "H" => principalFrame A d.basis
local notation "Q" => projectOrbit A d.basis (H)
variable {beta : ℝ} {ell : Fin n → ℝ}

def historyCollision (ell : Fin n → ℝ) (beta : ℝ)
    (x : Index → Integral A p) (y : List (Fin n)) (t m k : ℕ) : Prop :=
  let X := returnPair a y
  ∃ (c : Fin n) (w : V) (i j : Fin n) (v u : V)
    (r : Fin (sigma.iter k i).length) (s : Fin (sigma.iter k j).length),
    let δ := v-u
    let ε := cut (sigma.iter k i) r - cut (sigma.iter k j) s
    0 < contribution sigma X k i v c w ∧ contribution sigma X k j u c w < 0 ∧
    co (c,w) (infl sigma k X) = 0 ∧
    (sigma.iter k i)[r] = c ∧ (sigma.iter k j)[s] = c ∧
    sigma.mat^k *ᵥ v + cut (sigma.iter k i) r = w ∧
    sigma.mat^k *ᵥ u + cut (sigma.iter k j) s = w ∧
    δ ≠ 0 ∧ combineHistory sigma k δ ε = 0 ∧
    observedLength (historyLength ell beta k) (Fin.append δ ε) = 0 ∧
    HasCarrier (historyLength ell beta k) ∧ ¬ HasCarrier ell ∧
    (∀ z : V, observedLength ell z =
      observedLength (historyLength ell beta k) (Fin.append δ ε) → z = 0) ∧
    (∀ q : ℕ, backRead A d m q (δ b • (Q) (m+q) (strand A x (t+q))) ≠ 0) ∧
    (∀ f : (V) →+ orbitQuotient A d.basis (H) m,
      (∀ l : V, f (sigma.mat^k *ᵥ l) = l b • (Q) m (strand A x t)) →
        f ε = -(δ b • (Q) m (strand A x t)) ∧ f ε ≠ 0) ∧
    (∃ f : (V) →+ orbitQuotient A d.basis (H) m,
      ∀ l : V, f (sigma.mat^k *ᵥ l) = l b • (Q) m (strand A x t))

theorem history_of_split (pisot : IsPisotPoly sigma.mat.charpoly beta)
    (det : sigma.mat.det ≠ 0) (len : sigma.LengthVec beta ell)
    (x : Index → Integral A p) (y : List (Fin n)) (t m k : ℕ)
    (hit : oppositeTags sigma (returnPair a y) k
      (returnPhase b y ((Q) m (strand A x t)))) :
    historyCollision sigma a b A d ell beta x y t m k := by
  obtain ⟨c,w,i,v,j,u,r,s,hi,hj,hr,hs,er,es,_,live⟩ :=
    signed_prefix_collision sigma A d det b y (returnPair a y) x t m k hit
  let δ := v-u
  let ε := cut (sigma.iter k i) r - cut (sigma.iter k j) s
  have z : combineHistory sigma k δ ε = 0 := by
    unfold combineHistory δ ε
    rw [mulVec_sub,sub_add_sub_comm,er,es,sub_self]
  have charge : δ b • (Q) m (strand A x t) ≠ 0 := by
    intro zero
    apply live 0
    rw [map_zsmul,back_read,strand_drop]
    exact zero
  have nz : δ ≠ 0 := by
    rintro e
    apply charge
    rw [e,Pi.zero_apply]; exact zero_smul ℤ ((Q) m (strand A x t))
  have coeff := collision_coefficient len k ((y++[a])++y) (y++(y++[a])) 0 i j c v u w hi hj
  refine ⟨c,w,i,j,v,u,r,s,hi,hj,coeff,hr,hs,er,es,nz,z,?_,
    witnessed_history_carrier len k δ ε nz z,original_exclusion pisot det len,
    fun l e => (unique_projection pisot det len k δ ε l e).trans z,live,?_,?_⟩
  · rw [history_projection len]
    change observedLength ell (combineHistory sigma k δ ε) = 0
    rw [z]; simp [observedLength]
  · intro f hf
    have e := congrArg f z
    rw [combineHistory,map_add,hf,map_zero] at e
    have h : f ε = -(δ b • (Q) m (strand A x t)) := eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact e)
    exact ⟨h,by rw [h]; exact neg_ne_zero.mpr charge⟩
  · obtain ⟨j,g,h⟩ := clear_multiplier (p := p) sigma.mat.det det
    exact ⟨positionPhase A d x sigma b j g m t k,phase_iter A d x sigma b j g h m t k⟩

theorem carrier_collision_law (hn : 2 ≤ n) (ne : a ≠ b)
    (pisot : IsPisotPoly sigma.mat.charpoly beta) (det : sigma.mat.det ≠ 0)
    (len : sigma.LengthVec beta ell) (root : Fin n) :
    ∃ (s : ℕ) (l u r : List (Fin n)), b ∈ u ∧
      sigma.iter s root = l ++ ((a :: u) ++ [a]) ++ r ∧
      let y := a :: u
      ∃ K t : ℕ, (∀ m k : ℕ, K ≤ k →
        historyCollision sigma a b A d ell beta d.basis y (m+t) m k) ∧
      (∀ j m, j ≤ m → (Q) m (strand A d.basis j) = 0) ∧
      (¬ uniformFrames A d.basis → ∃ x : Index → Integral A p,
        ∀ m k : ℕ, K ≤ k → historyCollision sigma a b A d ell beta x y t m k) := by
  obtain ⟨s,l,u,r,hu,e⟩ := return_segment sigma a b ne ⟨det,beta,pisot⟩ root
  refine ⟨s,l,u,r,hu,e,?_⟩
  intro y
  let h := y.count b
  have hp : 0 < h := List.count_pos_iff.mpr (List.mem_cons_of_mem _ hu)
  have lt : h < p^(h+1) := h.lt_two_pow_self.trans_le
    ((Nat.pow_le_pow_left (Fact.out : p.Prime).two_le h).trans
      (Nat.pow_le_pow_right (Fact.out : p.Prime).pos (Nat.le_succ _)))
  obtain ⟨K,hK⟩ := phase_gap sigma len hn pisot det a b ne y
  have split (z : Index → Integral A p) (m k t : ℕ) (hk : K ≤ k)
      (o : addOrderOf ((Q) m (strand A z t)) = p^(h+1)) :
      historyCollision sigma a b A d ell beta z y t m k := by
    apply history_of_split sigma a b A d pisot det len
    apply (hK k hk _ _ ?_).2.2
    intro ze
    have dvd := addOrderOf_dvd_of_nsmul_eq_zero ze
    rw [o] at dvd
    exact lt.not_ge (Nat.le_of_dvd hp dvd)
  refine ⟨K,h+1,fun m k hk => split d.basis m k _ hk (frame_diagonal_order A d m h),
    frame_absorbed A d,?_⟩
  intro bad
  obtain ⟨x,hx⟩ := strand_order A d bad
  exact ⟨x,fun m k hk => split x m k _ hk (hx m h)⟩
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
