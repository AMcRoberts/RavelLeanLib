import Foundations.Substitutions.Evolution.TrackMass

/-! Backward reconstruction and the low-energy limit of a fully
propagating three-direction face. No harmonic drive or switching law. -/
namespace Foundations.Substitutions.Evolution.EmissionTrace
open CausalSectors BoundaryClock CarrierEntry CarrierTracks AncestryMemory
open PisotSpec PisotSpec.NonunitReturnSeparation RouteContinuity
noncomputable section
variable {n : ℕ} {S : Finset (Addr n)} {u : Fin n → ℝ}
  {x : Addr n} {σ : Subst n} {β : ℝ}

/-- The earliest receiving endpoint of an observed oriented jump is
the join of its actual sources. It need not be the observed endpoint. -/
theorem backtrace (det : σ.mat.det ≠ 0) (pol : IsPisotPoly σ.mat.charpoly β)
    (cost : σ.LengthVec β u) (cut : ConvexCut S)
    (hx : x ∈ S) (i : Fin n) (hy : x + Pi.single i 1 ∈ S)
    (diff : origin S u x ≠ origin S u (x + Pi.single i 1)) :
    let a := origin S u x
    let b := origin S u (x + Pi.single i 1)
    let r := a ⊔ b
    let p := r - Pi.single i (1:ℤ)
    p ∈ S ∧ r ∈ S ∧ p ≤ x ∧ origin S u p = a ∧ origin S u r = b ∧
      ∀ z ∈ S, origin S u z = a → z + Pi.single i 1 ∈ S →
        origin S u (z + Pi.single i 1) = b → r ≤ z + Pi.single i 1 := by
  intro a b r p
  obtain ⟨ma,ax,_⟩ := origin_spec u hx
  obtain ⟨mb,by',_⟩ := origin_spec u hy
  have xy := (edge_lt (show Edge x (x+Pi.single i 1) from ⟨i,rfl⟩)).le
  have ry : r ≤ x + Pi.single i 1 := sup_le (ax.trans xy) by'
  have px : p ≤ x := sub_le_iff_le_add.mpr ry
  have ap : a ≤ p := by
    intro j
    by_cases eq : j = i
    · subst j
      have high := TrackExtent.pinned det pol cost hx i hy diff
      have ai : a i ≤ x i := ax i
      have bi : b i = x i + 1 := high
      have bound : b i ≤ r i := (le_sup_right : b ≤ r) i
      simp only [p,Pi.sub_apply,Pi.single_eq_same]
      omega
    · have lo : a ≤ r := le_sup_left
      simpa [p,eq] using (show a j ≤ r j from lo j)
  have mr := cut _ mb _ hy r le_sup_right ry
  have mp := cut _ ma _ hx p ap px
  refine ⟨mp,mr,px,corridor det pol cost hx mp ap px,
    corridor det pol cost hy mr le_sup_right ry,?_⟩
  intro z hz hza hz' hzb
  rw [show r = a ⊔ b from rfl,← hza,← hzb]
  exact sup_le ((origin_spec u hz).2.1.trans
    (edge_lt (show Edge z (z+Pi.single i 1) from ⟨i,rfl⟩)).le) (origin_spec u hz').2.1

/-- All source removals preserving the two endpoint origins as
available sites preserve the observation, including both dates. -/
theorem unchanged {V : Finset (Addr n)} (sub : V ⊆ S)
    (hv : x ∈ V) (keep : origin S u x ∈ V) : date V u x = date S u x := by
  have hs := sub hv
  obtain ⟨_,le,eq⟩ := origin_spec u hs
  obtain ⟨r,m,l,e⟩ := first_attained V u hv
  have hi := first_le (u:=u) keep le
  have lo := first_le (u:=u) (sub m) l
  unfold date
  linarith

/-- A fully open track has three independent positive translations.
Use the same equal-weight boundary residual as on the narrow bundles. -/
def test (r : ℝ) (a b c : ℕ) := r^a * r^b * r^c

def residual (v : ℕ → ℕ → ℕ → ℝ) (a b c : ℕ) :=
  v a b c - (v (a+1) b c + v a (b+1) c + v a b (c+1))/3

theorem test_residual (r : ℝ) (a b c : ℕ) :
    residual (test r) a b c = (1-r)*test r a b c := by
  simp only [residual,test,pow_succ]
  ring

theorem finite_norm {r : ℝ} (hr : 0 < r) (lt : r < 1) :
    Summable (fun p : ℕ × ℕ × ℕ => (test r p.1 p.2.1 p.2.2)^2) := by
  have s := summable_geometric_of_lt_one (sq_nonneg r)
    (show r^2 < 1 by nlinarith)
  have t := s.mul_of_nonneg s (fun i => by positivity) (fun i => by positivity)
  have v := s.mul_of_nonneg t (fun i => by positivity) (fun i => by positivity)
  convert v using 1
  funext p
  simp only [test,mul_pow,← pow_mul]
  ring

/-- Arbitrarily small residual energy per squared norm, on a
nonzero square-summable profile. This uses no finite window. -/
theorem no_positive_floor (ε : ℝ) (pos : 0 < ε) :
    ∃ v : ℕ → ℕ → ℕ → ℝ, v 0 0 0 = 1 ∧
      Summable (fun p : ℕ × ℕ × ℕ => (v p.1 p.2.1 p.2.2)^2) ∧
      ∀ a b c, (residual v a b c)^2 < ε * (v a b c)^2 := by
  let h := min (ε/2) (1/2)
  have hp : 0 < h := by unfold h; positivity
  have small : h ≤ ε/2 := min_le_left _ _
  have bound : h ≤ 1/2 := min_le_right _ _
  have low : 0 < 1-h := by linarith
  refine ⟨test (1-h),by simp [test],finite_norm low (by linarith),?_⟩
  intro a b c
  rw [test_residual,mul_pow]
  apply mul_lt_mul_of_pos_right
  · nlinarith
  · unfold test; positivity
end
end Foundations.Substitutions.Evolution.EmissionTrace
