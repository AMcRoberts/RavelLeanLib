import Foundations.Substitutions.WilsonTick.RavelCloverNativeWaitingStrips
import Foundations.Substitutions.Dynamics.LatticeNoTrap

/-! # Family exclusion at an actual Wilson tick

Keep the index set of owners separate from its image under recentering.
The Pisot family bound counts the latter. The passage to strip area
needs the former. -/
namespace Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.WilsonTicks
open MeasureTheory Filter Topology YangMills Set
open CloverSplit (nested)
open Bands.Wordwise
open UV.Recut UV.Recut.SpectralBalance
open PisotSpec PisotSpec.Subst PisotSpec.ResetBranching
open PisotSpec.NonunitReturnSeparation PisotSpec.OrderedSourceRefinement
noncomputable section
variable {g : GaugeGroup} {slope : ℝ} {m o : ℕ → ℕ} {hm : StrictMono m}
  {F : ℕ → ℝ → ℝ} {S : Row g slope m o hm F} {A : History.Family g slope}
  {W : Recut.Tables} {row base : ℕ → History.Law} {rows : Bands.Rows} {i K : ℕ}
  {n : ℕ} {σ : PisotSpec.Subst n} {β : ℝ} {ℓ : Fin n → ℝ}

def owners (w : ℕ × ℕ) := Finset.Icc (w.1+1) (w.1+w.2/2)

theorem owners_card (w : ℕ × ℕ) : (owners w).card = w.2/2 := by
  rw [owners,Nat.card_Icc]
  omega

/-- This is the injective-image step of cfg_card with the full list
of marks over a strip in place of a set of initial tiles. -/
def PlacedFree (σ : PisotSpec.Subst n) (β : ℝ) (ℓ : Fin n → ℝ) (w : ℕ × ℕ) :=
  ∃ (φ : ℕ → Tile n) (lo hi : ℝ),
    Set.InjOn φ ↑(owners w) ∧
      Family σ β ℓ (fun a b => a = b) lo hi ((owners w).image φ)

/-- The localization of free families over every multiply owned tick.
No area bound, numerical rate or summability is a field of this predicate. -/
def localPlacement (σ : PisotSpec.Subst n) (β : ℝ) (ℓ : Fin n → ℝ)
    (g : GaugeGroup) (slope : ℝ) (m o : ℕ → ℕ) (i : ℕ) :=
  ∀ K : ℕ, ∀ᶠ a in nested, ∀ w : ℕ × ℕ, w.1+w.2 ≤ K →
    ∀ t ∈ strip (m a.2) i w.1 w.2,
    (∀ j ∈ owners w, t ∈ occupied g slope m o i K a j) → PlacedFree σ β ℓ w

theorem singleton_placement (x : Fin n) (lengths : σ.LengthVec β ℓ)
    {w : ℕ × ℕ} (small : w.2/2 ≤ 1) : PlacedFree σ β ℓ w := by
  let T : Tile n := (x,0)
  let φ := fun _ : ℕ => T
  have c : (owners w).card ≤ 1 := by rwa [owners_card]
  have only (P : Tile n) (h : P ∈ (owners w).image φ) : P = T := by
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp h
    rfl
  refine ⟨φ,lft ℓ T,rgt ℓ T,?_,PisotSpec.TileChains.lft_lt_rgt lengths T,?_,?_⟩
  · exact fun j h l k _ => Finset.card_le_one.mp c j h l k
  · intro P h
    rw [only P h]
    exact ⟨le_rfl,le_rfl⟩
  · intro P hp Q hq ne
    exact (ne ((only P hp).trans (only Q hq).symm)).elim

theorem birth_placement (x : Fin n) (lengths : σ.LengthVec β ℓ)
    (birth : ∀ b : ℕ, ∀ᶠ a in nested, Passage.Hit g slope m o i a (b+1) (b+2)) :
    localPlacement σ β ℓ g slope m o i := by
  intro K
  filter_upwards [(eventually_all_finset (Finset.range K)).mpr
    (fun b _ => birth b)] with a all w inside t ht covered
  apply singleton_placement x lengths
  by_contra! wide
  have hit := all w.1 (Finset.mem_range.mpr (by omega))
  have before : stop g slope m o i K a (w.1+1) ≤ w.1+2 := by
    by_contra! lt
    exact (active_iff (by omega : w.1+2 < K)).mpr lt hit
  have owner : w.1+1 ∈ owners w := Finset.mem_Icc.mpr ⟨le_rfl,by omega⟩
  have lower := (Finset.mem_Ico.mp (covered (w.1+1) owner)).1
  have upper := (Finset.mem_Ico.mp ht).2
  have cmp := addr_anti (m a.2) i
    (show stop g slope m o i K a (w.1+1) ≤ w.1+w.2/2 by omega)
  exact upper.not_ge (cmp.trans lower)

end
end Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.WilsonTicks
