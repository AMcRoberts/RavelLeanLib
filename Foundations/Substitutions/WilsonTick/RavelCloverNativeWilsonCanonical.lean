import Foundations.Substitutions.WilsonTick.RavelCloverNativeWilsonNative

/-! # One finite set of Pisot roots for all native grids

The canonical forest lists the full set of realized overlaps. Equal
root copies combine by addition of their masses, with each child
position preserved. Only the root weights can depend on the grid.
-/
namespace Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.WilsonConditioner
open MeasureTheory Filter Topology YangMills
open CloverSplit (nested)
open UV.Recut UV.Recut.SpectralBalance
open PisotSpec.Subst PisotSpec.StaggeredReturnFamily PisotSpec.OverlapCoincidence
noncomputable section
open scoped Classical

variable {P : Target} {F H : Forest P} {clock : Clock} {G : Grid}

namespace Target
variable (P : Target)

abbrev Roots := {o : Overlap P.n // P.sigma.RealOverlap P.beta P.ell o}

end Target

namespace Forest

variable {b : Fin F.roots} {c : Fin H.roots}

theorem row_eq (eq : F.seed b = H.seed c) (d : ℕ) :
    F.row d b = H.row d c := by rw [row,row,eq]

def indices (eq : F.seed b = H.seed c) (d : ℕ) : F.Index d b ≃ H.Index d c :=
  finCongr (congrArg List.length (row_eq eq d))

theorem same_node (eq : F.seed b = H.seed c) (d : ℕ)
    {j : F.Index d b} {k : H.Index d c} (e : j.val = k.val) :
    F.node d b j = H.node d c k := by
  have read := congrArg (fun u => u[j.val]?) (row_eq eq d)
  rw [List.getElem?_eq_getElem j.isLt] at read
  conv_rhs at read => rw [e,List.getElem?_eq_getElem k.isLt]
  exact Option.some.inj read

theorem same_parent (eq : F.seed b = H.seed c) (d : ℕ)
    {j : F.Index (d+1) b} {k : H.Index (d+1) c} (e : j.val = k.val) :
    (F.parent d b j).val = (H.parent d c k).val := by
  let l := F.parent d b j
  let r := indices eq d l
  have same : l.val = r.val := rfl
  obtain ⟨u,atIndex,childRead⟩ := (F.parent_iff d b l j).mpr rfl
  have adj : H.child d c r k := by
    unfold child
    dsimp only
    have pref : (H.row d c).take r.val = (F.row d b).take l.val :=
      congrArg₂ List.take same.symm (row_eq eq d).symm
    rw [← same_node eq d same,pref]
    exact ⟨u,e.symm.trans atIndex,(same_node eq (d+1) e).symm.trans childRead⟩
  rw [(H.parent_iff _ _ _ _).mp adj]
  exact same

theorem same_mark (eq : F.seed b = H.seed c) (d : ℕ)
    {j : F.Index d b} {k : H.Index d c} (e : j.val = k.val) (r : ℕ) :
    F.marked d b j r ↔ H.marked d c k r := by
  induction d with
  | zero => simp only [marked,same_node eq 0 e]
  | succ d ih =>
    rw [marked,marked,same_node eq (d+1) e]
    split
    · exact Iff.rfl
    · exact ih (same_parent eq d e)

theorem same_rank (eq : F.seed b = H.seed c) (clock : Clock) (G : Grid)
    {j : F.Index (lastDepth clock G) b} {k : H.Index (lastDepth clock G) c}
    (e : j.val = k.val) :
    F.firstRank clock G ⟨b,j⟩ = H.firstRank clock G ⟨c,k⟩ := by
  apply Fin.ext
  unfold firstRank
  dsimp only
  apply le_antisymm
  · apply Nat.find_min'
    exact (Nat.find_spec (show ∃ r, G.horizon ≤ r ∨ H.marked _ c k (clock.depth r) from
      ⟨G.horizon,Or.inl le_rfl⟩)).imp_right (same_mark eq _ e _).mpr
  · apply Nat.find_min'
    exact (Nat.find_spec (show ∃ r, G.horizon ≤ r ∨ F.marked _ b j (clock.depth r) from
      ⟨G.horizon,Or.inl le_rfl⟩)).imp_right (same_mark eq _ e _).mp

def unitBin (F : Forest P) (clock : Clock) (G : Grid) (b : Fin F.roots)
    (r : Fin (G.horizon+1)) :=
  ∑ j : F.Index (lastDepth clock G) b,
    if F.firstRank clock G ⟨b,j⟩ = r then
      F.length (lastDepth clock G) b j / P.beta^(lastDepth clock G) else 0

theorem unitBin_eq (eq : F.seed b = H.seed c) (clock : Clock) (G : Grid)
    (r : Fin (G.horizon+1)) :
    F.unitBin clock G b r = H.unitBin clock G c r := by
  unfold unitBin
  apply Fintype.sum_equiv (indices eq _)
  intro j
  have h : j.val = (indices eq (lastDepth clock G) j).val := rfl
  rw [same_rank eq clock G h,length,length,same_node eq _ h]

end Forest

theorem histogram_linear (F : Forest P) (scale : Fin F.roots → ℝ)
    (clock : Clock) (G : Grid) (r : Fin (G.horizon+1)) :
    histogram F scale clock G r = ∑ b, scale b * F.unitBin clock G b r := by
  unfold histogram Allocation.bins
  rw [Finset.sum_filter,Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Forest.unitBin,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Forest.supply,mul_ite,mul_zero,mul_div_assoc]
  split_ifs <;> rfl

variable {g : GaugeGroup} {slope : ℝ} {m o : ℕ → ℕ} {i : ℕ}

variable {hm : StrictMono m} {F₀ : ℕ → ℝ → ℝ}
    {S : Row g slope m o hm F₀} {A : History.Family g slope}
    {W : Recut.Tables} {row base : ℕ → History.Law} {rows : Bands.Rows}

end
end Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.WilsonConditioner
