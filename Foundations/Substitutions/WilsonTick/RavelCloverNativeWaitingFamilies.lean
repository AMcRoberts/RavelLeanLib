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

theorem slot_bound (x : Fin n) (hn : 2 ≤ n)
    (pisot : IsPisotPoly σ.mat.charpoly β)
    (irr : Irreducible ((σ.mat.map (Int.castRingHom ℚ)).charpoly))
    (lengths : σ.LengthVec β ℓ) :
    ∃ B : ℕ, ∀ w, PlacedFree σ β ℓ w → w.2/2 ≤ B := by
  obtain ⟨B,hB⟩ := family_bound (R := fun a b : Fin n => a = b)
    x hn pisot irr lengths (fun _ => rfl)
  refine ⟨B,?_⟩
  rintro w ⟨φ,lo,hi,inj,free⟩
  have bound := hB lo hi _ free
  rwa [Finset.card_image_of_injOn inj,owners_card] at bound

/-- At lattice offsets the full no-pair theorem sharpens the finite
bound. It applies even if the placement depends on the grid and tick. -/
theorem at_most_one (hn : 2 ≤ n)
    (pisot : IsPisotPoly σ.mat.charpoly β)
    (irr : Irreducible ((σ.mat.map (Int.castRingHom ℚ)).charpoly))
    (lengths : σ.LengthVec β ℓ) {w : ℕ × ℕ} (p : PlacedFree σ β ℓ w) :
    w.2/2 ≤ 1 := by
  classical
  obtain ⟨φ,lo,hi,inj,free⟩ := p
  rw [← owners_card]
  apply Finset.card_le_one.mpr
  intro j hj k hk
  apply inj hj hk
  by_contra ne
  have sub : ({φ j,φ k} : Finset (Tile n)) ⊆ (owners w).image φ := by
    intro Q hQ
    simp only [Finset.mem_insert,Finset.mem_singleton] at hQ
    rcases hQ with rfl|rfl
    · exact Finset.mem_image_of_mem _ hj
    · exact Finset.mem_image_of_mem _ hk
  exact LatticeNoTrap.no_pair_family hn pisot irr lengths ne
    ⟨free.room,fun P h => free.inside P (sub h),
      fun P hp Q hq => free.free P (sub hp) Q (sub hq)⟩

/-- The localization of free families over every multiply owned tick.
No area bound, numerical rate or summability is a field of this predicate. -/
def localPlacement (σ : PisotSpec.Subst n) (β : ℝ) (ℓ : Fin n → ℝ)
    (g : GaugeGroup) (slope : ℝ) (m o : ℕ → ℕ) (i : ℕ) :=
  ∀ K : ℕ, ∀ᶠ a in nested, ∀ w : ℕ × ℕ, w.1+w.2 ≤ K →
    ∀ t ∈ strip (m a.2) i w.1 w.2,
    (∀ j ∈ owners w, t ∈ occupied g slope m o i K a j) → PlacedFree σ β ℓ w

theorem strip_exclusion (x : Fin n) (hn : 2 ≤ n)
    (pisot : IsPisotPoly σ.mat.charpoly β)
    (irr : Irreducible ((σ.mat.map (Int.castRingHom ℚ)).charpoly))
    (lengths : σ.LengthVec β ℓ)
    (placement : localPlacement σ β ℓ g slope m o i) :
    ∃ H, stripBudget g slope m o i H := by
  obtain ⟨B,hB⟩ := slot_bound x hn pisot irr lengths
  refine ⟨B+1,0,?_⟩
  intro K L _ inside _
  apply Eventually.frequently
  filter_upwards [placement K] with a localize cover
  have empty (w) (hw : w ∈ L) : strip (m a.2) i w.1 w.2 = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro t ht
    have p := localize w (inside w hw).1 t ht (fun j hj => cover w hw j hj ht)
    exact Nat.not_succ_le_self _ ((inside w hw).2.trans (hB w p))
  have zero : area (m a.2) i L = 0 := by
    unfold area
    apply List.sum_eq_zero
    intro a' ha'
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp ha'
    simp [empty w hw]
  rw [zero]
  exact Nat.zero_le _

theorem finite_family_payment (hg : g.IsSimple) (hs : 0 < slope)
    (C : Record A W S row base rows) (fit : radius i ≤ traceRadius)
    (x : Fin n) (hn : 2 ≤ n) (pisot : IsPisotPoly σ.mat.charpoly β)
    (irr : Irreducible ((σ.mat.map (Int.castRingHom ℚ)).charpoly))
    (lengths : σ.LengthVec β ℓ)
    (placement : localPlacement σ β ℓ g slope m o i) :
    Summable (fun k => tick (i+k)*count C.law i k) ∧
      Summable (fun k => Transport.unpaired S.spectrum (i+k)) ∧
      Summable (fun k => excess S.spectrum (i+k)) ∧
      S.spectrum ≠ 0 ∧ (∃ c, S.Calibrated c) := by
  obtain ⟨H,budget⟩ := strip_exclusion x hn pisot irr lengths placement
  exact (strip_payment hg hs C fit H).mp budget

/-- A check on the scope of a pointwise placement. At height two
the two owners of the four-cut strip are j and j+1. If j misses
its birth edge, both cover the next tick interval. -/
theorem placement_birth (_C : Record A W S row base rows)
    (fit : radius i ≤ traceRadius) (hn : 2 ≤ n) (pisot : IsPisotPoly σ.mat.charpoly β)
    (irr : Irreducible ((σ.mat.map (Int.castRingHom ℚ)).charpoly))
    (lengths : σ.LengthVec β ℓ)
    (placement : localPlacement σ β ℓ g slope m o i) (b : ℕ) :
    ∀ᶠ a in nested, Passage.Hit g slope m o i a (b+1) (b+2) := by
  let w : ℕ × ℕ := (b,4)
  let k := b+2
  have sm := (radius_anti (Nat.le_add_right i k)).trans fit
  filter_upwards [placement (b+4),pair_eventually S.pair.axial sm 1] with a loc pair
  by_contra miss
  let t := addr (m a.2) i (k+1)
  have lt : t < addr (m a.2) i k := by
    unfold t addr
    rw [← Nat.add_assoc]
    exact pair.2.1
  have mem : t ∈ strip (m a.2) i w.1 w.2 := by
    apply Finset.mem_Ico.mpr
    exact ⟨le_rfl,by simpa [w,k] using lt⟩
  have paid := loc w le_rfl t mem
  have p : PlacedFree σ β ℓ w := by
    apply paid
    intro j hj
    obtain ⟨jl,ju⟩ := Finset.mem_Icc.mp hj
    have lo : b+1 ≤ j := jl
    have hi : j ≤ k := by simpa [w,k] using ju
    have no : ¬ Passage.Hit g slope m o i a j k :=
      fun hit => miss (native_prefix fit lo hit)
    have later := (active_iff (K := b+4) (by unfold k; omega : k < b+4)).mp no
    exact Finset.mem_Ico.mpr
      ⟨addr_anti _ _ later,lt.trans_le (addr_anti _ _ hi)⟩
  exact (by decide : ¬ (4:ℕ)/2 ≤ 1) (at_most_one hn pisot irr lengths p)

theorem placement_deadline (C : Record A W S row base rows) (hs : 0 < slope)
    (fit : radius i ≤ traceRadius) (hn : 2 ≤ n) (pisot : IsPisotPoly σ.mat.charpoly β)
    (irr : Irreducible ((σ.mat.map (Int.castRingHom ℚ)).charpoly))
    (lengths : σ.LengthVec β ℓ)
    (placement : localPlacement σ β ℓ g slope m o i) :
    displacements C.law i ⊆ Set.Iic 2 := by
  rw [depth_iff]
  intro j
  obtain ⟨a,pass,parent⟩ :=
    ((placement_birth C fit hn pisot irr lengths placement j).and
      (grid_parent C hs fit j (j+2))).exists
  exact parent pass

theorem singleton_placement (x : Fin n) (lengths : σ.LengthVec β ℓ)
    {w : ℕ × ℕ} (small : w.2/2 ≤ 1) : PlacedFree σ β ℓ w := by
  let T : Tile n := (x,0)
  let φ := fun _ : ℕ => T
  have c : (owners w).card ≤ 1 := by rwa [owners_card]
  have only (P : Tile n) (h : P ∈ (owners w).image φ) : P = T := by
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp h
    rfl
  refine ⟨φ,lft ℓ T,rgt ℓ T,?_,PisotSpec.UnmatchedDecay.lft_lt_rgt lengths T,?_,?_⟩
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

theorem placement_iff_birth (C : Record A W S row base rows)
    (fit : radius i ≤ traceRadius) (x : Fin n)
    (hn : 2 ≤ n) (pisot : IsPisotPoly σ.mat.charpoly β)
    (irr : Irreducible ((σ.mat.map (Int.castRingHom ℚ)).charpoly))
    (lengths : σ.LengthVec β ℓ) :
    localPlacement σ β ℓ g slope m o i ↔
      ∀ b : ℕ, ∀ᶠ a in nested, Passage.Hit g slope m o i a (b+1) (b+2) :=
  ⟨fun p => placement_birth C fit hn pisot irr lengths p,birth_placement x lengths⟩


end
end Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.WilsonTicks
