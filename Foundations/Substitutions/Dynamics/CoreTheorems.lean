import Foundations.Substitutions.Dynamics.IntrinsicScale
import Foundations.Substitutions.Dynamics.SingularTiling
import Foundations.Substitutions.Dynamics.LevelCarrier

/-! # The core theorems

The existence test covers every finite substitution and all positive tile lengths.
For every expanding length system, each realized trapped overlap tiles its exact
intersection at all depths. Each sheet also gives a legal two-sided tiling at its seam.
The level-wise principle allows changing populations and restricted directives.
These conclusions need neither Pisot nor irreducibility.

The spectral results below specify their own hypotheses. The physical translation
flow is treated directly via the proved overlap, mismatch and spectral theorems. -/

namespace Ravel

open PisotSpec PisotSpec.Subst PisotSpec.IntrinsicTiling PisotSpec.ATGConclusions
open PisotSpec.SingularTiling PisotSpec.CriticalCarrier
open Foundations.Substitutions.Geometry Foundations.Substitutions.Geometry.PhysicalWordRealization
open CompactOriginalPhysicalSource MeasureTheory TileChains ResetBranching UnmatchedDecay

variable {n : ℕ}

/-- **The substitution theorem.** Nothing is supplied: no widths, no scale, no condition on the
rule. Every refinement places its reads bijectively, with the rank of the slot matrix equal to the
total width. Either there is no tiling for any lengths (and the widths stay bounded), or the unit
tiling exists with an invariant flow, and either some root `b > 1` of the incidence polynomial
carries lengths, an invariant flow, the exact slow/tiled dichotomy of every closed chain and exactly
one of the regular and singular packet outcomes, or every root is obstructed and no lengths exist. -/
theorem substitution_theorem (σ : Subst n) :
    (∀ k (w : List (Fin n)),
      Function.Bijective (place (⟨σ.iter k⟩ : Subst n) w) ∧
      ((slotMatrix (⟨σ.iter k⟩ : Subst n) w).map (Int.castRingHom ℚ)).rank =
        (w.map (width σ k)).sum) ∧
    ((hasTiling σ = false ∧ (∃ N, ∀ k a, width σ k a < N) ∧
      ∀ ℓ : Fin n → ℝ, IsEmpty (PhysicalTiling σ.img ℓ)) ∨
    (hasTiling σ = true ∧ Nonempty (PhysicalTiling σ.img (fun _ => 1)) ∧
      InvariantFlow σ (fun _ => 1) ∧
      ((∃ (b : ℝ) (l : Fin n → ℝ) (L : σ.LengthVec b l) (ex : 1 < b),
        b ∈ (incidence σ).charpoly.roots ∧ InvariantFlow σ l ∧
        (∀ X, bd X = 0 → (¬ Slow σ l X ↔ ∃ k Q, Tiled σ b l X k Q)) ∧
        (RegularPackets L ex ∨ SingularPacket L ex) ∧
        ¬ (RegularPackets L ex ∧ SingularPacket L ex)) ∨
      ((∀ b ∈ (incidence σ).charpoly.roots, Obstruction σ b) ∧
        ∀ b l, ¬ σ.LengthVec b l)))) :=
  intrinsic_main σ

/-- **The tiling flow, for every length system.** Without expansion or letters the physical
tiling space is empty. Otherwise the flow carries an invariant probability measure, and every
closed chain is slow, or lies over at least two sheets that never coincide, each column holding
exactly as many tiles as the family, each sheet converging at a seam to a legal bi-infinite tiling
of the hull; a closed chain fails to be slow exactly when it is tiled, and exactly one of the
regular and singular packet outcomes holds. -/
theorem tiling_flow_theorem (σ : Subst n) {β : ℝ} {ℓ : Fin n → ℝ} (len : σ.LengthVec β ℓ) :
    ((n = 0 ∨ β ≤ 1) ∧ IsEmpty (PhysicalTiling σ.img ℓ)) ∨
    (∃ ex : 1 < β,
      (∃ μ : Measure (PhysicalTiling σ.img ℓ), IsProbabilityMeasure μ ∧
        ∀ t, MeasurePreserving ((physicalFlow σ.img ℓ).act t) μ μ) ∧
      (∀ X : Fin n → Lau n, bd X = 0 → Slow σ ℓ X ∨
        ∃ lo hi S, Family σ β ℓ (fun a b => a = b) lo hi S ∧ 2 ≤ S.card ∧
          (∀ m t, β^m * lo ≤ t → t < β^m * hi → (cfg σ ℓ S m t).card = S.card) ∧
          ∀ P ∈ S, ∃ (m J p : ℕ) (b : ℝ) (C : Configuration σ.img ℓ), β^m * lo < b ∧
            b < β^m * hi ∧ 0 < p ∧ ∀ Q (k : ℤ), k.natAbs ≤ Q → ∃ A,
              Below σ (m + J + p*Q) P A ∧ A.1 = C.label k ∧ lft ℓ A = β^(J + p*Q) * b + C.endpoint k) ∧
      (∀ X, bd X = 0 → (¬ Slow σ ℓ X ↔ ∃ k Q, Tiled σ β ℓ X k Q)) ∧
      (RegularPackets len ex ∨ SingularPacket len ex) ∧
      ¬ (RegularPackets len ex ∧ SingularPacket len ex)) := by
  rcases tiling_cases len with e | ⟨ex, μ, tiled, pk, nb⟩
  · exact Or.inl e
  · refine Or.inr ⟨ex, μ, fun X closed => ?_, tiled, pk, nb⟩
    rcases isEmpty_or_nonempty (Fin n) with e | ⟨⟨a⟩⟩
    · exact Or.inl fun _ Q => isEmptyElim Q.1
    · exact (singular_tiling_flow len ex a).2 X closed

/-- **The linear carrier principle: the ATG conclusion limiting information carriers.** For every
expanding length system, a closed chain carries information (fails to be slow) exactly when it is a
critical tiling; a realized trap gives a tiled return; a realized trap is exactly a singular packet
(a closed class of unmatched overlaps whose count matrix has `β` as an eigenvalue, with an exact zero
mode and full width at every level); trap freedom is exactly the regular outcome; and the two never
hold together. On the original Pisot specification this is the linear carrier principle, together
with the Pisot conjecture in trap form (`atg_main`). -/
theorem linear_carrier_principle :
    LinearCarrierPrinciple ∧ PisotConjectureTrap ∧
    ∀ {n : ℕ} (σ : Subst n) {β : ℝ} {ℓ : Fin n → ℝ} (len : σ.LengthVec β ℓ) (ex : 1 < β),
      (∀ X, bd X = 0 → (¬ Slow σ ℓ X ↔ ∃ k Q, Tiled σ β ℓ X k Q)) ∧
      (∀ (T : Finset (Overlap n)), σ.IsTrapSet β ℓ T → ∀ o ∈ T, σ.RealOverlap β ℓ o →
        TiledReturn σ β ℓ) ∧
      (¬ SplitSlow.TrapFree σ β ℓ ↔ SingularPacket len ex) ∧
      (SplitSlow.TrapFree σ β ℓ ↔ RegularPackets len ex) ∧
      ¬ (RegularPackets len ex ∧ SingularPacket len ex) := by
  refine ⟨atg_main.1, atg_main.2.2.1, ?_⟩
  intro n σ β ℓ len ex
  exact ⟨fun _ closed => non_slow_iff_tiled len ex closed,
    fun _ tr o ho real => tiled_return_of_trap len ex tr o ho real,
    (singular_packet_iff len ex).symm, (regular_packets_iff len ex).symm,
    (expanding_coverage len ex).2.2⟩


/-- Every positive placement of a finite substitution has the same existence
test. The test also decides existence of an invariant probability measure. -/
theorem all_positive_placements (σ : Subst n) (ℓ : Fin n → ℝ) (pos : ∀ a, 0 < ℓ a) :
    (Nonempty (PhysicalTiling σ.img ℓ) ↔ Long σ) ∧ (InvariantFlow σ ℓ ↔ Long σ) :=
  ⟨(tiling_iff σ ℓ pos).trans (hasTiling_iff_long σ),
    (flow_iff σ ℓ pos).trans (hasTiling_iff_long σ)⟩

/-- The regular packet alternative gives pure point spectrum of the physical
translation flow for primitive substitutions with finite realized overlaps. -/
theorem regular_tiling_spectrum {σ : Subst n} {β : ℝ} {ℓ : Fin n → ℝ}
    (len : σ.LengthVec β ℓ) (ex : 1 < β) (prim : σ.mat.IsPrimitive)
    (finite : {o : Overlap n | σ.RealOverlap β ℓ o}.Finite)
    (regular : RegularPackets len ex)
    (μ : Measure (PhysicalTiling σ.img ℓ)) [IsProbabilityMeasure μ]
    (preserving : ∀ t, MeasurePreserving ((physicalFlow σ.img ℓ).act t) μ μ) :
    PureDiscreteSpectra (flowProfile (physicalFlow σ.img ℓ) μ preserving) := by
  have free : SplitSlow.TrapFree σ β ℓ := (regular_packets_iff len ex).mp regular
  exact SpectralBridge.PisotSpectrum.pure_point prim len finite free μ preserving

/-- Derive the physical spectral conclusion directly from the proved
trap exclusion. All overlap and spectral steps are internal to Lean. -/
theorem pisot_tiling_from_carrier {σ : Subst n} (h : σ.InvertiblePisot) (a : Fin n) :
    ∃ β : ℝ, ∃ ℓ : Fin n → ℝ, IsPisotPoly σ.mat.charpoly β ∧ σ.LengthVec β ℓ ∧
      InvariantFlow σ ℓ ∧
      ∀ (μ : Measure (PhysicalTiling σ.img ℓ)) [IsProbabilityMeasure μ]
        (preserving : ∀ t, MeasurePreserving ((physicalFlow σ.img ℓ).act t) μ μ),
        PureDiscreteSpectra (flowProfile (physicalFlow σ.img ℓ) μ preserving) := by
  obtain ⟨β,pisot⟩ := h.2
  obtain ⟨ℓ,len⟩ := Resolution.exists_lengthVec h.1 pisot
  have ex := pisot.2.1
  have free : SplitSlow.TrapFree σ β ℓ := by
    intro T tr o ho real
    exact pisot_of_LCP linear_carrier_principle.1 n σ h
      ⟨β,ℓ,pisot,len,T,⟨o,ho,real⟩,fun b hb => ⟨tr.overlap b hb,tr.noncoin b hb⟩,tr.closed⟩
  have regular := (regular_packets_iff len ex).mpr free
  have tiling := (SpectralBridge.PisotSpectrum.tiling_nonempty_iff len a).mpr ex
  have measure := (SpectralBridge.PisotSpectrum.invariant_exists_iff len).mp tiling
  exact ⟨β,ℓ,pisot,len,measure,regular_tiling_spectrum len ex
    (σ.invertiblePisot_isPrimitive h) (OverlapCoincidence.realized_finite pisot len) regular⟩

/-- A point of any legal configuration belongs to exactly one half-open tile. -/
theorem unique_address {σ : Subst n} {ℓ : Fin n → ℝ}
    (C : Configuration σ.img ℓ) (x : ℝ) :
    ∃! i : ℤ, C.endpoint i ≤ x ∧ x < C.endpoint (i+1) := by
  obtain ⟨i,hi,hi'⟩ := C.covers x
  refine ⟨i,⟨hi,hi'⟩,?_⟩
  rintro j ⟨hj,hj'⟩
  rcases lt_trichotomy j i with lt | same | gt
  · have edge := C.increasing.monotone (Int.add_one_le_of_lt lt)
    exact (not_lt_of_ge (edge.trans hi) hj').elim
  · exact same
  · have edge := C.increasing.monotone (Int.add_one_le_of_lt gt)
    exact (not_lt_of_ge (edge.trans hj) hi').elim

/-- Exact coverage of the growing window and its two-sided seam tiling. -/
def SheetTiles (σ : Subst n) (β : ℝ) (ℓ : Fin n → ℝ) (lo hi : ℝ) (P : Tile n) : Prop :=
    (∀ m t, β^m * lo ≤ t → t < β^m * hi →
      (∃! A, Below σ m P A ∧ lft ℓ A ≤ t ∧ t < rgt ℓ A) ∧
      ∀ k, tileAt σ ℓ k (β^k*t) (tileAt σ ℓ m t P) = tileAt σ ℓ (m+k) (β^k*t) P) ∧
    ∃ (m J p : ℕ) (b : ℝ) (C : Configuration σ.img ℓ),
      β^m * lo < b ∧ b < β^m * hi ∧ 0 < p ∧
      ∀ x : ℝ, ∃! i : ℤ, C.endpoint i ≤ x ∧ x < C.endpoint (i+1) ∧
        ∀ N : ℕ, i.natAbs ≤ N →
          ∃! A, Below σ (m+J+p*N) P A ∧ A.1 = C.label i ∧
            lft ℓ A = β^(J+p*N)*b + C.endpoint i ∧
            rgt ℓ A = β^(J+p*N)*b + C.endpoint (i+1) ∧
            lft ℓ A ≤ β^(J+p*N)*b + x ∧ β^(J+p*N)*b + x < rgt ℓ A

/-- Every sheet tiles its whole inflated window at every depth, and gives a
legal tiling of the entire line at its seam. The same configuration and
seam work for every point, with its label and both endpoints recovered
on the original sheet at every sufficiently large return depth. -/
theorem every_singular_sheet {σ : Subst n} {β : ℝ} {ℓ : Fin n → ℝ}
    (len : σ.LengthVec β ℓ) (ex : 1 < β) {lo hi : ℝ} {S : Finset (Tile n)}
    (F : Family σ β ℓ (fun a b => a = b) lo hi S) (P : Tile n) (hP : P ∈ S) :
    SheetTiles σ β ℓ lo hi P := by
  constructor
  · intro m t l r
    obtain ⟨below,left,right⟩ := tileAt_spec len (zero_lt_one.trans ex) F l r hP
    refine ⟨⟨_,⟨below,left,right⟩,?_⟩,column_comp len ex F l r P hP⟩
    rintro B ⟨under,a,b⟩
    exact below_unique len under below a b left right
  · obtain ⟨m,J,p,b,C,l,r,hp,realize⟩ := sheet_tiling len ex F hP
    refine ⟨m,J,p,b,C,l,r,hp,?_⟩
    intro x
    obtain ⟨i,⟨left,right⟩,uniq⟩ := unique_address C x
    refine ⟨i,⟨left,right,?_⟩,fun j hj => uniq j ⟨hj.1,hj.2.1⟩⟩
    intro N hn
    obtain ⟨A,under,lab,atLeft⟩ := realize N i hn
    have atRight : rgt ℓ A = β^(J+p*N)*b + C.endpoint (i+1) := by
      change lft ℓ A + ℓ A.1 = _
      rw [atLeft,lab,C.length_eq,add_assoc]
    have a : lft ℓ A ≤ β^(J+p*N)*b + x := atLeft.le.trans (add_le_add_right left _)
    have c : β^(J+p*N)*b + x < rgt ℓ A := (add_lt_add_right right _).trans_eq atRight.symm
    refine ⟨A,⟨under,lab,atLeft,atRight,a,c⟩,?_⟩
    rintro B ⟨below,_,_,_,u,v⟩
    exact below_unique len below under u v a c

/-- All descendants of every persistent tile of the original closed chain
are themselves critical tilings, at their own addresses in that chain. -/
theorem every_critical_descendant {σ : Subst n} {β : ℝ} {ℓ : Fin n → ℝ}
    (len : σ.LengthVec β ℓ) (ex : 1 < β) (X : Fin n → Lau n) (closed : bd X = 0)
    (k : ℕ) (Q : Tile n) (live : Persistent σ ℓ X k Q) :
    ∀ d R, Below σ d Q R → Tiled σ β ℓ X (k+d) R := by
  intro d R under
  apply (tiled_iff len ex closed (k+d) R).mpr
  apply (critVal_eq_iff len (zero_lt_one.trans ex)).mpr
  exact live.below under

/-- The actual trapped pair tiles its full intersection. Every point at
every depth has one tile on each sheet and each tile belongs to exactly
one sheet. Both sheets also tile the line at their own seams. -/
theorem every_trapped_overlap {σ : Subst n} {β : ℝ} {ℓ : Fin n → ℝ}
    (len : σ.LengthVec β ℓ) (ex : 1 < β) {T : Finset (Overlap n)}
    (tr : σ.IsTrapSet β ℓ T) (o : Overlap n) (ho : o ∈ T) (real : σ.RealOverlap β ℓ o) :
    (∀ m, OverlapCoincidence.unmatchedWidth σ β ℓ m o = β^m * ovLen ℓ o) ∧
    ∃ (d : ℕ) (root : Fin n) (i j r s : Fin (σ.iter d root).length) (P Q : Tile n),
      let W := σ.iter d root
      let lo := max (lft ℓ P) (lft ℓ Q)
      let hi := min (rgt ℓ P) (rgt ℓ Q)
      let S : Finset (Tile n) := open Classical in {P,Q}
      W.get r = W.get s ∧ P = (W.get i,OrderedResidueSupport.cut W i) ∧
      Q = (W.get j,OrderedResidueSupport.cut W j + (OrderedResidueSupport.cut W s - OrderedResidueSupport.cut W r)) ∧
      P.1 = o.1 ∧ Q.1 = o.2.1 ∧ lft ℓ Q = lft ℓ P + o.2.2 ∧
      P ≠ Q ∧ Family σ β ℓ (fun a b => a = b) lo hi S ∧
      (∀ R ∈ S, SheetTiles σ β ℓ lo hi R) ∧
      ∀ m t, β^m * lo ≤ t → t < β^m * hi →
        (cfg σ ℓ S m t).card = 2 ∧
        ((columnMatrix σ ℓ S m t).map (Int.castRingHom ℚ)).rank = 2 ∧
        ∀ A ∈ cfg σ ℓ S m t, ∃! R, R ∈ S ∧ Below σ m R A := by
  classical
  have hb := zero_lt_one.trans ex
  refine ⟨full_width len hb tr ho,?_⟩
  obtain ⟨d,root,i,j,r,s,P,Q,lo,hi,eq,left,right,x,y,disp,low,high,ne,F⟩ :=
    placed_return_family (R := fun a b : Fin n => a = b) len hb
      (fun _ => rfl) (fun _ _ h => h.symm) tr (fun a ha z l => tr.noncoin a ha ⟨l,z⟩) o ho real
  subst lo
  subst hi
  refine ⟨d,root,i,j,r,s,P,Q,eq,left,right,x,y,disp,ne,F,every_singular_sheet len ex F,?_⟩
  intro m t lower upper
  have two : ({P,Q} : Finset (Tile n)).card = 2 := Finset.card_pair ne
  have col := cfg_card len ex (fun _ => rfl) F lower upper
  have rank := column_rank len ex F lower upper (d := 0) (by simp)
    (columnMatrix σ ℓ {P,Q} m t) (fun _ _ => by rw [sub_self])
  refine ⟨col.trans two,rank.trans two,?_⟩
  intro A hA
  obtain ⟨R,hR,under,a,b⟩ := (mem_cfg len hb F lower upper A).mp hA
  refine ⟨R,⟨hR,under⟩,?_⟩
  rintro U ⟨hU,child⟩
  exact tiles_distinct len ex (fun _ => rfl) F lower upper hU hR child under a b

section Level

open LevelCarrier

/-- **The level-wise linear carrier principle.** On every refinement tree with changing populations
in which each admissible history continues: every shared level has a singular defect matrix exactly
when one starting representative saturates every refinement, exactly when its compatible integral
carrier population keeps the full width along every admissible history, exactly when a nonempty
descendant-closed family of noncoincident populations exists; otherwise some level has a strictly
positive defect in every starting direction. -/
theorem level_carrier_principle {D S K : Type*} [DecidableEq D] [DecidableEq S] [Field K]
    [LinearOrder K] [IsStrictOrderedRing K] (G : Geometry D S K)
    (extend : ∀ h, G.Adm h → (G.A h).Nonempty) :
    ((∀ n, (G.capacity n).det = 0) ↔ ∃ i ∈ G.X [], ∀ h, G.Adm h → G.defect h i = 0) ∧
    ((∃ i ∈ G.X [], ∀ h, G.Adm h → G.defect h i = 0) ↔
      ∃ i ∈ G.X [], (∀ h a j, G.carrier i (a :: h) j = ∑ k ∈ G.X h, G.carrier i h k * G.N h a k j) ∧
        ∀ h, G.Adm h → ∑ j ∈ G.X h, G.m h j * (G.carrier i h j : K) = G.B h * G.m [] i) ∧
    ((∃ i ∈ G.X [], ∀ h, G.Adm h → G.defect h i = 0) ↔ ∃ T, G.Closed T) ∧
    ((∃ n, ∀ i, 0 < G.capacity n i i) ↔ ¬ ∀ n, (G.capacity n).det = 0) :=
  G.level_carrier extend

/-- **The finite cutoff.** For a finite-state presentation of the directives, populations, child
counts and coincidence exits (widths and expansions unrestricted), a singular level of depth
`D = ∑_q |X_q|` makes every level singular. -/
theorem level_cutoff {D S K Q : Type*} [DecidableEq D] [DecidableEq S] [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [Fintype Q] (G : Geometry D S K) (F : G.FiniteState Q)
    (extend : ∀ h, G.Adm h → (G.A h).Nonempty) (z : (G.capacity F.size).det = 0) :
    ∀ n, (G.capacity n).det = 0 :=
  F.cutoff_det extend z

end Level

end Ravel

#print axioms Ravel.substitution_theorem
#print axioms Ravel.tiling_flow_theorem
#print axioms Ravel.linear_carrier_principle
#print axioms Ravel.level_carrier_principle
#print axioms Ravel.level_cutoff
#print axioms Ravel.LevelCarrier.PacketTree.packet_carrier
#print axioms Ravel.LevelCarrier.PacketTree.stationary_carrier
#print axioms Ravel.all_positive_placements
#print axioms Ravel.regular_tiling_spectrum
#print axioms Ravel.pisot_tiling_from_carrier
#print axioms Ravel.unique_address
#print axioms Ravel.every_singular_sheet
#print axioms Ravel.every_critical_descendant
#print axioms Ravel.every_trapped_overlap
