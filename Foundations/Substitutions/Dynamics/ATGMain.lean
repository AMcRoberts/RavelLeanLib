import Foundations.Substitutions.Dynamics.ATGConsequences
import Foundations.Substitutions.Dynamics.ATGSource

/-! Exhaustion of the tiling cases. A finite closed class is itself a
complete packet even when the space of all realized overlaps is infinite. -/
namespace PisotSpec.ATGConclusions

open Subst SplitSlow CriticalCarrier SingularTiling TileChains ResetBranching
open Foundations.Substitutions.Model Foundations.Substitutions.Model.PisotMassGap
open Foundations.Substitutions.Geometry Foundations.Substitutions.Geometry.PhysicalWordRealization
open CompactOriginalPhysicalSource MeasureTheory Matrix
open Classical
variable {n : ℕ} {σ : Subst n} {β : ℝ} {ℓ : Fin n → ℝ}

/-- Every finite realization-closed set of unmatched vertices gives
a trap on the same overlaps. -/
theorem trap_in_packet (len : σ.LengthVec β ℓ) (ex : 1 < β)
    (D : Finset (Overlap n))
    (cl : ∀ o ∈ D, ∀ z, σ.IsChild β ℓ o z → z ∈ D) :
    let C := SourceMassBudget.Native.packet σ β ℓ ex.le len D cl
    ∀ S : Finset C.NC, C.ClosedNC S →
      σ.IsTrapSet β ℓ (S.image (fun i => i.val.val)) := by
  intro C S closed
  constructor
  · intro o ho
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ho
    exact (Finset.mem_filter.mp i.val.property).2
  · intro o ho
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ho
    exact (SourceMassBudget.Native.packet_coin σ β ℓ ex.le len D cl i.val).mp i.property
  · intro o ho z hz
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ho
    have hz' : z ∈ SourceMassBudget.Native.proper ℓ D := by
      refine Finset.mem_filter.mpr ⟨cl _ (Finset.mem_filter.mp i.val.property).1 _ hz,?_⟩
      obtain ⟨_,_,_,_,_,ov⟩ := hz
      exact ov
    obtain ⟨e,he,hit⟩ :=
      (SourceMassBudget.Native.packet_step σ β ℓ ex.le len D cl i.val ⟨z,hz'⟩).mpr hz
    obtain ⟨j,hj,out⟩ := closed.2 i hi e he
    exact Finset.mem_image.mpr ⟨j,hj,congrArg Subtype.val (out.symm.trans hit)⟩

/-- Test the full class by its own packet. A complete list of all the
other overlaps plays no role. -/
theorem packet_on_trap (len : σ.LengthVec β ℓ) (ex : 1 < β)
    {T : Finset (Overlap n)} (tr : σ.IsTrapSet β ℓ T) (some : T.Nonempty) :
    let C := SourceMassBudget.Native.packet σ β ℓ ex.le len T tr.closed
    ∃ _ : Nonempty C.NC, C.HasClosedNCClass ∧ C.neutralGroundEnergy = 0 ∧
      massGap C = 0 ∧ C.ncCountMatrix.charpoly.eval β = 0 ∧
      (∀ m, SourceMassBudget.surviving C.ncKernel m = 1) ∧
      (∀ i : C.NC, ∀ m, C.ncKernel.survival () m i = 1) ∧
      C.neutralSurvival *ᵥ (fun _ => 1) = (fun _ => 1) ∧
      C.neutralH *ᵥ (fun _ => 1) = 0 := by
  intro C
  have nc (u : SourceMassBudget.Native.proper ℓ T) : C.coincidence u = false :=
    (SourceMassBudget.Native.packet_coin σ β ℓ ex.le len T tr.closed u).mpr
      (tr.noncoin _ (Finset.mem_filter.mp u.property).1)
  obtain ⟨o,ho⟩ := some
  let v : SourceMassBudget.Native.proper ℓ T := ⟨o,Finset.mem_filter.mpr ⟨ho,tr.overlap _ ho⟩⟩
  have live : Nonempty C.NC := ⟨⟨v,nc v⟩⟩
  have closed : C.HasClosedNCClass :=
    ⟨Finset.univ,Finset.univ_nonempty,fun i _ e _ => ⟨⟨_,nc (C.target i.val e.1)⟩,Finset.mem_univ _,rfl⟩⟩
  have ground := C.neutral_zero_iff_closed.mpr closed
  have zero := C.native_mass_zero_iff.mpr (Or.inl closed)
  have full (i : C.NC) : ∑ j, C.neutralSurvival i j = 1 := by
    have none : IsEmpty C.Coin := ⟨fun j => j.property (nc j.val)⟩
    have eq := C.survival_absorption_row i
    simpa [CompletePacket.absorptionFraction] using eq
  have mode : C.neutralSurvival *ᵥ (fun _ => 1) = (fun _ => 1) := by
    funext i; simpa [mulVec,dotProduct] using full i
  refine ⟨live,closed,ground,zero,C.neutral_zero_iff_root.mp ground,
    (C.closed_budget closed).2.2,?_,mode,?_⟩
  · intro i m
    induction m generalizing i with
    | zero => rfl
    | succ m ih =>
      change (∑ j, C.neutralSurvival i j * C.ncKernel.survival () m j) = 1
      simp only [ih,mul_one]
      exact full i
  · change ((1-C.neutralSurvival)ᵀ * (1-C.neutralSurvival)) *ᵥ (fun _ => 1) = 0
    rw [← mulVec_mulVec,sub_mulVec,one_mulVec,mode,sub_self,mulVec_zero]

/-- The test ranges over finite closed sets of literal overlaps, so the
theorem does not postulate finiteness of the entire realized space. -/
theorem free_iff_all_packets (len : σ.LengthVec β ℓ) (ex : 1 < β) :
    TrapFree σ β ℓ ↔
    ∀ (D : Finset (Overlap n)) (cl : ∀ o ∈ D, ∀ z, σ.IsChild β ℓ o z → z ∈ D),
      (∀ o ∈ D, σ.RealOverlap β ℓ o) →
      (SourceMassBudget.Native.packet σ β ℓ ex.le len D cl).neutralH.PosDef := by
  constructor
  · intro free D cl real
    let C := SourceMassBudget.Native.packet σ β ℓ ex.le len D cl
    apply C.neutral_posDef_iff_charpoly_nonzero.mpr
    apply (BalanceRigidity.packet_charpoly_test C).mpr
    by_contra missing
    obtain ⟨S,hS⟩ := C.closed_nc_iff_not_all_reach.mpr missing
    have tr := trap_in_packet len ex D cl S hS
    obtain ⟨i,hi⟩ := hS.1
    exact free _ tr i.val.val (Finset.mem_image_of_mem _ hi)
      (real _ (Finset.mem_filter.mp i.val.property).1)
  · intro packets T tr o ho real
    let D := T.filter (σ.RealOverlap β ℓ)
    have sub (u : Overlap n) (hu : u ∈ D) := (Finset.mem_filter.mp hu).1
    have actual (u : Overlap n) (hu : u ∈ D) := (Finset.mem_filter.mp hu).2
    have dt : σ.IsTrapSet β ℓ D := ⟨fun u hu => tr.overlap _ (sub u hu),
      fun u hu => tr.noncoin _ (sub u hu),fun u hu z h => Finset.mem_filter.mpr
        ⟨tr.closed _ (sub u hu) _ h,realOverlap_child_realized σ β (zero_lt_one.trans ex) ℓ len
          (actual u hu) h⟩⟩
    obtain ⟨_,_,_,_,root,_⟩ := packet_on_trap len ex dt ⟨o,Finset.mem_filter.mpr ⟨ho,real⟩⟩
    exact (SourceMassBudget.Native.packet σ β ℓ ex.le len D dt.closed).neutral_posDef_iff_charpoly_nonzero.mp
      (packets D dt.closed actual) root

/-- The regular outcome on all finite closed sets of realized overlaps. -/
def RegularPackets (len : σ.LengthVec β ℓ) (ex : 1 < β) : Prop :=
  ∀ (D : Finset (Overlap n)) (cl : ∀ o ∈ D, ∀ z, σ.IsChild β ℓ o z → z ∈ D),
    (∀ o ∈ D, σ.RealOverlap β ℓ o) →
    let C := SourceMassBudget.Native.packet σ β ℓ ex.le len D cl
    C.neutralH.PosDef ∧ (∀ i : C.NC, C.ReachesCoincidence i) ∧
      SourceMassBudget.verdict C.ncKernel = 0 ∧
      ∀ [Nonempty C.NC], 0 < C.neutralGroundEnergy ∧ (0 < massGap C ↔ velocity C ≠ 0)

/-- The singular outcome supplies its own finite packet. Each vertex is
realized, a constant vector is an exact zero mode, and all the original
rows retain their entire width at every level. -/
def SingularPacket (len : σ.LengthVec β ℓ) (ex : 1 < β) : Prop :=
  ∃ (T : Finset (Overlap n)) (tr : σ.IsTrapSet β ℓ T),
    T.Nonempty ∧ (∀ o ∈ T, σ.RealOverlap β ℓ o) ∧
    (∀ o ∈ T, ∀ m, OverlapCoincidence.unmatchedWidth σ β ℓ m o = β^m * ovLen ℓ o) ∧
    TiledReturn σ β ℓ ∧
    let C := SourceMassBudget.Native.packet σ β ℓ ex.le len T tr.closed
    ∃ _ : Nonempty C.NC, C.HasClosedNCClass ∧ C.neutralGroundEnergy = 0 ∧
      massGap C = 0 ∧ C.ncCountMatrix.charpoly.eval β = 0 ∧
      (∀ m, SourceMassBudget.surviving C.ncKernel m = 1) ∧
      (∀ i : C.NC, ∀ m, C.ncKernel.survival () m i = 1) ∧
      C.neutralSurvival *ᵥ (fun _ => 1) = (fun _ => 1) ∧ C.neutralH *ᵥ (fun _ => 1) = 0 ∧
      (velocity C = 0 ∨
        ∃ m : ℝ, 0 < m ∧ m * speedSquared C ∈ spectrum ℝ C.neutralH ∧
          ∀ x : ℝ, x * speedSquared C ∈ spectrum ℝ C.neutralH → 0 < x → m ≤ x)

theorem regular_packets_iff (len : σ.LengthVec β ℓ) (ex : 1 < β) :
    RegularPackets len ex ↔ TrapFree σ β ℓ := by
  rw [free_iff_all_packets len ex]
  constructor
  · intro good D cl real
    exact (good D cl real).1
  · intro all D cl real
    let C := SourceMassBudget.Native.packet σ β ℓ ex.le len D cl
    have pd : C.neutralH.PosDef := all D cl real
    have paths := (BalanceRigidity.packet_charpoly_test C).mp
      (C.neutral_posDef_iff_charpoly_nonzero.mp pd)
    exact ⟨pd,paths,PisotAbsorption.verdict_zero C paths,fun {_} =>
      ⟨C.neutral_ground_positive_iff_access.mpr paths,massGap_pos_iff C paths⟩⟩

theorem singular_packet_iff (len : σ.LengthVec β ℓ) (ex : 1 < β) :
    SingularPacket len ex ↔ ¬ TrapFree σ β ℓ := by
  constructor
  · rintro ⟨T,tr,⟨o,ho⟩,real,_⟩ free
    exact free T tr o ho (real o ho)
  · intro missing
    unfold TrapFree at missing
    push Not at missing
    obtain ⟨T,tr,o,ho,real⟩ := missing
    let D := T.filter (σ.RealOverlap β ℓ)
    have sub (u : Overlap n) (hu : u ∈ D) := (Finset.mem_filter.mp hu).1
    have actual (u : Overlap n) (hu : u ∈ D) := (Finset.mem_filter.mp hu).2
    have hb := zero_lt_one.trans ex
    have dt : σ.IsTrapSet β ℓ D := ⟨fun u hu => tr.overlap _ (sub u hu),
      fun u hu => tr.noncoin _ (sub u hu),fun u hu z h => Finset.mem_filter.mpr
        ⟨tr.closed _ (sub u hu) _ h,realOverlap_child_realized σ β hb ℓ len (actual u hu) h⟩⟩
    have here : o ∈ D := Finset.mem_filter.mpr ⟨ho,real⟩
    let C := SourceMassBudget.Native.packet σ β ℓ ex.le len D dt.closed
    obtain ⟨ne,cl,energy,gap,root,survive,rows,fixed,zero⟩ := packet_on_trap len ex dt ⟨o,here⟩
    refine ⟨D,dt,⟨o,here⟩,actual,fun _ h => full_width len hb dt h,
      tiled_return_of_trap len ex dt o here real,ne,cl,energy,gap,root,survive,rows,fixed,zero,?_⟩
    by_cases stop : velocity C = 0
    · exact Or.inl stop
    obtain ⟨m,pos,me,least,_⟩ := C.first_positive_mass stop
    exact Or.inr ⟨m,pos,me,least⟩

/-- All expanding length systems, including all singularities. A chain
has exactly one of the two outcomes. The packet statement retains its own
realization condition and does not identify arbitrary chains with returns. -/
theorem expanding_coverage (len : σ.LengthVec β ℓ) (ex : 1 < β) :
    (∀ X, bd X = 0 → (¬ Slow σ ℓ X ↔ ∃ k Q, Tiled σ β ℓ X k Q)) ∧
    (RegularPackets len ex ∨ SingularPacket len ex) ∧
    ¬ (RegularPackets len ex ∧ SingularPacket len ex) := by
  refine ⟨fun _ h => non_slow_iff_tiled len ex h,?_⟩
  rw [regular_packets_iff,singular_packet_iff]
  exact ⟨Classical.em _,fun both => both.2 both.1⟩

/-- With lengths given, even expansion need not be assumed. Its failure
or an empty alphabet gives an empty physical tiling space. Otherwise the
flow carries an invariant probability and the two exact classifications
apply without a determinant, splitting, Pisot or finiteness condition. -/
theorem tiling_cases (len : σ.LengthVec β ℓ) :
    ((n = 0 ∨ β ≤ 1) ∧ IsEmpty (PhysicalTiling σ.img ℓ)) ∨
    (∃ ex : 1 < β,
      (∃ μ : Measure (PhysicalTiling σ.img ℓ), IsProbabilityMeasure μ ∧
        ∀ t, MeasurePreserving ((physicalFlow σ.img ℓ).act t) μ μ) ∧
      (∀ X, bd X = 0 → (¬ Slow σ ℓ X ↔ ∃ k Q, Tiled σ β ℓ X k Q)) ∧
      (RegularPackets len ex ∨ SingularPacket len ex) ∧
      ¬ (RegularPackets len ex ∧ SingularPacket len ex)) := by
  cases isEmpty_or_nonempty (Fin n) with
  | inl empty =>
    left
    have hz : n = 0 := by
      by_contra h
      exact isEmptyElim (⟨0,Nat.pos_of_ne_zero h⟩ : Fin n)
    refine ⟨Or.inl hz,⟨fun t => ?_⟩⟩
    induction t using Quotient.inductionOn with
    | h C => exact isEmptyElim (C.label 0)
  | inr letters =>
    obtain ⟨a⟩ := letters
    have iffTile := SpectralBridge.PisotSpectrum.tiling_nonempty_iff len a
    rcases lt_or_ge 1 β with ex|small
    · exact Or.inr ⟨ex,(SpectralBridge.PisotSpectrum.invariant_exists_iff len).mp (iffTile.mpr ex),
        expanding_coverage len ex⟩
    · exact Or.inl ⟨Or.inr small,⟨fun t => small.not_gt (iffTile.mp ⟨t⟩)⟩⟩

/-- The original LCP and certificate conclusions together with coverage
for every substitution with a length vector. Pisot is part of the original LCP
specification. It is not required by the tiling and packet alternatives. -/
theorem atg_main :
    LinearCarrierPrinciple ∧ NeverHalts ∧ PisotConjectureTrap ∧
    ∀ (r : ℕ) (s : Subst r) (b : ℝ) (l : Fin r → ℝ)
      (lengths : s.LengthVec b l),
      ((r = 0 ∨ b ≤ 1) ∧ IsEmpty (PhysicalTiling s.img l)) ∨
      (∃ expands : 1 < b,
      (∃ μ : Measure (PhysicalTiling s.img l), IsProbabilityMeasure μ ∧
        ∀ t, MeasurePreserving ((physicalFlow s.img l).act t) μ μ) ∧
      (∀ X, bd X = 0 → (¬ Slow s l X ↔ ∃ k Q, Tiled s b l X k Q)) ∧
      (RegularPackets lengths expands ∨ SingularPacket lengths expands) ∧
      ¬ (RegularPackets lengths expands ∧ SingularPacket lengths expands)) :=
  ⟨CriticalCarrier.linearCarrierPrinciple,certificate_nonhalting,CriticalCarrier.trap_conjecture,
    fun _ _ _ _ lengths => tiling_cases lengths⟩

end PisotSpec.ATGConclusions
