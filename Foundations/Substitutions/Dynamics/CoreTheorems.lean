import Foundations.Substitutions.Dynamics.IntrinsicScale
import Foundations.Substitutions.Dynamics.SingularTiling
import Foundations.Substitutions.Dynamics.LevelCarrier

/-! # The core theorems

The substitution theorem, the tiling flow and the linear carrier principle, with no Pisot,
irreducibility, determinant, primitivity, finiteness or trap hypothesis. The `PisotSpec` names of
the underlying modules are historical: no statement here assumes Pisot. The original Pisot form of
the carrier principle is part of the ATG statement `atg_main`. The level-wise carrier principle
holds on every refinement tree with changing populations, with no common incidence matrix,
constant population, unrestricted directives or common expansion factor. -/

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
