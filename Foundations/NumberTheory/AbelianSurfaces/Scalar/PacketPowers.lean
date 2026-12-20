/- Ravel Project, various models
Complete polynomial agreement propagates through every power. Therefore
a split packet discrepancy would omit an entire cyclic generator test
in a finite quotient, even allowing different conjugators at every prime. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.SurfacePackets
import Foundations.NumberTheory.AbelianSurfaces.Scalar.PowerSamples
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Spin
open Matrix Betti
noncomputable section
variable {G K S : Type} [Group G] [Field K]

theorem reindex_tr (e : Index ≃ Fin 4) (M : Four K) :
    (reindexRingEquiv K e M).trace = M.trace := by
  exact Equiv.sum_comp e.symm (fun i => M i i)

theorem powers_four (X Y : Four K) (eq : X.charpoly = Y.charpoly) (m : ℕ) :
    (X^m).trace = (Y^m).trace := by
  let e : Index ≃ Fin 4 := Fintype.equivFinOfCardEq (by simp [Index])
  have c : (reindexRingEquiv K e X).charpoly = (reindexRingEquiv K e Y).charpoly := by
    rw [coe_reindexRingEquiv,charpoly_reindex,charpoly_reindex,eq]
  rw [← reindex_tr e,← reindex_tr e (Y^m),map_pow,map_pow]
  exact PowerTrace.powers (by decide) c m

variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [TotallyDisconnectedSpace G]

def Omitted (f : S → G) : Prop :=
  ∃ (N : OpenNormalSubgroup G) (x : G ⧸ N.toSubgroup),
    Finite (G ⧸ N.toSubgroup) ∧ ∀ s m,
      ¬IsConj ((QuotientGroup.mk (f s) : G ⧸ N.toSubgroup) ^ (m:ℕ)) x

theorem omit_of_open (f : S → G) (U : Set G) (ne : U.Nonempty) (op : IsOpen U)
    (miss : ∀ s (m : ℕ) (g : G), g * f s ^ m * g⁻¹ ∉ U) : Omitted f := by
  obtain ⟨x,hx⟩ := ne
  obtain ⟨N,hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (op.preimage (continuous_const.mul continuous_id : Continuous (fun y => x*y)))
    (by show x*1 ∈ U; rwa [mul_one])
  let q := QuotientGroup.mk' N.toSubgroup
  refine ⟨N,q x,Subgroup.quotient_finite_of_isOpen _ N.isOpen,?_⟩
  intro s m conj
  obtain ⟨u,e⟩ := isConj_iff.mp conj
  obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective u
  have eq : q x = q (g * f s ^ m * g⁻¹) := by rw [map_mul,map_mul,map_inv,map_pow]; exact e.symm
  have h : x * (x⁻¹ * (g * f s ^ m * g⁻¹)) ∈ U := hN (QuotientGroup.eq.mp eq)
  rw [mul_inv_cancel_left] at h
  exact miss s m g h

theorem omitted_of_polynomials [TopologicalSpace K] [IsTopologicalRing K] [T2Space K]
    (f : S → G) (ρ σ : G →* Four K) (c : Continuous ρ) (d : Continuous σ)
    (eq : ∀ s, (ρ (f s)).charpoly = (σ (f s)).charpoly)
    (diff : ∃ g, (ρ g).trace ≠ (σ g).trace) : Omitted f := by
  apply omit_of_open f {g | (ρ g).trace ≠ (σ g).trace} diff
    (isClosed_eq c.matrix_trace d.matrix_trace).isOpen_compl
  intro s m g
  change ¬ (ρ _).trace ≠ (σ _).trace
  apply not_not.mpr
  rw [map_mul,trace_mul_comm,← map_mul,inv_mul_cancel_left,
      map_mul σ,trace_mul_comm (σ _),← map_mul,inv_mul_cancel_left,map_pow,map_pow]
  exact powers_four _ _ (eq s) m
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Spin
