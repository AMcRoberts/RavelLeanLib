import Foundations.Substitutions.Model.PisotMassGap
import Foundations.Substitutions.Model.SourcePacket
import Foundations.Substitutions.Model.TwistedClosedClass
import Foundations.Substitutions.Model.ShortReturnReduction

/-! The native statements equivalent to coincidence access, for irreducible Pisot substitutions. -/

namespace Foundations.Substitutions.Model.PisotAbsorption

open PisotSpec PisotSpec.Subst PisotMassGap Filter Topology
open Foundations.Substitutions.Dynamics.SurvivalMass

variable {n : ℕ} {σ : Subst n} {β : ℝ} {ℓ : Fin n → ℝ}

section General

variable {Label V : Type*} [DecidableEq Label] [Fintype V] [DecidableEq V] (C : CompletePacket Label V ℝ)
  (paths : ∀ i : C.NC, C.ReachesCoincidence i)
include paths

theorem no_closed_kernel : ¬ HasClosedClass C.ncKernel () := by
  intro closed
  have keep := closed
  obtain ⟨S,⟨i,_⟩,_⟩ := closed
  have : Nonempty C.NC := ⟨i⟩
  exact (closed_class_iff_not_all_reachable C.ncKernel ()).mp keep
    fun i => C.reachesCoincidence_reachesAbsorption i (paths i)

theorem no_reaches_trap (ω : C.NC) : ¬ SourceMassBudget.Packet.ReachesTrap C ω := by
  rintro ⟨T,rows,t,ht,_⟩
  refine no_closed_kernel C paths ⟨T,⟨t,ht⟩,fun s hs => ⟨(rows s hs).1,fun j hj => (rows s hs).2 j hj⟩⟩

theorem verdict_zero : SourceMassBudget.verdict C.ncKernel = 0 :=
  if_neg (no_closed_kernel C paths)

theorem surviving_tendsto_zero : Tendsto (SourceMassBudget.surviving C.ncKernel) atTop (𝓝 0) := by
  rw [← verdict_zero C paths]
  exact SourceMassBudget.surviving_tendsto C.ncKernel

/-- No phase factors of size at most one produce a nonzero fixed vector. -/
theorem no_twisted_fixed (phase : C.NC → Unit → C.NC → ℂ) (bound : ∀ s e, ‖phase s () e‖ ≤ 1) (f : C.NC → ℂ)
    (fixed : twistedTransfer C.ncKernel phase () f = f) : f = 0 := by
  by_contra nonzero
  have : Nonempty C.NC := ⟨(Function.ne_iff.mp nonzero).choose⟩
  obtain ⟨S,ne,closed,_⟩ := (twisted_zero_iff_flat_closed_class C.ncKernel phase () bound).mp ⟨f,nonzero,fixed⟩
  exact no_closed_kernel C paths ⟨S,ne,closed⟩

end General

section Pisot

variable (pisot : IsPisotPoly σ.mat.charpoly β) (det : σ.mat.det ≠ 0) (lengths : σ.LengthVec β ℓ)

/-- The native forms of the theorem, for the packet of all realized overlaps. -/
theorem packet_consequences : letI := nodeFintype pisot det lengths; letI := Classical.decEq (Node σ β ℓ)
    let C := packet pisot det lengths
    ¬ C.HasClosedNCClass ∧ ¬ HasClosedClass C.ncKernel () ∧ (∀ ω, ¬ SourceMassBudget.Packet.ReachesTrap C ω) ∧
      Tendsto (SourceMassBudget.surviving C.ncKernel) atTop (𝓝 0) ∧
      (∀ [Nonempty C.NC], C.neutralH.PosDef ∧ C.ncCountMatrix.charpoly.eval C.system.beta ≠ 0 ∧
        Function.Bijective ((1 : Module.End ℝ (C.NC → ℝ)) - kernelLinearTransfer C.ncKernel ())) := by
  letI := nodeFintype pisot det lengths
  letI := Classical.decEq (Node σ β ℓ)
  intro C
  have paths : ∀ i : C.NC, C.ReachesCoincidence i := access pisot det lengths
  refine ⟨fun h => C.closed_nc_iff_not_all_reach.mp h paths,no_closed_kernel C paths,no_reaches_trap C paths,
    surviving_tendsto_zero C paths,fun {_} => ⟨C.neutral_posDef_of_all_reach paths,
      C.neutral_charpoly_nonzero_iff_all_reach.mpr paths,
      (boundary_bijective_iff_no_closed_class C.ncKernel ()).mpr (no_closed_kernel C paths)⟩⟩

end Pisot

section Budget

open PisotSpec.SourceMassBudget PisotSpec.SourceMassBudget.Native

/-- With realized seeds, the source kernel of any finite complete carrier has no closed class: all mass escapes. -/
theorem source_budget (hσ : σ.IrredPisot) (pisot : IsPisotPoly σ.mat.charpoly β) (lengths : σ.LengthVec β ℓ)
    (D : Finset (Overlap n)) (closed : ∀ o ∈ D, ∀ t, σ.IsChild β ℓ o t → t ∈ D) (seed : Overlap n → Prop)
    (real : ∀ o, seed o → σ.RealOverlap β ℓ o) (covered : ∀ o, seed o → o ∈ proper ℓ D) :
    let K := Packet.kernel (Native.packet σ β ℓ pisot.2.1 lengths D closed) (seedSet ℓ D seed)
    ¬ HasClosedClass K () ∧ verdict K = 0 ∧ Tendsto (surviving K) atTop (𝓝 0) := by
  intro K
  have no : ¬ HasClosedClass K () := by
    intro h
    obtain ⟨T,ok,cl,v,hv,s,hs,path⟩ := (packet_owns_iff σ β ℓ pisot.2.1 lengths D closed seed covered).mp
      ((Packet.kernel_closed_iff_owns _ _).mp h)
    have actual : ∀ w, Relation.ReflTransGen (σ.IsChild β ℓ) s w → σ.RealOverlap β ℓ w := by
      intro w path
      induction path with
      | refl => exact real s hs
      | tail _ step ih => exact realOverlap_child_realized σ β (zero_lt_one.trans pisot.2.1) ℓ lengths ih step
    exact Resolution.pisot_conjecture n σ hσ ⟨β,ℓ,pisot,lengths,T,⟨v,hv,actual v path⟩,ok,cl⟩
  have zero : verdict K = 0 := if_neg no
  exact ⟨no,zero,zero ▸ surviving_tendsto K⟩

end Budget

end Foundations.Substitutions.Model.PisotAbsorption
