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

variable (one_le : 1 ≤ β) (finite : {o : Overlap n | σ.RealOverlap β ℓ o}.Finite) (lengths : σ.LengthVec β ℓ)

end Pisot

section Budget

open PisotSpec.SourceMassBudget PisotSpec.SourceMassBudget.Native

end Budget

end Foundations.Substitutions.Model.PisotAbsorption
