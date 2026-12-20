/- Ravel Project, various models
The full integral Tate action, inserted into finite adelic GL4. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.IntegralInsertion
import Foundations.NumberTheory.AbelianSurfaces.Scalar.BettiTower
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Deck
open CategoryTheory AlgebraicGeometry Matrix Betti Surface Topology Filter
open scoped CategoryTheory.MonObj Classical
noncomputable section

variable (A : Variety) [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
    {p : ℕ} [Fact p.Prime] (b : Module.Basis Index ℤ_[p] (Integral A p))

def act : Galois →* FiniteGL :=
  ((insertHom p).comp (integralDual b (action A))).toHomUnits

theorem act_local (g : Galois) :
    (act A b g).val.map (ev (here p)) = (integralDual b (action A) g).map (scalar p) :=
  at_prime _

theorem act_away (g : Galois) (w : Place) (h : w ≠ here p) :
    (act A b g).val.map (ev w) = 1 := away _ w h

theorem act_commute (g : Galois) (t : FiniteGL) (h : t.val.map (ev (here p)) = 1) :
    act A b g * t = t * act A b g := Units.ext (commute_away _ _ h)

theorem act_cont : Continuous (act A b) := by
  have c := insert_cont.comp (continuous_integral A b)
  refine Units.continuous_iff.mpr ⟨c,?_⟩
  simp_rw [← map_inv]
  exact c.comp continuous_inv

theorem act_eq_iff (g h : Galois) :
    act A b g = act A b h ↔ ∀ n, mark A b n g = mark A b n h := by
  constructor
  · intro e n
    have t := insert_injective (p := p) (a₁ := integralDual b (action A) g)
      (a₂ := integralDual b (action A) h) (congrArg Units.val e)
    rw [mark_faithful,congruence_iff,dualAt,dualAt,t]
  · intro e
    have t : integralDual b (action A) g = integralDual b (action A) h := by
      ext i j
      apply PadicInt.ext_of_toZModPow.mp
      intro n
      exact congrArg (fun M => M i j) ((congruence_iff A b n g h).mp
        ((mark_faithful A b n g h).mp (e n)))
    exact Units.ext (congrArg insert t)

theorem down_trivial (n : ℕ) (g : Galois) (h : stageAction A b (n+1) g = 1) :
    stageAction A b n g = 1 := by
  apply Equiv.ext
  intro y
  obtain ⟨z,rfl⟩ := onto_down A b n y
  rw [← equivariant_down,h]
  rfl

attribute [local instance] Surface.absoluteGalois

theorem stage_in_set (K : Set FiniteGL) (op : IsOpen K) (one : 1 ∈ K) :
    ∃ n, ∀ g : Galois, stageAction A b n g = 1 → act A b g ∈ K := by
  by_contra! none
  let S (n : ℕ) := {g : Galois | stageAction A b n g = 1 ∧ act A b g ∉ K}
  have closed (n) : IsClosed (S n) := by
    have cs : IsClosed {g | stageAction A b n g = 1} := by
      rw [← isOpen_compl_iff,isOpen_iff_mem_nhds]
      intro g hg
      filter_upwards [local_snapshot A b n g] with h he
      have hh : stageAction A b n h = stageAction A b n g :=
        (mark_faithful A b n h g).mp (Subtype.ext he)
      exact fun z => hg (hh.symm.trans z)
    exact cs.inter (op.preimage (act_cont A b)).isClosed_compl
  obtain ⟨g,hg⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed S
    (fun n _ h => ⟨down_trivial A b n _ h.1,h.2⟩) none (closed 0).isCompact closed
  have eq : act A b g = act A b 1 := (act_eq_iff A b g 1).mpr fun n =>
    (mark_faithful A b n _ _).mpr ((Set.mem_iInter.mp hg n).1.trans (map_one _).symm)
  rw [map_one] at eq
  exact (Set.mem_iInter.mp hg 0).2 (eq.symm ▸ one)

theorem stage_in_open (K : Subgroup FiniteGL) (op : IsOpen (K : Set FiniteGL)) :
    ∃ n, ∀ g : Galois, stageAction A b n g = 1 → act A b g ∈ K :=
  stage_in_set A b K op K.one_mem
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Deck
