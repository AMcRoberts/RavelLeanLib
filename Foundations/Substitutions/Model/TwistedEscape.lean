import Foundations.Substitutions.Model.FiniteEscapeGap

/-! Indexed complex phases cannot create a zero mode in a uniformly escaping
neutral packet. This does not yet assert the sharper diamagnetic energy
comparison or characterize flat closed classes. -/
namespace Foundations.Substitutions.Model

open Foundations.Substitutions.Dynamics.SurvivalMass

variable {Node Act Edge : Type*} [Fintype Node] [Nonempty Node] [Fintype Edge]

def twistedTransfer (K : Kernel Node Act Edge) (phase : Node → Act → Edge → ℂ)
    (a : Act) (f : Node → ℂ) (s : Node) : ℂ :=
  ∑ e, (K.weight s a e:ℂ)*phase s a e*f (K.target s a e)

theorem twisted_norm_domination (K : Kernel Node Act Edge)
    (phase : Node → Act → Edge → ℂ) (a : Act)
    (phaseBound : ∀ s e, ‖phase s a e‖ ≤ 1) (f : Node → ℂ) (s : Node) :
    ‖twistedTransfer K phase a f s‖ ≤ K.transfer a (fun t => ‖f t‖) s := by
  calc
    _ ≤ ∑ e, ‖(K.weight s a e:ℂ)*phase s a e*f (K.target s a e)‖ := norm_sum_le _ _
    _ ≤ ∑ e, K.weight s a e*‖f (K.target s a e)‖ := by
      apply Finset.sum_le_sum
      intro e _
      simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (K.nonneg s a e)]
      have phaseTerm := mul_le_mul_of_nonneg_left (phaseBound s e) (K.nonneg s a e)
      simpa only [mul_one] using mul_le_mul_of_nonneg_right phaseTerm (norm_nonneg _)
    _ = _ := rfl

/-- Uniform finite escape rules out every complex fixed vector for every
phase sector of modulus at most one, with all occurrence multiplicities. -/
theorem twisted_fixed_zero_of_block_escape (K : Kernel Node Act Edge)
    (phase : Node → Act → Edge → ℂ) (a : Act)
    (phaseBound : ∀ s e, ‖phase s a e‖ ≤ 1) (h : ℕ) (q : ℝ) (strict : q < 1)
    (escape : ∀ s, K.survival a h s ≤ q)
    (f : Node → ℂ) (fixed : twistedTransfer K phase a f=f) : f=0 := by
  classical
  obtain ⟨s,_,largest⟩ := Finset.exists_max_image Finset.univ (fun t => ‖f t‖) Finset.univ_nonempty
  have subsolution (t : Node) : ‖f t‖ ≤ K.transfer a (fun u => ‖f u‖) t := by
    have bound := twisted_norm_domination K phase a phaseBound f t
    rw [fixed] at bound
    exact bound
  have iterateLower (n : ℕ) : ∀ t, ‖f t‖ ≤ ((K.transfer a)^[n]) (fun u => ‖f u‖) t := by
    induction n with
    | zero => intro t; exact le_rfl
    | succ n inductionHypothesis =>
        intro t
        rw [Function.iterate_succ_apply']
        exact (subsolution t).trans (K.transfer_mono a inductionHypothesis t)
  have upper := K.transfer_iterate_le_survival a h ‖f s‖ (fun u => ‖f u‖)
    (fun t => largest t (Finset.mem_univ t)) s
  have loss := mul_le_mul_of_nonneg_left (escape s) (norm_nonneg (f s))
  have lower := iterateLower h s
  have maximumZero : ‖f s‖=0 := by
    have nonnegative := norm_nonneg (f s)
    exact le_antisymm (le_of_mul_le_mul_left (by linear_combination lower + upper + loss : (1 - q) * ‖f s‖ ≤ (1 - q) * 0) (sub_pos.mpr strict)) nonnegative
  funext t
  apply norm_eq_zero.mp
  exact le_antisymm (by simpa only [maximumZero] using largest t (Finset.mem_univ t)) (norm_nonneg _)

theorem twisted_fixed_zero_of_reachable (K : Kernel Node Act Edge)
    (phase : Node → Act → Edge → ℂ) (a : Act)
    (phaseBound : ∀ s e, ‖phase s a e‖ ≤ 1)
    (reachable : ∀ s, ReachesAbsorption K a s)
    (f : Node → ℂ) (fixed : twistedTransfer K phase a f=f) : f=0 := by
  obtain ⟨h,q,_,strict,escape⟩ := reachable_gives_uniform_block K a reachable
  exact twisted_fixed_zero_of_block_escape K phase a phaseBound h q strict escape f fixed

def twistedLinearTransfer (K : Kernel Node Act Edge)
    (phase : Node → Act → Edge → ℂ) (a : Act) : Module.End ℂ (Node → ℂ) where
  toFun := twistedTransfer K phase a
  map_add' f g := by
    funext s
    simp [twistedTransfer,mul_add,Finset.sum_add_distrib]
  map_smul' c f := by
    funext s
    simp only [twistedTransfer,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _
    simp only [RingHom.id_apply]
    ring

/-- Every licensed character twist has an invertible boundary when the
complete neutral graph reaches coincidence. This alone is not the sharper
inequality between the two least singular energies. -/
theorem twisted_boundary_invertible_of_reachable (K : Kernel Node Act Edge)
    (phase : Node → Act → Edge → ℂ) (a : Act)
    (phaseBound : ∀ s e, ‖phase s a e‖ ≤ 1)
    (reachable : ∀ s, ReachesAbsorption K a s) :
    Function.Bijective ((1 : Module.End ℂ (Node → ℂ))-twistedLinearTransfer K phase a) := by
  have injective : Function.Injective
      ((1 : Module.End ℂ (Node → ℂ))-twistedLinearTransfer K phase a) := by
    apply LinearMap.ker_eq_bot.mp
    ext f
    simp only [LinearMap.mem_ker,Submodule.mem_bot]
    constructor
    · intro zero
      have fixed : twistedTransfer K phase a f=f := by
        have hzero : f-twistedTransfer K phase a f=0 := zero
        exact (sub_eq_zero.mp hzero).symm
      exact twisted_fixed_zero_of_reachable K phase a phaseBound reachable f fixed
    · intro zero
      subst f
      exact map_zero _
  exact ⟨injective,(LinearMap.injective_iff_surjective).mp injective⟩

/-- Thus a nonzero twisted zero mode requires a genuine closed NC class,
not merely a recurrent cycle in a graph with coincidence exits. -/
theorem twisted_zero_implies_closed_class (K : Kernel Node Act Edge)
    (phase : Node → Act → Edge → ℂ) (a : Act)
    (phaseBound : ∀ s e, ‖phase s a e‖ ≤ 1)
    (f : Node → ℂ) (nonzero : f≠0) (fixed : twistedTransfer K phase a f=f) :
    HasClosedClass K a := by
  apply (closed_class_iff_not_all_reachable K a).mpr
  intro reachable
  exact nonzero (twisted_fixed_zero_of_reachable K phase a phaseBound reachable f fixed)

end Foundations.Substitutions.Model
