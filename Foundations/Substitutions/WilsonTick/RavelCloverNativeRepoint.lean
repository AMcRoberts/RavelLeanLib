import Foundations.Substitutions.WilsonTick.RavelCloverNativeWholeSource

/-! # Repointing the entire source family before passing to a limit

The shift is common to the two words and has zero time component. It may
depend on both grid parameters. In particular we do not identify distinct
Wilson measures. The normalized statement includes divergent diagonal rows.
-/
namespace Foundations.Substitutions.WilsonTick.CloverNative.Assembly
open MeasureTheory Filter Topology YangMills Set
open CloverSplit (nested nested_mesh nested_volume)
open Bands.Wordwise
open scoped InnerProductSpace
noncomputable section
variable {g : GaugeGroup} {slope : ℝ} {m o : ℕ → ℕ} {hm : StrictMono m}
  {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ} {ρ : Measure ℝ}

namespace Repoint

structure Origin (g : GaugeGroup) (slope : ℝ) where
  site : ∀ N p, Site (ravelLattice g slope N p)
  spatial : ∀ N p, site N p timeAxis = 0

def shift (b : Origin g slope) (T : History.Track g slope) : History.Track g slope :=
  ⟨T.arity,T.time,fun N p i => T.space N p i + b.site N p⟩

theorem sites (b : Origin g slope) (T : History.Track g slope) (N p : ℕ) :
    (shift b T).sites N p = (fun i => T.sites N p i + b.site N p) := by
  funext i a
  change Function.update (T.space N p i + b.site N p) timeAxis
    (oddAddress N (T.time i).val : ZMod (ravelLattice g slope N p).val) a =
      (T.sites N p i + b.site N p) a
  unfold History.Track.sites
  by_cases eq : a = timeAxis
  · subst a
    simp only [Pi.add_apply,Function.update_self,b.spatial,add_zero]
  simp only [Pi.add_apply,Function.update_of_ne eq]

theorem reflect {l : ℕ+} (x y : Site l) (h : y timeAxis = 0) :
    reflSite (x+y) = reflSite x + y := by
  funext a
  by_cases eq : a = timeAxis
  · subst a
    rw [reflSite_time,Pi.add_apply,Pi.add_apply,reflSite_time,h,add_zero,add_zero]
  rw [reflSite_space _ eq,Pi.add_apply,Pi.add_apply,reflSite_space _ eq]

def cross (T U : History.Track g slope) (N p : ℕ) :=
  moment g slope N p (join (advance (T.sites N p) 1) (U.sites N p))

theorem cross_shift (hs : 0 < slope) (b : Origin g slope)
    (T U : History.Track g slope) (N p : ℕ) :
    cross (shift b T) (shift b U) N p = cross T U N p := by
  have h : join (advance ((shift b T).sites N p) 1) ((shift b U).sites N p) =
      (fun i => join (advance (T.sites N p) 1) (U.sites N p) i + b.site N p) := by
    rw [sites,sites]
    change join (advance (fun i => T.sites N p i + b.site N p) 1)
      (fun i => U.sites N p i + b.site N p) = _
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [join,Fin.append_left,advance]
      abel
    simp only [join,Fin.append_right,reflect _ _ (b.spatial N p)]
  unfold cross
  rw [h]
  exact moment_translate hs N p _ _ _

/- The encoding and the group of origin changes are arbitrary. -/
variable {Γ : Type} [AddGroup Γ]
structure Charts (g : GaugeGroup) (slope : ℝ) (Γ : Type) [AddGroup Γ] where
  index : ℕ ≃ Γ × ℕ
  frame : Γ → Origin g slope
  add : ∀ a b N p, (frame (a+b)).site N p = (frame a).site N p + (frame b).site N p

variable (D : Charts g slope Γ) (T : History.Family g slope)

def orbit : History.Family g slope :=
  fun i => shift (D.frame (D.index i).1) (T (D.index i).2)

def rebase (a : Γ) (i : ℕ) := D.index.symm ((D.index i).1+a,(D.index i).2)

theorem rebase_zero (i) : rebase D 0 i = i := by simp [rebase]
theorem rebase_add (a b : Γ) (i) :
    rebase D b (rebase D a i) = rebase D (a+b) i := by simp [rebase,add_assoc]

theorem orbit_rebase (a : Γ) (i : ℕ) :
    orbit D T (rebase D a i) = shift (D.frame a) (orbit D T i) := by
  unfold orbit rebase
  rw [Equiv.apply_symm_apply]
  simp only [shift,D.add,add_assoc]

theorem word_invariant (hs : 0 < slope) (N p i j : ℕ) (a : Γ) :
    History.readWord (orbit D T) N p (rebase D a i) (rebase D a j) =
      History.readWord (orbit D T) N p i j := by
  change cross _ _ _ _ = cross _ _ _ _
  rw [orbit_rebase,orbit_rebase,cross_shift hs]

theorem normalized_invariant (hs : 0 < slope) (N p i j : ℕ) (a : Γ) :
    History.normWord (orbit D T) N p (rebase D a i) (rebase D a j) =
      History.normWord (orbit D T) N p i j := by
  simp only [History.normWord,word_invariant D T hs]

def slot (i : ℕ) := 2*(2*i+1)+1

def kernel (ν : History.Law) (i j : ℕ) :=
  ∫ x, History.unitRead (slot i+1) x * History.unitRead (slot j+1) x ∂(ν : Measure History.Cube)

variable {S : Row g slope m o hm F} {W : Recut.Tables}
  {row base : ℕ → History.Law} {rows : Bands.Rows}
  (C : Record (orbit D T) W S row base rows)

theorem kernel_limit (i j : ℕ) :
    Tendsto (fun a : ℕ × ℕ => History.normWord (orbit D T) (m a.2) (o a.1) i j)
      nested (𝓝 (kernel C.law i j : ℂ)) := by
  have h := C.built.normalized (slot i) (slot j)
  simp only [History.normWord,slot,occurrence] at h
  exact h

theorem kernel_invariant (hs : 0 < slope) (a : Γ) (i j : ℕ) :
    kernel C.law (rebase D a i) (rebase D a j) = kernel C.law i j := by
  apply Complex.ofReal_injective
  exact tendsto_nhds_unique (kernel_limit D T C _ _) ((kernel_limit D T C i j).congr
    fun _ => (normalized_invariant D T hs _ _ i j a).symm)

def margin (ν : History.Law) (i : ℕ) :=
  History.slack ν (slot i+1) / History.budget (slot i+1)

theorem margin_eq (ν : History.Law) (i : ℕ) : margin ν i = 1 - kernel ν i i := by
  rw [margin,kernel,← History.norm_eq,← sq,Real.sq_sqrt (History.budget_pos _).le,
    History.slack,sub_div,div_self (History.budget_pos _).ne']

theorem margin_invariant (hs : 0 < slope) (a : Γ) (i : ℕ) :
    margin C.law (rebase D a i) = margin C.law i := by
  rw [margin_eq,margin_eq,kernel_invariant D T C hs]

theorem slack_invariant (hs : 0 < slope) (a : Γ) (i : ℕ) :
    0 < History.slack C.law (slot (rebase D a i)+1) ↔
    0 < History.slack C.law (slot i+1) := by
  have h := margin_invariant D T C hs a i
  unfold margin at h
  rw [← div_pos_iff_of_pos_right (History.budget_pos (slot (rebase D a i)+1)),h,
    div_pos_iff_of_pos_right (History.budget_pos _)]

theorem decode_invariant (hs : 0 < slope) (a : Γ) (i j : ℕ) :
    History.decode C.law (slot (rebase D a i)+1) (slot (rebase D a j)+1) =
    History.decode C.law (slot i+1) (slot j+1) := by
  have f (n k) : History.decode C.law (slot n+1) (slot k+1) =
      kernel C.law n k / (Real.sqrt (margin C.law n)*Real.sqrt (margin C.law k)) := by
    rw [kernel,← History.norm_eq,History.decode,margin,margin,
      Real.sqrt_div' _ (History.budget_pos _).le,Real.sqrt_div' _ (History.budget_pos _).le,
      div_mul_div_comm,div_div_div_cancel_right₀]
    exact mul_ne_zero (Real.sqrt_pos.mpr (History.budget_pos _)).ne'
      (Real.sqrt_pos.mpr (History.budget_pos _)).ne'
  rw [f,f,kernel_invariant D T C hs,margin_invariant D T C hs,margin_invariant D T C hs]

theorem physical_invariant (hs : 0 < slope) (a : Γ) (i j : ℕ) :
    let Q := fun u v => (∫ x, History.ratio C.law u x * History.ratio C.law v x
      ∂(C.physical : Measure History.Cube)) + History.boundary C.law u v
    Q (slot (rebase D a i)+1) (slot (rebase D a j)+1) = Q (slot i+1) (slot j+1) := by
  intro Q
  exact (C.built.split _ _).symm.trans ((decode_invariant D T C hs a i j).trans (C.built.split _ _))

end Repoint
end
end Foundations.Substitutions.WilsonTick.CloverNative.Assembly

#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Repoint.physical_invariant

