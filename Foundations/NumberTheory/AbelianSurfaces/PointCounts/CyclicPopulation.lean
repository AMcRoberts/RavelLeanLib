import Foundations.NumberTheory.AbelianSurfaces.PointCounts.CyclicCusp
import Foundations.NumberTheory.AbelianSurfaces.PointCounts.HeckePairSurvival

namespace Foundations.NumberTheory.AbelianSurfaces.CyclicCut
open LocalHecke Matrix PointCounts.GlobalGLn PointCounts.GLOrbitTransport
open PointCounts.GlobalGLn.Challenge ATG.Phase Scalar.Places
open NumberField RamanujanBound.Statement MeasureTheory Foundations.Logic.Survival
open scoped Classical NumberField.AdeleRing
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

variable {n N : ℕ} [NeZero n] (v : Fin N ↪ LocalHecke.Prime)
local notation "G" => GL (Fin n) 𝔸[ℚ]
def population (i : Fin N) := chart (v i) (n:=n)
local notation "F" => population (n:=n) v

theorem no_cusp_loss : cuspKernel F = ⊥ := by
  rw [cuspKernel,Submodule.span_eq_bot]
  rintro _ ⟨c,rfl⟩
  funext i
  exact @cuspidal (v i) n _ c.meas c.borel c.μ c.haar c.k c.lo c.hi c.g

theorem separate (hn : 1 < n) (i : Fin N) :
    ∃ g : G, ∃ s : ℂ, s ≠ 0 ∧ adelicEv F g - adelicEv F 1 = s • Pi.single i 1 := by
  obtain ⟨_,y,Y,e,nz,_⟩ := local_move (v i) (1 : LocalGL (v i) n) 1 Nat.one_pos hn
  have mem : y.val ∈ maximalCompact n (v i) := ⟨integral (v i) y,Units.ext rfl⟩
  refine ⟨matrixAt (v i) y.val, sign (v i) Y - 1,sub_ne_zero.mpr nz,?_⟩
  funext j
  change form (v j) (matrixAt (v i) y.val) - form (v j) (1 : G) = _
  rw [form_one,Pi.smul_apply]
  by_cases h : i = j
  · subst j
    have eq := form_right (v i) 1 y Y e
    rw [one_mul,form_one,one_mul] at eq
    rw [eq,Pi.single_eq_same,smul_eq_mul,mul_one]
  have eq := (form_laws (v j) (n:=n)).2.2.2.2 (v i) (v.injective.ne h) y.val mem 1
  rw [one_mul,form_one] at eq
  rw [eq,sub_self,Pi.single_eq_of_ne (Ne.symm h),smul_zero]

theorem full_space (hn : 1 < n) : EvSpace F = ⊤ := by
  apply top_unique
  intro x _
  have basis (i : Fin N) : Pi.single i (1:ℂ) ∈ EvSpace F := by
    obtain ⟨g,s,nz,eq⟩ := separate v hn i
    have ev (a : G) : adelicEv F a ∈ EvSpace F := Submodule.subset_span ⟨a,rfl⟩
    have d := (EvSpace F).sub_mem (ev g) (ev 1)
    rw [eq] at d
    simpa only [inv_smul_smul₀ nz] using (EvSpace F).smul_mem s⁻¹ d
  have eq : x = ∑ i, x i • Pi.single i (1:ℂ) := by
    funext j
    rw [Finset.sum_apply,Finset.sum_eq_single j]
    · rw [Pi.smul_apply,Pi.single_eq_same,smul_eq_mul,mul_one]
    · intro i _ h
      rw [Pi.smul_apply,Pi.single_eq_of_ne (Ne.symm h),smul_zero]
    · simp
  rw [eq]
  exact (EvSpace F).sum_mem fun i _ => (EvSpace F).smul_mem _ (basis i)

theorem rank_after_cusp (hn : 1 < n) :
    Module.finrank ℂ (afterCusp F) = N := by
  have inj : Function.Injective (cuspKernel F).mkQ := by
    rw [← LinearMap.ker_eq_bot,Submodule.ker_mkQ,no_cusp_loss]
  rw [afterCusp,← (Submodule.equivMapOfInjective _ inj (EvSpace F)).finrank_eq,
    full_space v hn,finrank_top,Module.finrank_fin_fun]

/-- The two arguments stay distinct after every proper cut, including
when the increasing list of cuts has reached its final value. -/
abbrev CutPairs (m : ℕ) := {p : Fin N × Fin N //
  Pi.single p.1 (1:ℂ) - Pi.single p.2 (1:ℂ) ∉ parabolicKernelUp F m}

def restrictPair (m : ℕ) (p : CutPairs (n:=n) v (m+1)) : CutPairs (n:=n) v m :=
  ⟨p.val,fun e => p.property (parabolicKernelUp_mono F (Nat.le_succ m) e)⟩

theorem cut_survival :
    CompleteSurvival.{0,0} (L:=CutPairs (n:=n) v) (restrictPair v) ∧
    ∀ i j : Fin N, i ≠ j → ∃! b : Thread (L:=CutPairs (n:=n) v) (restrictPair v),
      ∀ m, (b.val m).val = (i,j) := by
  have cs := (complete_survival.{0,0} (L:=CutPairs (n:=n) v) (restrictPair v)).1
  refine ⟨cs,fun i j ne => ?_⟩
  let L (m : ℕ) := {p : CutPairs (n:=n) v m // p.val = (i,j)}
  let f (m : ℕ) (p : L (m+1)) : L m := ⟨restrictPair v m p.val,p.property⟩
  have levels (m : ℕ) : Nonempty (L m) := by
    refine ⟨⟨⟨(i,j),?_⟩,rfl⟩⟩
    intro h
    have top := parabolicKernelUp_mono F (Nat.le_max_left m (n-1)) h
    rw [parabolicKernelUp_top F _ (Nat.le_max_right _ _),no_cusp_loss,
      Submodule.mem_bot,sub_eq_zero] at top
    have bad := congrFun top i
    change (Pi.single i (1:ℂ) : Fin N → ℂ) i = (Pi.single j (1:ℂ) : Fin N → ℂ) i at bad
    rw [Pi.single_eq_same,Pi.single_eq_of_ne ne] at bad
    exact one_ne_zero bad
  obtain ⟨b⟩ := (complete_survival.{0,0} (L:=L) f).1.existence.mpr levels
  refine ⟨⟨fun m => (b.val m).val,fun m => congrArg Subtype.val (b.property m)⟩,
    fun m => (b.val m).property,fun a ha => ?_⟩
  apply Subtype.ext
  exact funext fun m => Subtype.ext ((ha m).trans (b.val m).property.symm)

#print axioms rank_after_cusp
#print axioms cut_survival
end
end Foundations.NumberTheory.AbelianSurfaces.CyclicCut
