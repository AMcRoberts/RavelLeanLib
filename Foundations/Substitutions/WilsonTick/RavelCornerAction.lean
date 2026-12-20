import Foundations.Substitutions.WilsonTick.RavelTraceAlternative
import Foundations.Substitutions.WilsonTick.RavelTraceRemainder

/-! # Corner actions on the same Wilson plaquettes

Each corner is a choice of signs of the four coordinate axes. Reflection
of one axis switches precisely the plaquette positions containing it.
-/
namespace Foundations.Substitutions.WilsonTick
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {l : ℕ+} {h : ℕ}

abbrev AxisBits := Axis → Bool

def cornerBase (x : Site l) (d : Directions) (b : AxisBits) : Site l :=
  fun i => x i - if (i = d.val.1 ∨ i = d.val.2) ∧ b i = true then 1 else 0

def cornerAction (x : Site l) (b : AxisBits) (U : Configuration g l) :=
  ∑ d, plaqEnergy (cornerBase x d b) d U

def turnBit (i : Axis) (b : AxisBits) : AxisBits := Function.update b i (!b i)

def turnSite (i : Axis) (x : Site l) := Function.update x i (-x i)

def turnConf (i : Axis) (U : Configuration g l) :=
  let σ := Equiv.swap timeAxis i
  permuteConf σ (reflConf (permuteConf σ U))

theorem cornerAction_cont (x : Site l) (b : AxisBits) :
    Continuous (cornerAction (g := g) x b) :=
  continuous_finsetSum _ fun _ _ => plaqEnergy_continuous _ _

theorem cornerAction_shift (x z : Site l) (b : AxisBits) (U : Configuration g l) :
    cornerAction x b (shiftConf z U) = cornerAction (x+z) b U := by
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [plaqEnergy_shiftConf]
  congr 1
  funext i
  simp only [cornerBase,Pi.add_apply]
  abel

def permuteBits (σ : Equiv.Perm Axis) : Equiv.Perm AxisBits :=
  Equiv.arrowCongr σ (Equiv.refl Bool)

theorem cornerAction_permute (σ : Equiv.Perm Axis) (x : Site l) (b : AxisBits)
    (U : Configuration g l) :
    cornerAction x b (permuteConf σ U) =
      cornerAction (permuteSite σ x) (permuteBits σ b) U := by
  refine Fintype.sum_equiv (permuteDirections σ) _ _ fun d => ?_
  rw [plaqEnergy_permute]
  congr 1
  funext j
  obtain ⟨i,rfl⟩ := σ.surjective j
  have s (y : Site l) : permuteSite σ y (σ i) = y i := by
    change y (σ.symm (σ i)) = _
    rw [Equiv.symm_apply_apply]
  have t : permuteBits σ b (σ i) = b i := by
    change b (σ.symm (σ i)) = _
    rw [Equiv.symm_apply_apply]
  rw [s]
  simp only [cornerBase,s,t,permuteDirections_mem]

theorem plaq_refl_all (hl : l.val = 2*h) (hh : 2 ≤ h) (x : Site l)
    (d : Directions) (U : Configuration g l) :
    plaqEnergy x d (reflConf U) =
      plaqEnergy (reflS x - tsite l (faceStep d)) d U := by
  let y := tsite l 1
  have ty : siteTime y = 1 := siteTime_tsite (by omega)
  have q : plaqPosS h (y,d) := by
    by_cases hd : d.val.2 = timeAxis
    · exact .inr ⟨hd,by change siteTime y < h; omega⟩
    · exact .inl ⟨hd,by change 0 < siteTime y; omega,by change siteTime y < h; omega⟩
  have e (V : Configuration g l) : plaqEnergy y d (reflConf V) =
      plaqEnergy (reflS y - tsite l (faceStep d)) d V := by
    have j : reflPlaqS (y,d) = (reflS y - tsite l (faceStep d),d) := by
      by_cases hd : d.val.2 = timeAxis <;> simp [reflPlaqS,tsite,faceStep,hd]
    have a := plaqEnergyS_refl hl (by omega) (posPartS V) (mirPartS V) (planePart V) q
    rw [reconS_coords hl (by omega) V,j] at a
    rw [reflConf_eq_reconS hl (by omega)]
    exact (plaqEnergyS_pos hl (mirPartS V) (posPartS V) (planePart V) q).trans a.symm
  have v := e (shiftConf (reflS (x-y)) U)
  rw [← clock_refl_shift,plaqEnergy_shiftConf,plaqEnergy_shiftConf,
    sub_add_eq_add_sub,← clock_refl_add,add_sub_cancel] at v
  exact v

theorem cornerAction_refl (hl : l.val = 2*h) (hh : 2 ≤ h) (x : Site l)
    (b : AxisBits) (U : Configuration g l) :
    cornerAction x b (reflConf U) = cornerAction (reflS x) (turnBit timeAxis b) U := by
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [plaq_refl_all hl hh]
  congr 1
  funext i
  by_cases hi : i = timeAxis
  · subst i
    have ne := Ne.symm (directions_fst_ne d)
    by_cases hd : d.val.2 = timeAxis
    · cases hb : b timeAxis <;> simp [reflS_time,cornerBase,turnBit,faceStep,tsite,hd,hb]
    · simp [reflS_time,cornerBase,turnBit,faceStep,tsite,hd,ne,Ne.symm hd]
  · simp [reflS_space _ hi,tsite,hi,cornerBase,turnBit]

theorem cornerAction_turn (hl : l.val = 2*h) (hh : 2 ≤ h) (i : Axis) (x : Site l)
    (b : AxisBits) (U : Configuration g l) :
    cornerAction x b (turnConf i U) = cornerAction (turnSite i x) (turnBit i b) U := by
  let σ := Equiv.swap timeAxis i
  unfold turnConf
  dsimp only
  rw [cornerAction_permute,cornerAction_refl hl hh,cornerAction_permute]
  have a : permuteSite σ (reflS (permuteSite σ x)) = turnSite i x := by
    funext j
    change reflS (permuteSite σ x) (σ.symm j) = _
    by_cases hj : j = i
    · subst j
      simp [σ,reflS_time,turnSite,permuteSite]
    · have n : σ.symm j ≠ timeAxis := fun e =>
        hj (by simpa [σ] using σ.symm_apply_eq.mp e)
      rw [reflS_space _ n]
      change x (σ.symm (σ.symm j)) = _
      simp [σ,turnSite,hj]
  have c : permuteBits σ (turnBit timeAxis (permuteBits σ b)) = turnBit i b := by
    funext j
    change turnBit timeAxis (permuteBits σ b) (σ.symm j) = _
    by_cases hj : j = i
    · subst j
      simp [σ,turnBit,permuteBits]
    · have n : σ.symm j ≠ timeAxis := fun e =>
        hj (by simpa [σ] using σ.symm_apply_eq.mp e)
      rw [turnBit,Function.update_of_ne n]
      change b (σ.symm (σ.symm j)) = _
      simp [σ,turnBit,hj]
  rw [a,c]

end
end Foundations.Substitutions.WilsonTick
#print axioms Foundations.Substitutions.WilsonTick.cornerAction_turn
