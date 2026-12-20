import Foundations.Substitutions.WilsonTick.RavelCloverNativeRealTime

/-! # Transferring time between two different spatial origins

Two units of time shift the odd address by exactly twice the denominator
on every mesh. This permits the full reflected pair to be repointed
before taking its Gram limit, even for different spatial translations.
-/
namespace Foundations.Substitutions.WilsonTick.CloverNative.Assembly
open MeasureTheory Filter Topology YangMills Set
open CloverSplit (nested nested_mesh nested_volume)
open Bands.Wordwise
open scoped InnerProductSpace
noncomputable section
variable {g : GaugeGroup} {slope : ℝ} {m o : ℕ → ℕ} {hm : StrictMono m}
  {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ} {ρ : Measure ℝ}

namespace CrossTime
open Repoint
variable {Γ : Type} [AddGroup Γ] {D : Charts g slope Γ} {A : History.Family g slope}
  {S : Row g slope m o hm F} {W : Recut.Tables}
  {row base : ℕ → History.Law} {rows : Bands.Rows}
  {C : Record (allWords D A) W S row base rows}

def channel (D : Charts g slope Γ) (a : Γ) (i : ℕ) :=
  rebase D a (root D (2*(2*i+1)))

theorem channel_track (D : Charts g slope Γ) (A : History.Family g slope) (a : Γ) (i : ℕ) :
    mixed probes (mixed integers (allWords D A)) (Repoint.slot (channel D a i)) =
      shift (D.frame a) (axisTrack g slope (integers i)) := by
  unfold channel Repoint.slot allWords
  rw [odd,odd,orbit_rebase,original_at,even]
  have e : times (2*i+1) = integers i := by
    rw [times,if_neg (by omega),show (2*i+1)/2=i by omega]
  rw [e]

theorem decode_gen (ν : History.Law) (i : ℕ) :
    coordinate ν (Repoint.slot i+1) =
      (((Real.sqrt (margin ν i))⁻¹ : ℝ) : ℂ) • unit ν i := by
  apply Lp.ext
  filter_upwards [(read_mem ν (Repoint.slot i+1)).coeFn_toLp,
    Lp.coeFn_smul (((Real.sqrt (margin ν i))⁻¹ : ℝ) : ℂ) (unit ν i),unit_ae ν i] with x a b d
  unfold coordinate
  rw [a,b,Pi.smul_apply,d,smul_eq_mul,← Complex.ofReal_mul]
  apply congrArg Complex.ofReal
  rw [margin,Real.sqrt_div' _ (History.budget_pos _).le,inv_div]
  unfold History.unitRead History.readout
  rw [div_mul_div_comm,mul_comm (Real.sqrt _),
    mul_div_mul_right _ _ (Real.sqrt_pos.mpr (History.budget_pos _)).ne']

def probe (cut : HasEnergyCutoffs ρ) (i : ℕ) :=
  traceState cut (show 0 < (i:ℝ)+1+1 by positivity)

def atOrigin (P : Action D A C) (a : Γ) : TraceSpace S.spectrum →ₗᵢ[ℂ] hull C.law :=
  (P.V a).toLinearIsometry.comp (embed_time D A C P.E)

theorem translated_probe (hs : 0 < slope) (P : Action D A C) (a : Γ) (i : ℕ) :
    (atOrigin P a (probe P.E.cut i) : Space C.law) =
      coordinate C.law (Repoint.slot (channel D a i)+1) := by
  let B := mixed probes (mixed integers (allWords D A))
  let k := root D (2*(2*i+1))
  have l : B (Assembly.slot (2*i+1)) = axisTrack g slope (times (2*i+1)) := slot_eq _ _
  have r : B (Repoint.slot k) = axisTrack g slope (times (2*i+1)) := by
    unfold B Repoint.slot k allWords
    rw [odd,odd,original_at,even]
  have p : probe P.E.cut i = states P.E.cut (2*i+1) := by
    let v := fun t : Times => traceState P.E.cut (t := t.val) t.property
    have e : times (2*i+1) = integers i := by
      rw [times,if_neg (by omega),show (2*i+1)/2=i by omega]
    exact congrArg v e.symm
  have base : embed_time D A C P.E (probe P.E.cut i) =
      (((Real.sqrt (margin C.law k))⁻¹ : ℝ) : ℂ) • gen C.law k := by
    apply Subtype.ext
    change P.E.U (probe P.E.cut i) = _ • unit C.law k
    rw [p,P.E.realizes,same_track C.built (l.trans r.symm)
      (by change (B (Assembly.slot (2*i+1))).arity = 1; rw [l]),decode_gen]
  change ((P.V a (embed_time D A C P.E (probe P.E.cut i))) : Space C.law) = _
  rw [base,map_smul,P.move,decode_gen]
  unfold channel
  rw [margin_invariant D (mixed times A) C hs]
  rfl

theorem address_shift (N i : ℕ) :
    oddAddress N (integers (i+2)).val = oddAddress N (integers i).val + 2*(N+2) := by
  unfold oddAddress oddScale
  have e : (integers (i+2)).val*((N:ℝ)+2)/2 =
      (integers i).val*((N:ℝ)+2)/2 + ((N+2:ℕ):ℝ) := by
    simp only [integers]
    push_cast
    ring
  have p : 0 < (integers i).val := (integers i).property
  rw [e,Nat.floor_add_natCast (by positivity)]
  omega

def moved (x : Origin g slope) (i : ℕ) := shift x (axisTrack g slope (integers i))

theorem moves (x : Origin g slope) (N p i : ℕ) (h : Fin 1) :
    (moved x (i+2)).sites N p h =
      (moved x i).sites N p h + tsite _ (2*(N+2)) := by
  rw [Subsingleton.elim h 0]
  unfold moved
  simp only [sites,probe_site,address_shift]
  rw [add_right_comm]
  congr 1
  funext b
  by_cases e : b = timeAxis
  · subst b
    rw [Pi.add_apply]
    simp [tsite]
    exact Nat.cast_add _ _
  rw [Pi.add_apply]
  simp [tsite,e]
  exact (zero_add _).symm

theorem physical_cross (hs : 0 < slope) (x y : Origin g slope) (i j N p : ℕ) :
    Repoint.cross (moved x (i+2)) (moved y j) N p =
      Repoint.cross (moved x i) (moved y (j+2)) N p := by
  let l := ravelLattice g slope N p
  let z := tsite l (2*(N+2))
  have e : join (advance ((moved x (i+2)).sites N p) 1) ((moved y j).sites N p) =
      (fun h => join (advance ((moved x i).sites N p) 1) ((moved y (j+2)).sites N p) h + z) := by
    change join (n := 1) (k := 1) (advance ((moved x (i+2)).sites N p) 1) ((moved y j).sites N p) =
      (fun h => join (n := 1) (k := 1) (advance ((moved x i).sites N p) 1) ((moved y (j+2)).sites N p) h + z)
    funext h
    refine Fin.addCases (m := 1) (n := 1) (fun u => ?_) (fun u => ?_) h
    · simp only [join,Fin.append_left]
      change (moved x (i+2)).sites N p u + tsite _ 1 =
        (moved x i).sites N p u + tsite _ 1 + z
      rw [moves x]
      unfold z l
      abel
    simp only [join,Fin.append_right]
    rw [moves y]
    funext b
    by_cases f : b = timeAxis
    · subst b
      rw [reflSite_time,Pi.add_apply,reflSite_time,Pi.add_apply]
      change _ = -1 - (_ + z timeAxis) + z timeAxis
      abel
    simp only [Pi.add_apply,reflSite_space _ f,z,tsite,Pi.single_eq_of_ne f,add_zero]
  unfold Repoint.cross
  rw [e]
  exact moment_translate hs N p _ _ _

theorem mixed_limit (hs : 0 < slope) (P : Action D A C) (a b : Γ) (i j : ℕ) :
    Tendsto (fun z : ℕ × ℕ =>
      Repoint.cross (moved (D.frame a) i) (moved (D.frame b) j) (m z.2) (o z.1))
      nested (𝓝 ⟪atOrigin P a (probe P.E.cut i),atOrigin P b (probe P.E.cut j)⟫_ℂ) := by
  have single (a : Γ) (i) :
      (mixed probes (mixed integers (allWords D A)) (Repoint.slot (channel D a i))).arity = 1 := by
    rw [channel_track]; rfl
  have lim := C.built.recoverable _ _ (C.built.singles _ (single a i)) (C.built.singles _ (single b j))
  rw [← History.decode_eq] at lim
  have e := translated_probe hs P
  change Tendsto _ _ (𝓝 ⟪(atOrigin P a (probe P.E.cut i) : Space C.law),
    (atOrigin P b (probe P.E.cut j) : Space C.law)⟫_ℂ)
  rw [e,e,coordinate_inner]
  refine lim.congr fun z => ?_
  unfold History.readWord
  rw [channel_track,channel_track]
  rfl

theorem mixed_step (hs : 0 < slope) (P : Action D A C) (a b : Γ) (i j : ℕ) :
    ⟪atOrigin P a (probe P.E.cut (i+2)),atOrigin P b (probe P.E.cut j)⟫_ℂ =
      ⟪atOrigin P a (probe P.E.cut i),atOrigin P b (probe P.E.cut (j+2))⟫_ℂ :=
  tendsto_nhds_unique (mixed_limit hs P a b _ _) ((mixed_limit hs P a b i (j+2)).congr
    (fun _ => (physical_cross hs _ _ i j _ _).symm))

end CrossTime
end
end Foundations.Substitutions.WilsonTick.CloverNative.Assembly

#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Assembly.CrossTime.mixed_step

