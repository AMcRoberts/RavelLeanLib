import Foundations.Substitutions.WilsonTick.RavelCloverNativeRecutRate

/-! # Isolating a single prefix and leaving all later gaps intact -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

namespace Recut
variable {l : ℕ+} {n b N p c : ℕ}

variable {d H k : ℕ}

theorem cut_first (hz : 0 < traceNormalization g slope N)
    {x : Sites g slope N p (1+n)} (hx : Strip d H x)
    (ax : Apart (2*d+1) x) :
    ∃ c ≤ H, ∃ u : Sites g slope N p 1, ∃ v : Sites g slope N p n,
      Strip d c u ∧ Strip d (H-c) v ∧ Apart (2*d+1) v ∧
      c = siteTime (u 0) + d + 1 ∧ diag g slope N p (attach c u v) = diag g slope N p x := by
  let z : Fin (1+n) := Fin.castAdd n (0 : Fin 1)
  obtain ⟨j,_,mn⟩ := Finset.univ.exists_min_image (fun i => siteTime (x i)) Finset.univ_nonempty
  let σ := Equiv.swap z j
  have sj : σ z = j := Equiv.swap_apply_left _ _
  let c := siteTime (x j) + d + 1
  let u : Sites g slope N p 1 := fun _ => x j
  let a := fun i : Fin n => σ (Fin.natAdd 1 i)
  let v : Sites g slope N p n := fun i => x (a i) - tsite (ravelLattice g slope N p) c
  have h := hx j
  have room (i : Fin n) : c+d ≤ siteTime (x (a i)) := by
    have ne : j ≠ a i := by
      intro e
      have eq := congrArg Fin.val (σ.injective (sj.trans e))
      simp only [z,Fin.val_castAdd,Fin.val_zero,Fin.val_natAdd] at eq
      omega
    have q := ax j (a i) ne
    have l := mn (a i) (Finset.mem_univ _)
    unfold c
    omega
  have vt (i) : siteTime (v i) = siteTime (x (a i)) - c := by
    let L := ravelLattice g slope N p
    change ((x (a i) timeAxis - (Pi.single timeAxis (c : ZMod L.val) : Site L) timeAxis)
      : ZMod L.val).val = _
    have hc : c ≤ (x (a i) timeAxis).val := by
      change c ≤ siteTime (x (a i)); have := room i; omega
    rw [Pi.single_eq_same,← ZMod.natCast_zmod_val (x (a i) timeAxis),← Nat.cast_sub hc]
    exact ZMod.val_natCast_of_lt ((Nat.sub_le _ _).trans_lt (siteTime_lt (x (a i))))
  refine ⟨c,h.2,u,v,fun _ => ⟨h.1,le_rfl⟩,?_,?_,rfl,?_⟩
  · intro i
    rw [vt]
    have := room i
    have q := hx (a i)
    omega
  · intro i r ne
    have diff : a i ≠ a r := by
      intro e
      have eq := congrArg Fin.val (σ.injective e)
      simp only [Fin.val_natAdd] at eq
      exact ne (Fin.ext (by omega))
    have q := ax (a i) (a r) diff
    rw [vt,vt]
    have h₁ := room i
    have h₂ := room r
    omega
  · have e : attach c u v = x ∘ σ := by
      funext i
      refine Fin.addCases (fun l => ?_) (fun l => ?_) i
      · rw [attach,Fin.append_left,Subsingleton.elim l 0,Function.comp_apply]
        exact congrArg x sj.symm
      · rw [attach,Fin.append_right,Function.comp_apply]
        exact sub_add_cancel _ _
    rw [e,diag_permute hz]

end Recut

end
end Foundations.Substitutions.WilsonTick.CloverNative
