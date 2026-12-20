import Foundations.Substitutions.WilsonTick.RavelCloverNativeRecutEscape

/-! # Choosing the source gap from the word itself -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

namespace Recut
variable {l : ℕ+} {n b N p c : ℕ}

variable {d H k : ℕ}

theorem cut_last (hz : 0 < traceNormalization g slope N)
    {x : Sites g slope N p (n+1)} (hx : Strip d H x)
    (ax : Apart (2*d+1) x) :
    ∃ c ≤ H, ∃ u : Sites g slope N p n, ∃ v : Sites g slope N p 1,
      Strip d c u ∧ Apart d u ∧ Strip d (H-c) v ∧ Apart d v ∧
      siteTime (v 0) = d ∧ diag g slope N p (attach c u v) = diag g slope N p x := by
  obtain ⟨j,_,maxj⟩ := Finset.univ.exists_max_image (fun i => siteTime (x i)) Finset.univ_nonempty
  let σ := Equiv.swap (Fin.last n) j
  let u : Sites g slope N p n := fun i => x (σ (Fin.castAdd 1 i))
  let c := siteTime (x j) - d
  let v : Sites g slope N p 1 := fun _ => x j - tsite (ravelLattice g slope N p) c
  have h := hx j
  have tc : siteTime (x j) = d+c := by unfold c; omega
  have vt : siteTime (v 0) = d := by
    let L := ravelLattice g slope N p
    have hc : c ≤ (x j timeAxis).val := Nat.sub_le _ _
    change ((x j timeAxis - (Pi.single timeAxis (c : ZMod L.val) : Site L) timeAxis)
      : ZMod L.val).val = d
    rw [Pi.single_eq_same,← ZMod.natCast_zmod_val (x j timeAxis),← Nat.cast_sub hc]
    have e : (x j timeAxis).val - c = d := by change siteTime (x j) - c = d; omega
    rw [e,ZMod.val_natCast_of_lt (show d < L.val from
      lt_of_le_of_lt h.1 (siteTime_lt (x j)))]
  have sj : σ (Fin.last n) = j := Equiv.swap_apply_left _ _
  refine ⟨c,by omega,u,v,?_,?_,?_,?_,vt,?_⟩
  · intro i
    let a := σ (Fin.castAdd 1 i)
    have ne : a ≠ j := by
      intro e
      have z : Fin.castAdd 1 i = Fin.last n := σ.injective (e.trans sj.symm)
      have bad := congrArg Fin.val z
      simp only [Fin.val_castAdd,Fin.val_last] at bad
      omega
    have q := ax a j ne
    have m := maxj a (Finset.mem_univ _)
    change d ≤ siteTime (x a) ∧ siteTime (x a) + d + 1 ≤ c
    exact ⟨(hx a).1,by omega⟩
  · intro i k ne
    have q := ax (σ (Fin.castAdd 1 i)) (σ (Fin.castAdd 1 k))
      (fun e => ne (Fin.ext (congrArg (@Fin.val (n+1)) (σ.injective e))))
    unfold u
    omega
  · intro i
    rw [Subsingleton.elim i 0,vt]
    omega
  · exact fun i k ne => (ne (Subsingleton.elim _ _)).elim
  · have eq : attach c u v = x ∘ σ := by
      funext i
      refine Fin.addCases (fun a => ?_) (fun a => ?_) i
      · rw [attach,Fin.append_left]; rfl
      · have last : Fin.natAdd n a = Fin.last n := by
          apply Fin.ext
          simp only [Fin.val_natAdd,Fin.val_last]
          omega
        rw [attach,Fin.append_right,Function.comp_apply,last,sj]
        exact sub_add_cancel _ _
    rw [eq,diag_permute hz]

end Recut

end
end Foundations.Substitutions.WilsonTick.CloverNative
