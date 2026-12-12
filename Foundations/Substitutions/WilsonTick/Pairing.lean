import YM.Slice.Ordered
import WilsonBridge

/-! Pairing identity for the actual finite Wilson law at separated Euclidean times.

Slab observables (vendored `Brick`s) sit on consecutive time windows of the periodic time circle,
separated by gaps. The unnormalized moment of their product equals the trace of the composed
one-slab kernels: each observable contributes its slab kernel `pulse`, and each empty time step
(including the complementary segment that closes the circle) contributes the one-slab
Wilson transfer kernel `heat`. The partition function is kept as an explicit factor.

The statement is then transported to the definition's own `YangMills.wilsonLaw` through the
vendored `YangMills.law_eq`, and to every member of `YangMills.wilsonFamily C`. -/

namespace Foundations.Substitutions.WilsonTick

open MeasureTheory YM YM.Lattice YM.Wilson YM.Slice YM.Slice.Time YM.TimeKernel

noncomputable section

set_option autoImplicit false

section Vendor
variable {a : Axis} {G : Gauge} {n : Side} {m : ℕ}

/-- Multi-slab pairing identity on the vendored Wilson law: slab observables at times `b i`, with
`Y i` empty steps after slab `i`, all the way around the time circle. -/
theorem slab_pairing (β : ℝ) (B : Fin (m+1) → Brick a G n) (Y : Fin (m+1) → ℕ)
    (b : Fin (m+1) → Per n)
    (hb : ∀ i : Fin m, b i.succ = b i.castSucc + (B i.castSucc).width + Y i.castSucc)
    (hn : ∑ i, ((B i).width + Y i) = n.val) :
    (partition G n β : ℂ) * moment β (fun U => ∏ i, (B i).value (b i) U) =
      closed (trans n G a) (along (heat a β) (fun i => (B i).pulse β) Y) := by
  have hw : (fun U => ∏ i, (B i).value (b i) U) = word (drive B Y) (b 0) :=
    funext fun U => (success hb U).symm
  rw [hw, closed_eval (drive B Y) β (b 0) (by rw [drive_time]; exact hn), B_start]

/-- The two-point case: observable `A` at time `t`, observable `B` after `k` empty steps, and
`k'` empty steps closing the circle. -/
theorem two_point (β : ℝ) (A B : Brick a G n) (t : Per n) (k k' : ℕ)
    (hn : A.width + k + (B.width + k') = n.val) :
    (partition G n β : ℂ) *
        moment β (fun U => A.value t U * B.value (t + A.width + k) U) =
      closed (trans n G a)
        ((A.pulse β :: List.replicate k (heat a β)) ++ (B.pulse β :: List.replicate k' (heat a β))) := by
  have h := slab_pairing (m := 1) β ![A, B] ![k, k'] ![t, t + A.width + k]
    (fun i => by fin_cases i; rfl) (by simp [Fin.sum_univ_two]; omega)
  simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one] at h
  convert h using 2 <;> simp [along, List.ofFn_succ]

/-- The partition function itself is the trace of the `n`-th power of the one-slab kernel
(vendored `partition_seen`), so the identities above are normalized by that trace. -/
theorem partition_trace (β : ℝ) :
    closed (trans n G a) (List.replicate n.val (heat (G := G) (n := n) a β)) = (partition G n β : ℂ) :=
  partition_seen β

end Vendor

section Definition
open _root_.YangMills

variable {g : GaugeGroup} {l : ℕ+} {a : YM.Axis} {m : ℕ}

/-- The pairing identity for the definition's `wilsonLaw` with its normalized Haar measure. -/
theorem wilson_pairing (β : ℝ) (B : Fin (m+1) → Brick a g.core l) (Y : Fin (m+1) → ℕ)
    (b : Fin (m+1) → Per l)
    (hb : ∀ i : Fin m, b i.succ = b i.castSucc + (B i.castSucc).width + Y i.castSucc)
    (hn : ∑ i, ((B i).width + Y i) = l.val) :
    (partition g.core l β : ℂ) * ∫ U, (∏ i, (B i).value (b i) U) ∂wilsonLaw g l β g.core.probHaar =
      closed (trans l g.core a) (along (heat a β) (fun i => (B i).pulse β) Y) := by
  rw [law_eq]
  exact slab_pairing β B Y b hb hn

/-- The same identity for every lattice of the family used in `JointExistence`: lattice side
`period p * denominator N`, coupling `beta N p`, and the family's own Haar measure. -/
theorem family_pairing (C : YM.Family g.core) (N p : ℕ)
    (B : Fin (m+1) → Brick a g.core ((wilsonFamily C).period p * (wilsonFamily C).denominator N))
    (Y : Fin (m+1) → ℕ) (b : Fin (m+1) → Per ((wilsonFamily C).period p * (wilsonFamily C).denominator N))
    (hb : ∀ i : Fin m, b i.succ = b i.castSucc + (B i.castSucc).width + Y i.castSucc)
    (hn : ∑ i, ((B i).width + Y i) = ((wilsonFamily C).period p * (wilsonFamily C).denominator N).val) :
    (partition g.core ((wilsonFamily C).period p * (wilsonFamily C).denominator N) ((wilsonFamily C).beta N p) : ℂ) *
        ∫ U, (∏ i, (B i).value (b i) U)
          ∂wilsonLaw g ((wilsonFamily C).period p * (wilsonFamily C).denominator N)
            ((wilsonFamily C).beta N p) (wilsonFamily C).haar =
      closed (trans ((wilsonFamily C).period p * (wilsonFamily C).denominator N) g.core a)
        (along (heat a ((wilsonFamily C).beta N p)) (fun i => (B i).pulse ((wilsonFamily C).beta N p)) Y) :=
  wilson_pairing _ B Y b hb hn

end Definition

end

end Foundations.Substitutions.WilsonTick
