import Foundations.Substitutions.Model.PacketEscape
import Foundations.Substitutions.Model.SourceGeometric

/-!
# Witnessed block loss on the paired overlap system

A coincidence witness is a chain of actual labelled occurrence pairs, taken from the
complete indexed children of the two sheets, ending in a coincident child. (It is not a
`ReturnWitness`: return admission, which licenses the starting overlap by a same-label
return in a legal patch, is a separate condition on the seed carrier; see `ReturnLicensed`.) Along a
witness of depth `d` the survival kernel keeps at least the weight

  ℓ(c) / (β^d · m(s)),

because the overlap masses telescope (each step has weight `count · m(t) / (β m(s))`
with `count ≥ 1`). Survival over the block of `d` levels is therefore at most
`1 - ℓ(c) / (β^d m(s))`. No per-edge monotone quantity is used: intermediate overlaps
may move outward; only the whole tile removed at the end of the witness counts.

The family form bounds the surviving NC mass, summed once per source, from above by
the sound count `|C|` plus a geometric tail, which is the form `one_unit_iff` needs.
-/
namespace Foundations.Substitutions.Model

open PairedOccurrenceEnumeration
open Foundations.Substitutions.Dynamics.SurvivalMass

variable {Label Node : Type*} [DecidableEq Label] [Fintype Node] [DecidableEq Node]

namespace CompletePacket

variable (C : CompletePacket Label Node ℝ)

/-- A coincidence witness of depth `d`: `d` levels of actual labelled occurrence pairs,
the last of which is a coincident child. -/
inductive CoincidenceWitness : ℕ → C.NC → Prop
  | exit (i : C.NC) (e : (ℕ × ℕ) × PairState Label ℝ) (member : e ∈ C.children i.val)
      (coin : C.coincidence (C.target i.val e.1) = true) : CoincidenceWitness 1 i
  | step (d : ℕ) (i j : C.NC) (e : (ℕ × ℕ) × PairState Label ℝ) (member : e ∈ C.children i.val)
      (target : C.target i.val e.1 = j.val) (later : CoincidenceWitness d j) : CoincidenceWitness (d+1) i

private theorem beta_pos : 0 < C.system.beta := zero_lt_one.trans_le C.one_le_beta

/-- One labelled occurrence pair keeps at least the mass ratio of its target. -/
theorem entry_ge_of_child (i j : Node) (child : ∃ e ∈ C.children i, C.target i e.1 = j) :
    C.mass j / (C.system.beta * C.mass i) ≤
      survivalMatrix C.system.beta C.mass (fun x y => (C.countMatrix x y : ℝ)) i j := by
  have count : 0 < C.countMatrix i j := (C.count_positive_iff_child i j).mpr child
  have one : (1 : ℝ) ≤ C.countMatrix i j := by exact_mod_cast count
  unfold survivalMatrix
  apply div_le_div_of_nonneg_right _ (mul_pos C.beta_pos (C.mass_positive i)).le
  linear_combination mul_le_mul_of_nonneg_right one (C.mass_positive j).le

/-- A coincident child carries a whole tile. -/
theorem coin_mass_eq (j : Node) (coin : C.coincidence j = true) :
    C.mass j = C.system.length (C.state j).plusLabel := by
  have h : C.coincidence j ≠ false := by simp [coin]
  exact PisotSpec.SourceMassBudget.Packet.coin_mass C ⟨j, h⟩

/-- The witnessed block inequality. -/
theorem witness_survival_le (lmin : ℝ) (hl0 : 0 ≤ lmin) (hl : ∀ a, lmin ≤ C.system.length a)
    {d : ℕ} {i : C.NC} (w : C.CoincidenceWitness d i) :
    C.ncKernel.survival () d i ≤ 1 - lmin / (C.system.beta ^ d * C.mass i.val) := by
  induction w with
  | exit i e member coin =>
    let c : C.Coin := ⟨C.target i.val e.1, by simp [coin]⟩
    have entry := C.entry_ge_of_child i.val c.val ⟨e, member, rfl⟩
    have single : survivalMatrix C.system.beta C.mass (fun x y => (C.countMatrix x y : ℝ)) i.val c.val
        ≤ C.absorptionFraction i :=
      Finset.single_le_sum (fun u _ => C.full_entry_nonnegative i.val u.val) (Finset.mem_univ c)
    have tile : lmin ≤ C.mass c.val := by rw [C.coin_mass_eq _ coin]; exact hl _
    have frac : lmin / (C.system.beta * C.mass i.val) ≤ C.mass c.val / (C.system.beta * C.mass i.val) :=
      div_le_div_of_nonneg_right tile (mul_pos C.beta_pos (C.mass_positive i.val)).le
    have row := C.survival_absorption_row i
    have s1 : C.ncKernel.survival () 1 i = ∑ j : C.NC, C.neutralSurvival i j := by
      simp [Kernel.survival, Kernel.transfer, ncKernel]
    rw [s1, pow_one]
    linarith
  | step d i j e member target later ih =>
    have entry := C.entry_ge_of_child i.val j.val ⟨e, member, target⟩
    have wij : C.mass j.val / (C.system.beta * C.mass i.val) ≤ C.neutralSurvival i j := entry
    have mi := C.mass_positive i.val
    have mj := C.mass_positive j.val
    have bp := C.beta_pos
    have bd : 0 < C.system.beta ^ d := pow_pos bp d
    -- survival (d+1) i = Σ w_it s_d(t) ≤ Σ w_it - w_ij (1 - s_d(j))
    have expand : C.ncKernel.survival () (d+1) i =
        ∑ t : C.NC, C.neutralSurvival i t * C.ncKernel.survival () d t := by
      simp [Kernel.survival, Kernel.transfer, ncKernel]
    have each (t : C.NC) : C.neutralSurvival i t * C.ncKernel.survival () d t ≤
        C.neutralSurvival i t - (if t = j then C.neutralSurvival i t * (1 - C.ncKernel.survival () d t) else 0) := by
      split_ifs
      · linarith
      · have := mul_le_mul_of_nonneg_left (C.ncKernel.survival_le_one () d t) (C.survival_nonnegative i t)
        linarith
    have summed := Finset.sum_le_sum (s := Finset.univ) (fun t _ => each t)
    rw [Finset.sum_sub_distrib, Finset.sum_ite_eq' Finset.univ j, if_pos (Finset.mem_univ _)] at summed
    have row := C.survival_substochastic i
    -- w_ij (1 - s_d(j)) ≥ (m_j/(β m_i)) · lmin/(β^d m_j) = lmin/(β^(d+1) m_i)
    have gap : lmin / (C.system.beta ^ d * C.mass j.val) ≤ 1 - C.ncKernel.survival () d j := by linarith
    have gap0 : 0 ≤ lmin / (C.system.beta ^ d * C.mass j.val) := div_nonneg hl0 (by positivity)
    have prod := mul_le_mul wij gap gap0 (C.survival_nonnegative i j)
    have tele : C.mass j.val / (C.system.beta * C.mass i.val) * (lmin / (C.system.beta ^ d * C.mass j.val)) =
        lmin / (C.system.beta ^ (d+1) * C.mass i.val) := by
      field_simp
      ring
    rw [expand]
    linarith

end CompletePacket

end Foundations.Substitutions.Model

namespace PisotSpec.SourceMassBudget

open Foundations.Substitutions.Model
open Foundations.Substitutions.Dynamics.SurvivalMass

namespace Packet

variable {Label V : Type*} [DecidableEq Label] [Fintype V] [DecidableEq V]
    (C : CompletePacket Label V ℝ) (seeds : Finset V)

/-- Restricting to the live carrier does not change survival. -/
theorem kernel_survival_eq (n : ℕ) (s : live C seeds) :
    (kernel C seeds).survival () n s = C.ncKernel.survival () n s.val := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    change (kernel C seeds).transfer () ((kernel C seeds).survival () n) s = _
    have hf : (kernel C seeds).survival () n = fun t => C.ncKernel.survival () n t.val := funext ih
    rw [hf, transfer_restrict C seeds (C.ncKernel.survival () n) s]
    rfl

/-- If every live overlap has a coincidence witness within `D` levels, the surviving
NC mass of the source decays geometrically with an explicit rate. -/
theorem surviving_le_of_witnesses (lmin M : ℝ) (hl0 : 0 ≤ lmin)
    (hl : ∀ a, lmin ≤ C.system.length a) (hM : ∀ i : C.NC, C.mass i.val ≤ M)
    (D : ℕ) (hq : lmin / (C.system.beta ^ D * M) ≤ 1)
    (wit : ∀ s : live C seeds, ∃ d ≤ D, C.CoincidenceWitness d s.val) (k : ℕ) :
    surviving (kernel C seeds) (D*k) ≤ (1 - lmin / (C.system.beta ^ D * M)) ^ k := by
  have q0 : 0 ≤ 1 - lmin / (C.system.beta ^ D * M) := by linarith
  have bp : 0 < C.system.beta := zero_lt_one.trans_le C.one_le_beta
  have b1 : 1 ≤ C.system.beta := C.one_le_beta
  have block (s : live C seeds) :
      (kernel C seeds).survival () D s ≤ 1 - lmin / (C.system.beta ^ D * M) := by
    obtain ⟨d, hd, w⟩ := wit s
    have ws := C.witness_survival_le lmin hl0 hl w
    have : Nonempty (live C seeds) := ⟨s⟩
    have anti := survival_antitone (kernel C seeds) () d D hd s
    simp only [kernel_survival_eq] at anti
    have ms := C.mass_positive s.val.val
    have scale : C.system.beta ^ d * C.mass s.val.val ≤ C.system.beta ^ D * M :=
      mul_le_mul (pow_le_pow_right₀ b1 hd) (hM s.val) ms.le (by positivity)
    have frac : lmin / (C.system.beta ^ D * M) ≤ lmin / (C.system.beta ^ d * C.mass s.val.val) :=
      div_le_div_of_nonneg_left hl0 (by positivity) scale
    rw [kernel_survival_eq]
    linarith
  apply peak_le (pow_nonneg q0 k)
  intro s
  exact (kernel C seeds).survival_block_bound () D _ q0 block k s

/-- Seed carriers. If every overlap of one seed set (e.g. the overlaps licensed by actual
same-label returns, `ReturnLicensed`) lies in the forward closure of another (e.g. the aligned
census seeds), every closed class reachable from the first is reachable from the second. -/
theorem reachable_of_cover {seeds seeds' : Finset V}
    (cover : ∀ s ∈ seeds, s ∈ SourceChoiceCounting.reachable (step C) seeds') {v : V}
    (hv : v ∈ SourceChoiceCounting.reachable (step C) seeds) :
    v ∈ SourceChoiceCounting.reachable (step C) seeds' := by
  obtain ⟨s, hs, path⟩ := (SourceChoiceCounting.reachable_iff _ _ _).mp hv
  obtain ⟨s', hs', path'⟩ := (SourceChoiceCounting.reachable_iff _ _ _).mp (cover s hs)
  exact (SourceChoiceCounting.reachable_iff _ _ _).mpr ⟨s', hs', path'.trans path⟩

theorem closed_of_cover {seeds seeds' : Finset V}
    (cover : ∀ s ∈ seeds, s ∈ SourceChoiceCounting.reachable (step C) seeds')
    (closed : HasClosedClass (kernel C seeds) ()) : HasClosedClass (kernel C seeds') () := by
  rw [kernel_closed_iff_owns] at closed ⊢
  obtain ⟨T, noncoin, shut, t, ht, reach⟩ := closed
  exact ⟨T, noncoin, shut, t, ht, reachable_of_cover C cover reach⟩

end Packet

section Family

open Classical

variable {X : Type*} {Node Edge : X → Type*}
    [∀ x, Fintype (Node x)] [∀ x, Fintype (Edge x)]
    (rows : ∀ x, Kernel (Node x) Unit (Edge x)) (sources : Finset X)

/-- Surviving NC mass summed once per source: every source in `C` contributes at most
one unit; every other source decays at its own witnessed block rate. -/
theorem total_le_witnessed (C : Finset X) (D : X → ℕ) (q : X → ℝ)
    (block : ∀ x ∈ sources, x ∉ C → ∀ k, surviving (rows x) (D x * k) ≤ q x ^ k) (k : ℕ) :
    total rows sources k ≤ ((sources.filter (· ∈ C)).card : ℝ) +
      ∑ x ∈ sources.filter (· ∉ C), q x ^ (k / D x) := by
  unfold total
  rw [← Finset.sum_filter_add_sum_filter_not sources (· ∈ C)]
  apply add_le_add
  · have h := Finset.sum_le_sum (s := sources.filter (· ∈ C)) (fun x _ => surviving_le_one (rows x) k)
    simpa using h
  · apply Finset.sum_le_sum
    intro x hx
    obtain ⟨mem, out⟩ := Finset.mem_filter.mp hx
    exact (surviving_antitone (rows x) (Nat.mul_div_le k (D x))).trans (block x mem out (k / D x))

/-- Exhaustion from witnesses: a sound construction `C` is complete as soon as the
witnessed tail of the remaining sources drops below one unit at some depth. -/
theorem exhaustion_of_witnessed {C : Finset X} (sound : C ⊆ badSources rows sources)
    (D : X → ℕ) (q : X → ℝ)
    (block : ∀ x ∈ sources, x ∉ C → ∀ k, surviving (rows x) (D x * k) ≤ q x ^ k)
    {k : ℕ} (tail : ∑ x ∈ sources.filter (· ∉ C), q x ^ (k / D x) < 1) :
    C = badSources rows sources := by
  apply (one_unit_iff rows sources sound).mpr ⟨k, ?_⟩
  have sub : sources.filter (· ∈ C) = C := by
    ext x
    simp only [Finset.mem_filter]
    constructor
    · exact fun h => h.2
    · intro h
      exact ⟨(Finset.mem_filter.mp (sound h)).1, h⟩
  have h := total_le_witnessed rows sources C D q block k
  rw [sub] at h
  linarith

/-- The explicit depth: with rate `q ≤ 1 - 1/T`, each block of `T` witnessed blocks
keeps at most 3/8 of the surviving mass. -/
theorem witnessed_rational (q : ℝ) (q0 : 0 ≤ q) {T : ℕ} (hT : 0 < T) (hq : q ≤ 1 - 1 / (T : ℝ))
    (j : ℕ) : q ^ (T * j) ≤ (3 / 8 : ℝ) ^ j := by
  rw [pow_mul]
  exact pow_le_pow_left₀ (pow_nonneg q0 T)
    ((pow_le_pow_left₀ q0 hq T).trans (one_sub_inv_pow_le T hT)) j

end Family

end PisotSpec.SourceMassBudget

