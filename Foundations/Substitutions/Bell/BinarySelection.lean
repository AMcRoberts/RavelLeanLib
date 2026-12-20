import Foundations.Substitutions.Evolution.PeakStatistics
import Foundations.Substitutions.Bell.AddressGap

/-! # Binary shared records under peak selection

With one binary hidden variable the conditional distribution may depend
arbitrarily on the two settings. For deterministic local response maps,
no-signalling is already enough to restore the CHSH bound. Separately,
a single optional source in a fixed peak test can bias the accepted
distribution only toward one fixed value of the source bit.
-/
namespace Foundations.Substitutions.Bell.BinarySelection

noncomputable section
abbrev Response := Bool → Bool → Bool
abbrev Law := Bool → Bool → ℝ
def spin (b : Bool) : ℝ := if b then -1 else 1
def mix (p a b : ℝ) := (1-p)*a + p*b
def avg (A : Response) (i : Bool) (p : ℝ) := mix p (spin (A i false)) (spin (A i true))

def noSignal (A B : Response) (P : Law) : Prop :=
  (∀ i j k, avg A i (P i j) = avg A i (P i k)) ∧
  (∀ j i k, avg B j (P i j) = avg B j (P k j))

def corr (A B : Response) (P : Law) (i j : Bool) :=
  mix (P i j) (spin (A i false) * spin (B j false))
    (spin (A i true) * spin (B j true))

def score (e : Bool → Bool → ℝ) := e false false + e false true +
  e true false - e true true

theorem deterministic (a b c d : Bool) :
    |spin a * spin c + spin a * spin d + spin b * spin c - spin b * spin d| ≤ 2 := by
  cases a <;> cases b <;> cases c <;> cases d <;> norm_num [spin]

theorem convex {x y p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1)
    (a : |x| ≤ 2) (b : |y| ≤ 2) : |mix p x y| ≤ 2 := by
  rw [abs_le] at a b ⊢
  unfold mix
  constructor
  · linarith only [mul_le_mul_of_nonneg_left a.1 (sub_nonneg.mpr hq),
      mul_le_mul_of_nonneg_left b.1 hp]
  · linarith only [mul_le_mul_of_nonneg_left a.2 (sub_nonneg.mpr hq),
      mul_le_mul_of_nonneg_left b.2 hp]

theorem common (A B : Response) (p : ℝ) (hp : 0 ≤ p) (hq : p ≤ 1) :
    |score (corr A B (fun _ _ => p))| ≤ 2 := by
  have h := convex hp hq
    (deterministic (A false false) (A true false) (B false false) (B true false))
    (deterministic (A false true) (A true true) (B false true) (B true true))
  unfold score corr mix at *
  convert h using 2
  ring

theorem injective_avg {A : Response} {i : Bool} (diff : A i false ≠ A i true) :
    Function.Injective (avg A i) := by
  intro p q eq
  have nz : spin (A i true) - spin (A i false) ≠ 0 := by
    cases l : A i false <;> cases r : A i true <;> simp [l,r,spin] at *; linarith
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show (p-q)*(spin (A i true)-spin (A i false)) = 0 by
    unfold avg mix at eq
    linarith)).resolve_right nz

theorem avg_bound (A : Response) (i : Bool) {p : ℝ} (lo : 0 ≤ p) (hi : p ≤ 1) :
    |avg A i p| ≤ 1 := by
  unfold avg
  cases A i false <;> cases A i true <;> norm_num [mix,spin,abs_le] <;>
    first | linarith | constructor <;> linarith

theorem left_static (A B : Response) (P : Law) (pr : ∀ i j, P i j ∈ Set.Icc (0:ℝ) 1)
    (ns : noSignal A B P) (same : ∀ i, A i false = A i true) :
    |score (corr A B P)| ≤ 2 := by
  have eq (i j) : corr A B P i j = spin (A i true) * avg B j (P false j) := by
    rw [← ns.2 j i false,corr,same]
    unfold avg mix
    ring
  have h (j) := avg_bound B j (pr false j).1 (pr false j).2
  unfold score
  simp only [eq]
  have a := abs_le.mp (h false)
  have b := abs_le.mp (h true)
  cases A false true <;> cases A true true <;> norm_num [spin,abs_le] <;>
    constructor <;> linarith

/-- No independence of P from the settings is assumed. -/
theorem binary_bound (A B : Response) (P : Law) (pr : ∀ i j, P i j ∈ Set.Icc (0:ℝ) 1)
    (ns : noSignal A B P) : |score (corr A B P)| ≤ 2 := by
  by_cases la : ∀ i, A i false = A i true
  · exact left_static A B P pr ns la
  by_cases lb : ∀ j, B j false = B j true
  · have h := left_static B A (fun i j => P j i) (fun i j => pr j i) ⟨ns.2,ns.1⟩ lb
    unfold score corr mix at *
    convert h using 2
    ring
  push Not at la lb
  obtain ⟨x,hx⟩ := la
  obtain ⟨y,hy⟩ := lb
  have eq : corr A B P = corr A B (fun _ _ => P x y) := by
    funext i j
    by_cases a : A i false = A i true
    · by_cases b : B j false = B j true
      · simp only [corr,a,b,mix]; ring
      have t := (injective_avg b) (ns.2 j i x)
      have z := (injective_avg hx) (ns.1 x j y)
      rw [corr,corr,t,z]
    have t := (injective_avg a) (ns.1 i j y)
    have z := (injective_avg hy) (ns.2 y i x)
    rw [corr,corr,t,z]
  rw [eq]
  exact common A B _ (pr x y).1 (pr x y).2

open Evolution.CausalSectors Evolution.BoundaryClock Evolution.AncestryMemory
open PisotSpec.NonunitReturnSeparation
open scoped Classical
variable {n : ℕ} {u : Fin n → ℝ} {p a : Addr n}

/-- Switching one bit inserts a single optional root into the active set.
The minimum at a fixed site either stays put or becomes that root. -/
theorem root_switch (inj : Function.Injective (observedLength u))
    {S : Finset (Addr n)} (hp : p ∈ S) (a : Addr n) :
    origin (insert a S) u p = a ∨ origin (insert a S) u p = origin S u p := by
  obtain ⟨mem,le,eq⟩ := origin_spec u (show p ∈ insert a S from Finset.mem_insert_of_mem hp)
  obtain ⟨old,op,oe⟩ := origin_spec u hp
  rcases Finset.mem_insert.mp mem with hit|rest
  · exact .inl hit
  right
  apply inj
  rw [← eq,← oe]
  exact le_antisymm ((first_le (Finset.mem_insert_of_mem old) op).trans_eq oe.symm)
    ((first_le rest le).trans_eq eq.symm)

def accepted (S : Fin 4 → Finset (Addr n)) (u : Fin n → ℝ) (p a : Addr n)
    (test : Addr n → Prop) (c : Fin 4) (h : Bool) :=
  test (origin (if h then insert a (S c) else S c) u p)

/-- With full setting support the same hidden value survives every setting. -/
theorem common_bit (inj : Function.Injective (observedLength u))
    (S : Fin 4 → Finset (Addr n)) (hp : ∀ c, p ∈ S c) (test : Addr n → Prop)
    (full : ∀ c, ∃ h, accepted S u p a test c h) :
    ∃ h, ∀ c, accepted S u p a test c h := by
  by_cases yes : test a
  · refine ⟨true,fun c => ?_⟩
    obtain ⟨h,ok⟩ := full c
    cases h with
    | true => exact ok
    | false =>
      change test (origin (insert a (S c)) u p)
      rcases root_switch inj (hp c) a with eq|eq
      · rwa [eq]
      · rw [eq]; exact ok
  refine ⟨false,fun c => ?_⟩
  obtain ⟨h,ok⟩ := full c
  cases h with
  | false => exact ok
  | true =>
    change test (origin (insert a (S c)) u p) at ok
    rcases root_switch inj (hp c) a with eq|eq
    · rw [eq] at ok; contradiction
    · rw [eq] at ok; exact ok

def conditional (keep : Fin 4 → Bool → Prop) (c : Fin 4) (h : Bool) : ℝ :=
  if keep c h then (if keep c (!h) then 1/2 else 1) else 0

/-- Before imposing no-signalling the common survivor costs at least
one half of a loss, placing the one-loss CHSH model at or below three. -/
theorem peak_cap (inj : Function.Injective (observedLength u))
    (S : Fin 4 → Finset (Addr n)) (hp : ∀ c, p ∈ S c) (test : Addr n → Prop)
    (full : ∀ c, ∃ h, accepted S u p a test c h) (lose : Bool → Fin 4) :
    chsh (conditional (accepted S u p a test)) lose ≤ 3 := by
  obtain ⟨h,ok⟩ := common_bit inj S hp test full
  let P := conditional (accepted S u p a test)
  have half : 1/2 ≤ P (lose h) h := by
    unfold P conditional
    rw [if_pos (ok _)]
    split <;> norm_num
  have total := Finset.single_le_sum (s := Finset.univ) (f := fun y => P (lose y) y)
    (fun y _ => by unfold P conditional; split_ifs <;> norm_num) (Finset.mem_univ h)
  change chsh P lose ≤ 3
  rw [chsh_eq]
  linarith only [half,total]

end
end Foundations.Substitutions.Bell.BinarySelection
