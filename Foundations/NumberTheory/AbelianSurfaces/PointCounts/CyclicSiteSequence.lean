import Foundations.NumberTheory.AbelianSurfaces.PointCounts.CyclicFreshSites

namespace Foundations.NumberTheory.AbelianSurfaces.CyclicCut
open LocalHecke Matrix PointCounts.GlobalGLn PointCounts.GLOrbitTransport
open PointCounts.GlobalGLn.Challenge ATG ATG.Phase Scalar.Places Scalar.Betti
open NumberField RamanujanBound.Statement Foundations.Logic.Survival
open scoped Classical NumberField.AdeleRing
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
variable {n : ℕ} [NeZero n] (w : LocalHecke.Prime) {S : Finset LocalHecke.Prime}
local notation "Rows" => HeckeConstraint n S
local notation "G" => GL (Fin n) 𝔸[ℚ]
local notation "Steps" => List (CentralStep n S)
local notation "Addr" => Address n S
open Filter Topology
open private archEmbed arch_archEmbed finite_archEmbed finiteEmbed finite_finiteEmbed
  arch_finiteEmbed finiteEmbed_mul continuous_archEmbed continuous_finiteEmbed
  from Foundations.NumberTheory.AbelianSurfaces.PointCounts.GLOrbitTransport

local notation "A" => GL (Fin n) ℝ
local notation "K" => integralLevelGL n


open private secondCountableAdele from Foundations.NumberTheory.AbelianSurfaces.PointCounts.GLOrbitTransport
namespace Individual
local notation "P" => LocalHecke.Prime

structure Pair (n : ℕ) (S : Finset P) where
  row : HeckeConstraint n S
  parents : List (Address n S)
  s : row.Sheet
  t : row.Sheet
  different : s ≠ t
  distinct : (row.p :: primes parents).Nodup

def Pair.y (i : Pair n S) := endAtPath i.parents * point i.row i.s
def Pair.z (i : Pair n S) := endAtPath i.parents * point i.row i.t
def Pair.used (i : Pair n S) := (i.row.p :: primes i.parents).toFinset

theorem Protect.pair {F : Finset P} {c d : Sites n} (h : Protect w S F c d)
    (i : Pair n S) (sub : i.used ⊆ F) (rs : List Rows) :
    signed w rs i.y i.z d = signed w rs i.y i.z c := by
  have e (s : i.row.Sheet) := h (⟨i.row,s⟩::i.parents) i.distinct sub rs
  exact congrArg₂ (· - ·) (e i.s) (e i.t)

theorem Protect.root {F : Finset P} {c d : Sites n} (h : Protect w S F c d)
    (rs : List Rows) :
    (word rs (stage w d)).val 1 = (word rs (stage w c)).val 1 :=
  h [] List.nodup_nil (by simp [primes]) rs

def usedThrough (pick : ℕ → Finset P → Pair n S) : ℕ → Finset P
  | 0 => ∅
  | m+1 => let F := usedThrough pick m
           F ∪ (pick m F).used

omit [NeZero n] in
theorem used_mono (pick : ℕ → Finset P → Pair n S) : Monotone (usedThrough pick) := by
  apply monotone_nat_of_le_succ
  intro m
  rw [usedThrough]
  exact Finset.subset_union_left

omit [NeZero n] in
theorem covered_pair (pick : ℕ → Finset P → Pair n S) {i m : ℕ} (lt : i < m) :
    (pick i (usedThrough pick i)).used ⊆ usedThrough pick m := by
  apply Finset.Subset.trans _ (used_mono pick (show i+1 ≤ m from lt))
  rw [usedThrough]
  exact Finset.subset_union_right

def applyCuts (act : ℕ → Sites n → Sites n) (b : Sites n) : ℕ → Sites n
  | 0 => b
  | m+1 => act m (applyCuts act b m)

abbrev Supply (n : ℕ) [NeZero n] (S : Finset P) (w : P) :=
  {rs : List (HeckeConstraint n S) // ∃ b : Sites n, (word rs (stage w b)).val 1 ≠ 0}

/-- One sequence of distinct primes, chosen before the requested values.
The site family used at depth m retains all earlier signed tests. -/
theorem sequence (hw : w ∈ S) (hn : 1 < n) (rs : ℕ → Supply n S w) :
    ∃ i : ℕ → Pair n S, Function.Injective (fun j => (i j).row.p) ∧
      ∀ v : ℕ → ℂ, ∀ b : ℕ → Sites n, ∃ e : ℕ → Sites n,
        (∀ m, ∀ ts : List Rows,
          (word ts (stage w (e m))).val 1 = (word ts (stage w (b m))).val 1) ∧
        (∀ j m, j < m → signed w (rs j).val (i j).y (i j).z (e m) = v j) ∧
        (∀ ρ : Reader, ∀ j, let f := ρ.field fun m => stage w (e m)
          rawWord (rs j).val f (i j).y - rawWord (rs j).val f (i j).z = v j) := by
  have step (j : ℕ) (F : Finset P) :
      ∃ q : Pair n S, q.row.p ∉ F ∧
        ∀ a b, ∃ d : Sites n, Protect w S F b d ∧ signed w (rs j).val q.y q.z d = a := by
    obtain ⟨c,nz⟩ := (rs j).property
    obtain ⟨r,x,s,t,away,ne,nd,h⟩ := fresh_pin w hw hn F (rs j).val c nz
    exact ⟨⟨r,x,s,t,ne,nd⟩,away,h⟩
  choose pick away can using step
  let F := usedThrough pick
  let i := fun j => pick j (F j)
  have diff {j k : ℕ} (lt : j < k) : (i j).row.p ≠ (i k).row.p := by
    intro eq
    apply away k (F k)
    rw [← show (i j).row.p = (pick k (F k)).row.p from eq]
    apply covered_pair pick lt
    exact List.mem_toFinset.mpr List.mem_cons_self
  refine ⟨i,fun j k eq => le_antisymm (le_of_not_gt fun lt => diff lt eq.symm)
    (le_of_not_gt fun lt => diff lt eq),?_⟩
  intro v b
  choose act keep pinAt using fun j c => can j (F j) (v j) c
  have root (c : Sites n) (m : ℕ) (ts : List Rows) :
      (word ts (stage w (applyCuts act c m))).val 1 = (word ts (stage w c)).val 1 := by
    induction m with
    | zero => rfl
    | succ m ih => exact (Protect.root w (keep m _) ts).trans ih
  have fixed (c : Sites n) (j m : ℕ) (lt : j < m) :
      signed w (rs j).val (i j).y (i j).z (applyCuts act c m) = v j := by
    induction m with
    | zero => exact (Nat.not_lt_zero _ lt).elim
    | succ m ih =>
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ lt) with eq | earlier
      · subst m
        exact pinAt j _
      exact (Protect.pair w (keep m _) (i j) (covered_pair pick earlier) _).trans (ih earlier)
  let e := fun m => applyCuts act (b m) m
  refine ⟨e,fun m => root (b m) m,fun j m lt => fixed (b m) j m lt,?_⟩
  intro ρ j f
  unfold f
  rw [read_word,read_word,← map_sub]
  exact (ρ.agrees (y:=fun _ => v j) (j+1) (fun m hm => fixed (b m) j m hm)).trans (ρ.constant _)

#print axioms sequence
end Individual
end
end Foundations.NumberTheory.AbelianSurfaces.CyclicCut
