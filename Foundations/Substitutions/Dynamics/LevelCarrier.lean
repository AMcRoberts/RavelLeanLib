import Foundations.Logic.CapacityRank
import Foundations.Substitutions.Model.PacketGeometry

/-! # The level-wise linear carrier principle

A shared refinement geometry with changing populations. Histories list the most recent directive
first, so the child of `h` under the directive `a` is `a :: h`. At each history there is a finite
population of realized noncoincident states with exact widths; each permitted directive has its own
rectangular child-count matrix, expansion factor and width transferred to coincidence, linked by the
partition identity `N m + e = β m`. No common incidence matrix, constant population size,
unrestricted directives or common expansion factor is assumed.

The missing capacity of a starting representative along a history obeys
`Δ (a :: h) = β Δ h + N_h e`, with both terms nonnegative: every loss is irreversible and losses do
not cancel. The defect matrix of a level is diagonal with entries `∑ Δ`, so it is singular exactly
when some representative keeps its entire width along every history of that level. The kernels
form a descending chain in the finite root space. Stabilization at minimum nullity gives,
under singularity at every level, one representative that saturates every refinement at once. Its integral
population `ξ h = N_hᵀ e_i` is a compatible carrier: every occupied row retains its entire width,
its exits vanish, and its supports form a nonempty, descendant-closed family of noncoincident
populations. Conversely such a family forces singularity at every level.

The widths lie in any linearly ordered field. History-dependent complete substitution packets on
shared states and lengths form such a geometry, the populations being the realized noncoincident
states and the coincidence exits the coincidence children (`PacketTree.packet_carrier`). With one
packet at every step the principle is the eigenvalue condition on a closed noncoincident class
(`PacketTree.stationary_carrier`). For a finite-state presentation of the directives the elimination of
representatives stabilizes after at most `D = ∑_q |X_q|` strict rounds, so singularity at depth `D`
gives singularity at every depth (`FiniteState.cutoff_det`). -/

namespace Ravel.LevelCarrier

open Finset Matrix

/-- A shared refinement geometry. `A h` are the permitted next directives after the history `h`,
`X h` its realized noncoincident population with widths `m h`, and for a permitted `a`, `N h a i j`
counts the actual children of `i` that are the state `j` of `X (a :: h)`, `β h a` is the expansion
and `e h a i` the width of `i` transferred to coincidence. -/
structure Geometry (D S K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K] where
  A : List D → Finset D
  X : List D → Finset S
  m : List D → S → K
  N : List D → D → S → S → ℕ
  β : List D → D → K
  e : List D → D → S → K
  m_pos : ∀ h, ∀ i ∈ X h, 0 < m h i
  β_pos : ∀ h, ∀ a ∈ A h, 0 < β h a
  e_nonneg : ∀ h, ∀ a ∈ A h, ∀ i ∈ X h, 0 ≤ e h a i
  partition : ∀ h, ∀ a ∈ A h, ∀ i ∈ X h,
    ∑ j ∈ X (a :: h), (N h a i j : K) * m (a :: h) j + e h a i = β h a * m h i

namespace Geometry

variable {D S K : Type*} [DecidableEq D] [DecidableEq S] [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  (G : Geometry D S K)

/-- Every directive of the history is permitted after the preceding ones. -/
def Adm : List D → Prop
  | [] => True
  | a :: h => Adm h ∧ a ∈ G.A h

/-- The child-count matrix of a whole history: the ordered product of the step matrices from the
root, retaining occurrence multiplicities. -/
def path : List D → S → S → ℕ
  | [], i, j => if i = j then 1 else 0
  | a :: h, i, j => ∑ k ∈ G.X h, path h i k * G.N h a k j

/-- The product of the expansion factors along a history. -/
def B : List D → K
  | [] => 1
  | a :: h => B h * G.β h a

/-- The missing capacity of the root representative `i` along the history `h`. -/
def defect (h : List D) (i : S) : K :=
  G.B h * G.m [] i - ∑ j ∈ G.X h, (G.path h i j : K) * G.m h j

/-- The admissible histories of length `n`. -/
def level : ℕ → Finset (List D)
  | 0 => {[]}
  | n + 1 => (level n).biUnion fun h => (G.A h).image (· :: h)

theorem mem_level : ∀ (n : ℕ) (h : List D), h ∈ G.level n ↔ G.Adm h ∧ h.length = n
  | 0, h => by cases h <;> simp [level, Adm]
  | n + 1, [] => by simp [level]
  | n + 1, a :: h => by
    simp only [level, Finset.mem_biUnion, Finset.mem_image, mem_level n, Adm, List.length_cons]
    constructor
    · rintro ⟨h', ⟨adm, len⟩, b, hb, eq⟩
      obtain ⟨rfl, rfl⟩ := List.cons_eq_cons.mp eq
      exact ⟨⟨adm, hb⟩, by omega⟩
    · rintro ⟨⟨adm, ha⟩, len⟩
      exact ⟨h, ⟨adm, by omega⟩, a, ha, rfl⟩

theorem B_pos : ∀ h, G.Adm h → 0 < G.B h
  | [], _ => by simp [B]
  | a :: h, ⟨adm, ha⟩ => by
    simp only [B]
    exact mul_pos (B_pos h adm) (G.β_pos h a ha)

theorem defect_root {i : S} (hi : i ∈ G.X []) : G.defect [] i = 0 := by
  simp [defect, B, path, hi]

/-- **The capacity recursion.** The missing capacity after one more step is the expanded missing
capacity plus the width the occupied population transfers to coincidence. -/
theorem defect_cons (h : List D) {a : D} (ha : a ∈ G.A h) (i : S) :
    G.defect (a :: h) i =
      G.β h a * G.defect h i + ∑ k ∈ G.X h, (G.path h i k : K) * G.e h a k := by
  have step : ∑ j ∈ G.X (a :: h), (G.path (a :: h) i j : K) * G.m (a :: h) j =
      G.β h a * ∑ k ∈ G.X h, (G.path h i k : K) * G.m h k -
        ∑ k ∈ G.X h, (G.path h i k : K) * G.e h a k := by
    simp only [path, Nat.cast_sum, Nat.cast_mul, Finset.sum_mul]
    rw [Finset.sum_comm, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    have p := G.partition h a ha k hk
    have : ∑ j ∈ G.X (a :: h), (G.path h i k : K) * (G.N h a k j : K) * G.m (a :: h) j =
        (G.path h i k : K) * ∑ j ∈ G.X (a :: h), (G.N h a k j : K) * G.m (a :: h) j := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [this, show ∑ j ∈ G.X (a :: h), (G.N h a k j : K) * G.m (a :: h) j =
      G.β h a * G.m h k - G.e h a k by linarith]
    ring
  rw [defect, defect, step]
  simp only [B]
  ring

/-- Every loss is irreversible: the missing capacity never becomes negative. -/
theorem defect_nonneg {i : S} (hi : i ∈ G.X []) : ∀ h, G.Adm h → 0 ≤ G.defect h i
  | [], _ => (G.defect_root hi).ge
  | a :: h, ⟨adm, ha⟩ => by
    rw [G.defect_cons h ha]
    exact add_nonneg (mul_nonneg (G.β_pos h a ha).le (defect_nonneg hi h adm))
      (Finset.sum_nonneg fun k hk => mul_nonneg (Nat.cast_nonneg _) (G.e_nonneg h a ha k hk))

/-- Exact saturation after a step forces exact saturation before it, and no width of the occupied
population is transferred to coincidence at that step. -/
theorem defect_zero_of_cons {i : S} (hi : i ∈ G.X []) {h : List D} (adm : G.Adm h) {a : D}
    (ha : a ∈ G.A h) (z : G.defect (a :: h) i = 0) :
    G.defect h i = 0 ∧ ∀ k ∈ G.X h, G.path h i k ≠ 0 → G.e h a k = 0 := by
  rw [G.defect_cons h ha] at z
  have d0 := G.defect_nonneg hi h adm
  have b := G.β_pos h a ha
  have nn : ∀ k ∈ G.X h, 0 ≤ (G.path h i k : K) * G.e h a k :=
    fun k hk => mul_nonneg (Nat.cast_nonneg _) (G.e_nonneg h a ha k hk)
  have s0 := Finset.sum_nonneg nn
  have bd : G.β h a * G.defect h i = 0 := le_antisymm (by linear_combination z + s0) (mul_nonneg b.le d0)
  refine ⟨(mul_eq_zero.mp bd).resolve_left b.ne', fun k hk ne => ?_⟩
  have sz : ∑ k ∈ G.X h, (G.path h i k : K) * G.e h a k = 0 := le_antisymm (by linear_combination z + mul_nonneg b.le d0) s0
  have := (Finset.sum_eq_zero_iff_of_nonneg nn).mp sz k hk
  exact (mul_eq_zero.mp this).resolve_left (Nat.cast_ne_zero.mpr ne)

open Classical in
/-- The root representatives that keep their entire width along every history of length `n`. -/
noncomputable def sat (n : ℕ) : Finset S :=
  (G.X []).filter fun i => ∀ h ∈ G.level n, G.defect h i = 0

/-- The carrying-capacity defect matrix of the whole level `n`. -/
noncomputable def capacity (n : ℕ) : Matrix (G.X []) (G.X []) K :=
  Matrix.diagonal fun i => ∑ h ∈ G.level n, G.defect h i

theorem capacity_nonneg (n : ℕ) (i : G.X []) : 0 ≤ ∑ h ∈ G.level n, G.defect h i :=
  Finset.sum_nonneg fun h hh => G.defect_nonneg i.2 h ((G.mem_level n h).mp hh).1

theorem capacity_entry_zero_iff (n : ℕ) (i : G.X []) :
    ∑ h ∈ G.level n, G.defect h i = 0 ↔ (i : S) ∈ G.sat n := by
  rw [Finset.sum_eq_zero_iff_of_nonneg fun h hh => G.defect_nonneg i.2 h ((G.mem_level n h).mp hh).1,
    sat, Finset.mem_filter]
  exact ⟨fun z => ⟨i.2, z⟩, fun z => z.2⟩

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- Use the field inverse directly for the diagonal product. -/
private theorem diagonal_product_zero {ι : Type*} [Fintype ι] (d : ι → K) :
    (∏ i, d i) = 0 ↔ ∃ i ∈ Finset.univ, d i = 0 := by
  let _ : Nontrivial K := GroupWithZero.toNontrivial
  let _ : NoZeroDivisors K := ⟨by
    intro a b h
    by_cases ha : a = 0
    · exact Or.inl ha
    exact Or.inr (show b = 0 by
      calc
        b = (a⁻¹ * a) * b := by rw [inv_mul_cancel₀ ha,one_mul]
        _ = 0 := by rw [mul_assoc,h,mul_zero])⟩
  exact Finset.prod_eq_zero_iff

/-- A level is singular exactly when some representative keeps its entire width along every
history of the level. -/
theorem det_capacity_eq_zero_iff (n : ℕ) : (G.capacity n).det = 0 ↔ (G.sat n).Nonempty := by
  rw [capacity, Matrix.det_diagonal, diagonal_product_zero]
  constructor
  · rintro ⟨i, _, z⟩
    exact ⟨i, (G.capacity_entry_zero_iff n i).mp z⟩
  · rintro ⟨i, hi⟩
    have hX : i ∈ G.X [] := (Finset.mem_filter.mp hi).1
    exact ⟨⟨i, hX⟩, Finset.mem_univ _, (G.capacity_entry_zero_iff n ⟨i, hX⟩).mpr hi⟩

/-- A level is regular exactly when its defect matrix is positive definite. -/
theorem regular_iff (n : ℕ) : (∀ i, 0 < G.capacity n i i) ↔ (G.capacity n).det ≠ 0 := by
  simp only [capacity, Matrix.diagonal_apply_eq]
  rw [Matrix.det_diagonal, Ne, diagonal_product_zero]
  constructor
  · rintro pos ⟨i, _, z⟩
    exact (pos i).ne' z
  · intro no i
    exact (G.capacity_nonneg n i).lt_of_ne fun z => no ⟨i, Finset.mem_univ _, z.symm⟩

/-- Over a star-ordered field such as `ℝ` a regular level has a positive definite defect matrix. -/
theorem posDef_capacity_iff [StarRing K] [StarOrderedRing K] (n : ℕ) :
    (G.capacity n).PosDef ↔ (G.capacity n).det ≠ 0 := by
  rw [← G.regular_iff, capacity, Matrix.posDef_diagonal_iff]
  simp only [Matrix.diagonal_apply_eq]

section Tree

variable (extend : ∀ h, G.Adm h → (G.A h).Nonempty)
include extend

theorem sat_succ_subset (n : ℕ) : G.sat (n + 1) ⊆ G.sat n := by
  intro i hi
  obtain ⟨hX, all⟩ := Finset.mem_filter.mp hi
  refine Finset.mem_filter.mpr ⟨hX, fun h hh => ?_⟩
  obtain ⟨adm, len⟩ := (G.mem_level n h).mp hh
  obtain ⟨a, ha⟩ := extend h adm
  have mem : a :: h ∈ G.level (n + 1) := (G.mem_level (n + 1) (a :: h)).mpr ⟨⟨adm, ha⟩, by simp [len]⟩
  exact (G.defect_zero_of_cons hX adm ha (all _ mem)).1

omit extend in
/-- The saturated coordinates span exactly the nullspace of the level
defect matrix, over the original width field. -/
theorem capacity_kernel (n : ℕ) :
    LinearMap.ker (G.capacity n).toLin' =
      Foundations.Logic.CapacityRank.space K {i : G.X [] | i.val ∈ G.sat n} := by
  ext v
  change (G.capacity n) *ᵥ v = 0 ↔ ∀ i : G.X [], i.val ∉ G.sat n → v i = 0
  simp only [capacity,funext_iff,Matrix.mulVec_diagonal,Pi.zero_apply]
  constructor
  · intro h i miss
    exact (mul_eq_zero.mp (h i)).resolve_left (fun z => miss ((G.capacity_entry_zero_iff n i).mp z))
  intro h i
  by_cases live : i.val ∈ G.sat n
  · exact mul_eq_zero_of_left ((G.capacity_entry_zero_iff n i).mpr live) _
  exact mul_eq_zero_of_right _ (h i live)

/-- Irreversible exits give nested kernels. The minimum nullity is
attained at a finite cut and its kernel is common to all later levels. -/
theorem stable_capacity :
    ∃ n, ∀ m ≥ n, LinearMap.ker (G.capacity m).toLin' = LinearMap.ker (G.capacity n).toLin' := by
  let roots := fun n => {i : G.X [] | i.val ∈ G.sat n}
  have anti : Antitone G.sat := antitone_nat_of_succ_le (G.sat_succ_subset extend)
  obtain ⟨n,fixed⟩ := Foundations.Logic.CapacityRank.stabilize roots
    (fun _ _ le _ h => anti le h)
  refine ⟨n,fun m le => ?_⟩
  rw [G.capacity_kernel,G.capacity_kernel]
  exact congrArg (Foundations.Logic.CapacityRank.space K) (fixed m le)

/-- A coordinate in the stabilized nullspace saturates every refinement. -/
theorem common_representative (sing : ∀ n, (G.sat n).Nonempty) :
    ∃ i ∈ G.X [], ∀ n, i ∈ G.sat n := by
  obtain ⟨n,fixed⟩ := G.stable_capacity extend
  obtain ⟨i,hi⟩ := sing n
  have hX : i ∈ G.X [] := (Finset.mem_filter.mp hi).1
  refine ⟨i,hX,fun m => ?_⟩
  rcases le_total m n with le | le
  · exact (antitone_nat_of_succ_le (G.sat_succ_subset extend)) le hi
  have eq := fixed m le
  rw [G.capacity_kernel,G.capacity_kernel] at eq
  exact (Foundations.Logic.CapacityRank.space_le.mp eq.ge) (a := ⟨i,hX⟩) hi


end Tree

/-- The integral carrier population of the representative `i`: `ξ (a :: h) = N h aᵀ ξ h`. -/
def carrier (i : S) (h : List D) (j : S) : ℕ := G.path h i j

theorem carrier_cons (i : S) (h : List D) (a : D) (j : S) :
    G.carrier i (a :: h) j = ∑ k ∈ G.X h, G.carrier i h k * G.N h a k j := rfl

/-- The supports of the carrier. -/
def support (i : S) (h : List D) : Finset S := (G.X h).filter fun j => G.carrier i h j ≠ 0

/-- A nonempty descendant-closed family of noncoincident populations: every occupied state sends
no width to coincidence under any permitted directive, and its actual children are occupied. -/
def Closed (T : List D → Finset S) : Prop :=
  (T []).Nonempty ∧ ∀ h, G.Adm h → T h ⊆ G.X h ∧ (T h).Nonempty ∧
    ∀ a ∈ G.A h, ∀ k ∈ T h, G.e h a k = 0 ∧ ∀ j ∈ G.X (a :: h), G.N h a k j ≠ 0 → j ∈ T (a :: h)

theorem width_of_saturated {i : S} {h : List D} (z : G.defect h i = 0) :
    ∑ j ∈ G.X h, G.m h j * (G.carrier i h j : K) = G.B h * G.m [] i := by
  rw [defect, sub_eq_zero] at z
  rw [z]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

/-- **The singular carrier.** A representative that saturates every refinement gives a compatible
integral population whose supports form a nonempty descendant-closed family of noncoincident
populations, every occupied row retaining its entire width. -/
theorem closed_of_saturated {i : S} (hi : i ∈ G.X []) (all : ∀ h, G.Adm h → G.defect h i = 0) :
    G.Closed (G.support i) := by
  have occupied : ∀ h, G.Adm h → (G.support i h).Nonempty := by
    intro h adm
    by_contra empty
    rw [Finset.not_nonempty_iff_eq_empty, support, Finset.filter_eq_empty_iff] at empty
    have w := G.width_of_saturated (all h adm)
    rw [Finset.sum_eq_zero fun j hj => by simp [not_not.mp (empty hj)]] at w
    exact (mul_pos (G.B_pos h adm) (G.m_pos [] i hi)).ne w
  refine ⟨occupied [] trivial, fun h adm => ⟨Finset.filter_subset _ _, occupied h adm, ?_⟩⟩
  intro a ha k hk
  obtain ⟨kX, kne⟩ := Finset.mem_filter.mp hk
  refine ⟨(G.defect_zero_of_cons hi adm ha (all _ ⟨adm, ha⟩)).2 k kX kne, fun j hj nz => ?_⟩
  refine Finset.mem_filter.mpr ⟨hj, ?_⟩
  rw [carrier_cons]
  exact (Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨k, kX, Nat.mul_pos (Nat.pos_of_ne_zero kne)
    (Nat.pos_of_ne_zero nz)⟩).ne'

/-- A representative whose occupied descendants satisfy the row condition of a family saturates
every refinement, its occupied descendants staying in the family. -/
theorem saturated_of_rows {T : List D → Finset S}
    (rows : ∀ h, G.Adm h → ∀ a ∈ G.A h, ∀ k ∈ T h,
      G.e h a k = 0 ∧ ∀ j ∈ G.X (a :: h), G.N h a k j ≠ 0 → j ∈ T (a :: h))
    {i : S} (iX : i ∈ G.X []) (iT : i ∈ T []) :
    ∀ h, G.Adm h → G.defect h i = 0 ∧ ∀ k ∈ G.X h, G.path h i k ≠ 0 → k ∈ T h
  | [], _ => by
    refine ⟨G.defect_root iX, fun k _ ne => ?_⟩
    have : i = k := by by_contra c; exact ne (by simp [path, c])
    exact this ▸ iT
  | a :: h, ⟨adm, ha⟩ => by
    obtain ⟨z, occ⟩ := saturated_of_rows rows iX iT h adm
    constructor
    · rw [G.defect_cons h ha, z, mul_zero, zero_add]
      refine Finset.sum_eq_zero fun k hk => ?_
      by_cases p : G.path h i k = 0
      · simp [p]
      · rw [(rows h adm a ha k (occ k hk p)).1, mul_zero]
    · intro j hj ne
      simp only [path] at ne
      obtain ⟨k, hk, pk⟩ := Finset.exists_ne_zero_of_sum_ne_zero ne
      obtain ⟨p, n⟩ := mul_ne_zero_iff.mp pk
      exact (rows h adm a ha k (occ k hk p)).2 j hj n

/-- Conversely a nonempty descendant-closed family saturates every refinement from any of its
root states. -/
theorem saturated_of_closed {T : List D → Finset S} (cl : G.Closed T) {i : S} (hi : i ∈ T []) :
    ∀ h, G.Adm h → G.defect h i = 0 ∧ ∀ k ∈ G.X h, G.path h i k ≠ 0 → k ∈ T h :=
  G.saturated_of_rows (fun h adm => (cl.2 h adm).2.2) ((cl.2 [] trivial).1 hi) hi

/-! ### Finite-state directives and the finite cutoff

When the admissible directives, the populations, the child counts and the coincidence exits of a
history depend only on a finite state, the elimination of representatives stabilizes after at most
`D = ∑_q |X_q|` strict rounds, so singularity at depth `D` gives singularity at every depth. The
widths and the expansion factors stay unrestricted. -/

/-- A finite-state presentation of the refinement tree. -/
structure FiniteState (Q : Type*) where
  q : List D → Q
  δ : Q → D → Q
  AQ : Q → Finset D
  XQ : Q → Finset S
  NQ : Q → D → S → S → ℕ
  eQ : Q → D → S → K
  q_cons : ∀ a h, q (a :: h) = δ (q h) a
  A_eq : ∀ h, G.A h = AQ (q h)
  X_eq : ∀ h, G.X h = XQ (q h)
  N_eq : ∀ h, ∀ a ∈ G.A h, ∀ k ∈ G.X h, ∀ j ∈ G.X (a :: h), G.N h a k j = NQ (q h) a k j
  e_eq : ∀ h, ∀ a ∈ G.A h, ∀ k ∈ G.X h, G.e h a k = eQ (q h) a k

namespace FiniteState

variable {G} {Q : Type*} [Fintype Q] (F : G.FiniteState Q)

open Classical in
/-- The states surviving `n` elimination rounds. -/
noncomputable def good : ℕ → Q → Finset S
  | 0, q => F.XQ q
  | n + 1, q => (F.XQ q).filter fun k => ∀ a ∈ F.AQ q, F.eQ q a k = 0 ∧
      ∀ j ∈ F.XQ (F.δ q a), F.NQ q a k j ≠ 0 → j ∈ good n (F.δ q a)

theorem mem_good_succ {n : ℕ} {q : Q} {k : S} : k ∈ F.good (n + 1) q ↔ k ∈ F.XQ q ∧
    ∀ a ∈ F.AQ q, F.eQ q a k = 0 ∧ ∀ j ∈ F.XQ (F.δ q a), F.NQ q a k j ≠ 0 → j ∈ F.good n (F.δ q a) := by
  simp only [good, Finset.mem_filter]

theorem good_succ_subset : ∀ n q, F.good (n + 1) q ⊆ F.good n q
  | 0, _ => fun _ hk => (F.mem_good_succ.mp hk).1
  | n + 1, _ => fun _ hk => by
    obtain ⟨kX, rows⟩ := F.mem_good_succ.mp hk
    exact F.mem_good_succ.mpr ⟨kX, fun a ha =>
      ⟨(rows a ha).1, fun j hj nz => good_succ_subset n _ ((rows a ha).2 j hj nz)⟩⟩

theorem good_stable {n : ℕ} (eq : F.good (n + 1) = F.good n) : ∀ m, F.good (n + m) = F.good n
  | 0 => rfl
  | m + 1 => by
    have ih := good_stable eq m
    have step : ∀ q, F.good (n + m + 1) q = F.good (n + 1) q := by
      intro q
      ext k
      simp only [F.mem_good_succ, ih]
    funext q
    rw [show n + (m + 1) = n + m + 1 from rfl, step, eq]

/-- The number of surviving representatives of the enlarged population. -/
noncomputable def count (n : ℕ) : ℕ := ∑ q, (F.good n q).card

/-- The size `D = ∑_q |X_q|` of the enlarged population. -/
def size : ℕ := ∑ q, (F.XQ q).card

open Foundations.Logic.CapacityRank

/-- Each block is projected in its original coordinate space. -/
def activeAt (n : ℕ) (q : Q) : Set ↥(F.XQ q) :=
  {i | i.val ∈ F.good n q}

noncomputable def rankAt (n : ℕ) (q : Q) :=
  Foundations.Logic.CapacityRank.rank (F.activeAt n q)

theorem count_rank (n : ℕ) : F.count n = ∑ q, F.rankAt n q := by
  refine Finset.sum_congr rfl fun q _ => ?_
  have sub : F.good n q ⊆ F.XQ q := by
    cases n with
    | zero => exact Finset.Subset.refl _
    | succ d => exact fun _ h => (F.mem_good_succ.mp h).1
  have eq : (F.XQ q).filter (fun j => j ∈ F.good n q) = F.good n q :=
    Finset.ext fun j => Finset.mem_filter.trans ⟨And.right,fun h => ⟨sub h,h⟩⟩
  let _ : DecidableEq ↥(F.XQ q) := Classical.typeDecidableEq _
  rw [rankAt,Foundations.Logic.CapacityRank.rank,projector,Matrix.trace_diagonal]
  calc
    _ = ∑ _j ∈ (F.XQ q).filter (fun j => j ∈ F.good n q), (1 : ℕ) := by
      rw [eq,Finset.sum_const_nat (fun _ _ => rfl),mul_one]
    _ = _ := by
      rw [Finset.sum_filter,← Finset.sum_attach]
      classical
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hit : j.val ∈ F.good n q
      · rw [if_pos hit,if_pos (show j ∈ F.activeAt n q from hit)]
      rw [if_neg hit,if_neg (show j ∉ F.activeAt n q from hit)]

theorem count_lt {n : ℕ} (ne : F.good (n + 1) ≠ F.good n) : F.count (n + 1) < F.count n := by
  have sub (q : Q) : F.activeAt (n+1) q ⊆ F.activeAt n q :=
    fun _ h => F.good_succ_subset n q h
  rw [F.count_rank,F.count_rank]
  refine Finset.sum_lt_sum (fun q _ => Foundations.Logic.CapacityRank.rank_mono (sub q)) ?_
  obtain ⟨q,hq⟩ := Function.ne_iff.mp ne
  refine ⟨q,Finset.mem_univ _,lt_of_not_ge fun le => ?_⟩
  have same := eq_of_rank (sub q) le
  refine hq (Finset.Subset.antisymm (F.good_succ_subset n q) ?_)
  intro i hi
  have mem : i ∈ F.XQ q := by
    cases n with
    | zero => exact hi
    | succ d => exact (F.mem_good_succ.mp hi).1
  exact (show (⟨i,mem⟩ : ↥(F.XQ q)) ∈ F.activeAt (n+1) q from same.ge hi)

/-- The elimination stabilizes after at most `D` strict rounds. -/
theorem good_fixed : F.good (F.size + 1) = F.good F.size := by
  by_contra ne
  have strict : ∀ n ≤ F.size, F.good (n + 1) ≠ F.good n := by
    intro n hn eq
    apply ne
    have h1 := F.good_stable eq (F.size + 1 - n)
    have h2 := F.good_stable eq (F.size - n)
    rw [show n + (F.size + 1 - n) = F.size + 1 by omega] at h1
    rw [show n + (F.size - n) = F.size by omega] at h2
    rw [h1, h2]
  have bound : ∀ n ≤ F.size + 1, F.count n + n ≤ F.size := by
    intro n
    induction n with
    | zero => intro _; exact le_of_eq rfl
    | succ n ih =>
      intro hn
      have := F.count_lt (strict n (by omega))
      have := ih (by omega)
      omega
  have := bound (F.size + 1) le_rfl
  omega

/-- A representative saturating every history of length at most `n` survives `n` rounds. -/
theorem good_of_sat {i : S} (iX : i ∈ G.X []) {n : ℕ} (all : ∀ m ≤ n, i ∈ G.sat m) :
    i ∈ F.good n (F.q []) := by
  have key : ∀ r h, G.Adm h → h.length + r = n → ∀ k ∈ G.X h, G.path h i k ≠ 0 →
      k ∈ F.good r (F.q h) := by
    intro r
    induction r with
    | zero =>
      intro h _ _ k hk _
      rw [F.X_eq] at hk
      exact hk
    | succ r ih =>
      intro h adm len k hk p
      have ha' : ∀ a ∈ F.AQ (F.q h), a ∈ G.A h := fun a ha => by rw [F.A_eq]; exact ha
      refine F.mem_good_succ.mpr ⟨by rw [← F.X_eq]; exact hk, fun a ha => ?_⟩
      have sat := (Finset.mem_filter.mp (all (h.length + 1) (by omega))).2 (a :: h)
        ((G.mem_level _ _).mpr ⟨⟨adm, ha' a ha⟩, rfl⟩)
      have zero := G.defect_zero_of_cons iX adm (ha' a ha) sat
      refine ⟨by rw [← F.e_eq h a (ha' a ha) k hk]; exact zero.2 k hk p, fun j hj nz => ?_⟩
      have hj' : j ∈ G.X (a :: h) := by rw [F.X_eq, F.q_cons]; exact hj
      have nz' : G.N h a k j ≠ 0 := by rw [F.N_eq h a (ha' a ha) k hk j hj']; exact nz
      rw [← F.q_cons]
      refine ih (a :: h) ⟨adm, ha' a ha⟩ (by simp only [List.length_cons]; omega) j hj' ?_
      simp only [path]
      exact (Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨k, hk,
        Nat.mul_pos (Nat.pos_of_ne_zero p) (Nat.pos_of_ne_zero nz')⟩).ne'
  exact key n [] trivial (by simp) i iX (by simp [path])

section Cutoff

variable (extend : ∀ h, G.Adm h → (G.A h).Nonempty)
include extend

/-- A representative saturating every history of length `D` saturates every refinement. -/
theorem finite_cutoff {i : S} (iX : i ∈ G.X []) (sat : i ∈ G.sat F.size) :
    ∀ h, G.Adm h → G.defect h i = 0 := by
  have anti : Antitone G.sat := antitone_nat_of_succ_le (G.sat_succ_subset extend)
  have g := F.good_of_sat iX fun m hm => anti hm sat
  refine fun h adm => (G.saturated_of_rows (T := fun h => F.good F.size (F.q h)) ?_ iX g h adm).1
  intro h _ a ha k hk
  have hk' : k ∈ F.good (F.size + 1) (F.q h) := by rw [F.good_fixed]; exact hk
  obtain ⟨kX, rows⟩ := F.mem_good_succ.mp hk'
  have ha' : a ∈ F.AQ (F.q h) := by rw [← F.A_eq]; exact ha
  have kX' : k ∈ G.X h := by rw [F.X_eq]; exact kX
  refine ⟨by rw [F.e_eq h a ha k kX']; exact (rows a ha').1, fun j hj nz => ?_⟩
  show j ∈ F.good F.size (F.q (a :: h))
  have hj' : j ∈ F.XQ (F.δ (F.q h) a) := by rw [← F.q_cons, ← F.X_eq]; exact hj
  rw [F.q_cons]
  exact (rows a ha').2 j hj' (by rw [← F.N_eq h a ha k kX' j hj]; exact nz)

/-- **The finite cutoff.** If the shared level of depth `D = ∑_q |X_q|` is singular, every shared
level is singular. -/
theorem cutoff_det (z : (G.capacity F.size).det = 0) : ∀ n, (G.capacity n).det = 0 := by
  obtain ⟨i, hi⟩ := (G.det_capacity_eq_zero_iff _).mp z
  have iX := (Finset.mem_filter.mp hi).1
  have all := F.finite_cutoff extend iX hi
  exact fun n => (G.det_capacity_eq_zero_iff n).mpr
    ⟨i, Finset.mem_filter.mpr ⟨iX, fun h hh => all h ((G.mem_level n h).mp hh).1⟩⟩

end Cutoff

end FiniteState

/-- **The level-wise linear carrier principle.** On a refinement tree in which every admissible
history continues: every level is singular exactly when one starting representative saturates every
refinement, exactly when a compatible integral carrier population keeps the full width
`m_hᵀ ξ_h = B_h m_∅(i)` along every admissible history, exactly when a nonempty descendant-closed
family of noncoincident populations exists. Otherwise some level is regular: every diagonal entry of its defect matrix is positive, which
over `ℝ` is positive definiteness (`posDef_capacity_iff`). -/
theorem level_carrier (extend : ∀ h, G.Adm h → (G.A h).Nonempty) :
    ((∀ n, (G.capacity n).det = 0) ↔ ∃ i ∈ G.X [], ∀ h, G.Adm h → G.defect h i = 0) ∧
    ((∃ i ∈ G.X [], ∀ h, G.Adm h → G.defect h i = 0) ↔
      ∃ i ∈ G.X [], (∀ h a j, G.carrier i (a :: h) j = ∑ k ∈ G.X h, G.carrier i h k * G.N h a k j) ∧
        ∀ h, G.Adm h → ∑ j ∈ G.X h, G.m h j * (G.carrier i h j : K) = G.B h * G.m [] i) ∧
    ((∃ i ∈ G.X [], ∀ h, G.Adm h → G.defect h i = 0) ↔ ∃ T, G.Closed T) ∧
    ((∃ n, ∀ i, 0 < G.capacity n i i) ↔ ¬ ∀ n, (G.capacity n).det = 0) := by
  refine ⟨⟨fun sing => ?_, fun ⟨i, hi, all⟩ n => ?_⟩, ⟨fun ⟨i, hi, all⟩ => ?_, fun ⟨i, hi, _, w⟩ => ?_⟩,
    ⟨fun ⟨i, hi, all⟩ => ⟨_, G.closed_of_saturated hi all⟩, fun ⟨T, cl⟩ => ?_⟩, ?_⟩
  · obtain ⟨i, hi, every⟩ := G.common_representative extend fun n => (G.det_capacity_eq_zero_iff n).mp (sing n)
    exact ⟨i, hi, fun h adm => (Finset.mem_filter.mp (every h.length)).2 h ((G.mem_level _ h).mpr ⟨adm, rfl⟩)⟩
  · exact (G.det_capacity_eq_zero_iff n).mpr ⟨i, Finset.mem_filter.mpr ⟨hi, fun h hh =>
      all h ((G.mem_level n h).mp hh).1⟩⟩
  · exact ⟨i, hi, fun _ _ _ => rfl, fun h adm => G.width_of_saturated (all h adm)⟩
  · refine ⟨i, hi, fun h adm => ?_⟩
    rw [defect, sub_eq_zero, ← w h adm]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  · obtain ⟨i, hi⟩ := cl.1
    exact ⟨i, (cl.2 [] trivial).1 hi, fun h adm => (G.saturated_of_closed cl hi h adm).1⟩
  · constructor
    · rintro ⟨n, pd⟩ all
      exact (G.regular_iff n).mp pd (all n)
    · intro no
      push Not at no
      obtain ⟨n, nz⟩ := no
      exact ⟨n, (G.regular_iff n).mpr nz⟩

end Geometry

/-! ## The substitution packet geometry

A family of complete indexed overlap packets, one for every history and permitted directive, on the
same normalized states with the same tile lengths: the substitution words, the child counts and the
expansion may change at every step. The population of a history is the set of realized
noncoincident states, starting from a root population; the width transferred to coincidence is the
exact mass of the coincidence children, so the partition identity is `CompletePacket.overlap_partition`
split along coincidence. -/

section Packets

open Foundations.Substitutions.Model PairedOccurrenceEnumeration

/-- History-dependent complete packets on shared states and lengths, with admissible directives
`A` and a noncoincident root population. -/
structure PacketTree (D Label Node K : Type*) [DecidableEq Label] [Fintype Node] [DecidableEq Node]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K] where
  base : CompletePacket Label Node K
  packet : List D → D → CompletePacket Label Node K
  A : List D → Finset D
  root : Finset Node
  root_nc : ∀ i ∈ root, base.coincidence i = false
  state_eq : ∀ h a, (packet h a).state = base.state
  length_eq : ∀ h a, (packet h a).system.length = base.system.length

namespace PacketTree

variable {D Label Node K : Type*} [DecidableEq D] [DecidableEq Label] [Fintype Node]
  [DecidableEq Node] [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  (P : PacketTree D Label Node K)

theorem mass_eq (h : List D) (a : D) : (P.packet h a).mass = P.base.mass := by
  funext i
  simp only [CompletePacket.mass, stateMass, P.state_eq, P.length_eq]

theorem coincidence_eq (h : List D) (a : D) : (P.packet h a).coincidence = P.base.coincidence := by
  funext i
  simp only [CompletePacket.coincidence, P.state_eq]

/-- The realized noncoincident population of a history. -/
def population : List D → Finset Node
  | [] => P.root
  | a :: h => Finset.univ.filter fun j => P.base.coincidence j = false ∧
      ∃ k ∈ population h, (P.packet h a).countMatrix k j ≠ 0

/-- The exact width transferred to coincidence: the mass of the coincidence children. -/
def exit (h : List D) (a : D) (i : Node) : K :=
  ∑ j ∈ Finset.univ.filter (fun j => ¬ P.base.coincidence j = false),
    ((P.packet h a).countMatrix i j : K) * P.base.mass j

theorem population_nc : ∀ (h : List D), ∀ i ∈ P.population h, P.base.coincidence i = false
  | [], i, hi => P.root_nc i hi
  | _ :: _, _, hi => (Finset.mem_filter.mp hi).2.1

/-- No width is transferred to coincidence exactly when there is no coincidence child. -/
theorem exit_eq_zero_iff (h : List D) (a : D) (i : Node) :
    P.exit h a i = 0 ↔ ∀ j, ¬ P.base.coincidence j = false → (P.packet h a).countMatrix i j = 0 := by
  rw [exit, Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
    mul_nonneg (Nat.cast_nonneg _) (P.base.mass_positive j).le]
  refine ⟨fun z j c => ?_, fun z j hj => ?_⟩
  · have := z j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, c⟩)
    exact Nat.cast_eq_zero.mp ((mul_eq_zero.mp this).resolve_right (P.base.mass_positive j).ne')
  · rw [z j (Finset.mem_filter.mp hj).2, Nat.cast_zero, zero_mul]

/-- The refinement geometry of the packet tree. -/
def geometry : Geometry D Node K where
  A := P.A
  X := P.population
  m _ := P.base.mass
  N h a := (P.packet h a).countMatrix
  β h a := (P.packet h a).system.beta
  e := P.exit
  m_pos _ i _ := P.base.mass_positive i
  β_pos h a _ := zero_lt_one.trans_le (P.packet h a).one_le_beta
  e_nonneg _ _ _ _ _ :=
    Finset.sum_nonneg fun j _ => mul_nonneg (Nat.cast_nonneg _) (P.base.mass_positive j).le
  partition h a _ i hi := by
    show ∑ j ∈ P.population (a :: h), ((P.packet h a).countMatrix i j : K) * P.base.mass j +
      P.exit h a i = (P.packet h a).system.beta * P.base.mass i
    have row := (P.packet h a).complete_mass_row i
    rw [P.mass_eq] at row
    rw [← row, exit, ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun j => P.base.coincidence j = false)]
    congr 1
    refine Finset.sum_subset (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (Finset.mem_filter.mp hj).2.1⟩) fun j hj out => ?_
    by_cases c : (P.packet h a).countMatrix i j = 0
    · rw [c, Nat.cast_zero, zero_mul]
    · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2, i, hi, c⟩) out

/-- **The level-wise linear carrier principle for substitution packets.** For history-dependent
complete packets on shared states and lengths, along any admissible directive language in which
every admissible history continues, the conclusions of `Geometry.level_carrier` hold for the
realized noncoincident populations, the coincidence exits being exactly the coincidence children
(`exit_eq_zero_iff`). -/
theorem packet_carrier (extend : ∀ h, P.geometry.Adm h → (P.A h).Nonempty) :
    ((∀ n, (P.geometry.capacity n).det = 0) ↔
      ∃ i ∈ P.root, ∀ h, P.geometry.Adm h → P.geometry.defect h i = 0) ∧
    ((∃ i ∈ P.root, ∀ h, P.geometry.Adm h → P.geometry.defect h i = 0) ↔
      ∃ i ∈ P.root, (∀ h a j, P.geometry.carrier i (a :: h) j =
          ∑ k ∈ P.population h, P.geometry.carrier i h k * (P.packet h a).countMatrix k j) ∧
        ∀ h, P.geometry.Adm h → ∑ j ∈ P.population h, P.base.mass j * (P.geometry.carrier i h j : K) =
          P.geometry.B h * P.base.mass i) ∧
    ((∃ i ∈ P.root, ∀ h, P.geometry.Adm h → P.geometry.defect h i = 0) ↔ ∃ T, P.geometry.Closed T) ∧
    ((∃ n, ∀ i, 0 < P.geometry.capacity n i i) ↔ ¬ ∀ n, (P.geometry.capacity n).det = 0) :=
  P.geometry.level_carrier extend

/-! ### The stationary case

One packet at every step. The level-wise principle becomes the eigenvalue condition: every level is
singular exactly when a closed class of noncoincident states meets the root population, and on a
closed class the count matrix carries the exact masses as an eigenvector of eigenvalue `β`. -/

/-- A single packet acting at every step. -/
def stationary (C : CompletePacket Label Node K) (R : Finset Node)
    (Rnc : ∀ i ∈ R, C.coincidence i = false) : PacketTree Unit Label Node K where
  base := C
  packet _ _ := C
  A _ := Finset.univ
  root := R
  root_nc := Rnc
  state_eq _ _ := rfl
  length_eq _ _ := rfl

/-- A class of noncoincident states containing every actual child of its members. -/
def ClosedClass (C : CompletePacket Label Node K) (S : Finset Node) : Prop :=
  ∀ k ∈ S, C.coincidence k = false ∧ ∀ j, C.countMatrix k j ≠ 0 → j ∈ S

theorem class_eigen (C : CompletePacket Label Node K) {S : Finset Node} (cl : ClosedClass C S) :
    ∀ k ∈ S, ∑ j ∈ S, (C.countMatrix k j : K) * C.mass j = C.system.beta * C.mass k := by
  intro k hk
  rw [← C.complete_mass_row k]
  refine Finset.sum_subset (Finset.subset_univ _) fun j _ out => ?_
  by_cases c : C.countMatrix k j = 0
  · rw [c, Nat.cast_zero, zero_mul]
  · exact absurd ((cl k hk).2 j c) out

theorem stationary_adm (C : CompletePacket Label Node K) (R : Finset Node)
    (Rnc : ∀ i ∈ R, C.coincidence i = false) : ∀ h, (stationary C R Rnc).geometry.Adm h
  | [] => trivial
  | _ :: h => ⟨stationary_adm C R Rnc h, Finset.mem_univ _⟩

theorem saturated_of_class (C : CompletePacket Label Node K) (R : Finset Node)
    (Rnc : ∀ i ∈ R, C.coincidence i = false) {S : Finset Node} (cl : ClosedClass C S) {i : Node}
    (iR : i ∈ R) (iS : i ∈ S) : ∀ h, (stationary C R Rnc).geometry.defect h i = 0 ∧
      ∀ k, (stationary C R Rnc).geometry.path h i k ≠ 0 → k ∈ S
  | [] => by
    refine ⟨(stationary C R Rnc).geometry.defect_root iR, fun k ne => ?_⟩
    by_cases e : i = k
    · exact e ▸ iS
    · simp [Geometry.path, e] at ne
  | a :: h => by
    obtain ⟨z, occ⟩ := saturated_of_class C R Rnc cl iR iS h
    constructor
    · rw [(stationary C R Rnc).geometry.defect_cons h (Finset.mem_univ a), z, mul_zero, zero_add]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases p : (stationary C R Rnc).geometry.path h i k = 0
      · simp [p]
      · have e0 : (stationary C R Rnc).geometry.e h a k = 0 :=
          ((stationary C R Rnc).exit_eq_zero_iff h a k).mpr fun j coin =>
            Classical.byContradiction fun c => coin (cl j ((cl k (occ k p)).2 j c)).1
        rw [e0, mul_zero]
    · intro j ne
      simp only [Geometry.path] at ne
      obtain ⟨k, _, pk⟩ := Finset.exists_ne_zero_of_sum_ne_zero ne
      obtain ⟨p, c⟩ := mul_ne_zero_iff.mp pk
      exact (cl k (occ k p)).2 j c

/-- **The stationary carrier principle.** For one complete packet and a noncoincident root
population, every level is singular exactly when a closed noncoincident class meets the root, and on
every closed class the exact masses are an eigenvector of the count matrix with eigenvalue `β`. -/
theorem stationary_carrier (C : CompletePacket Label Node K) (R : Finset Node)
    (Rnc : ∀ i ∈ R, C.coincidence i = false) :
    ((∀ n, ((stationary C R Rnc).geometry.capacity n).det = 0) ↔
      ∃ S, ClosedClass C S ∧ ∃ i ∈ R, i ∈ S) ∧
    ∀ S, ClosedClass C S →
      ∀ k ∈ S, ∑ j ∈ S, (C.countMatrix k j : K) * C.mass j = C.system.beta * C.mass k := by
  classical
  set P := stationary C R Rnc with hP
  have main := P.geometry.level_carrier fun _ _ => Finset.univ_nonempty
  refine ⟨⟨fun sing => ?_, fun ⟨S, cl, i, iR, iS⟩ =>
    main.1.mpr ⟨i, iR, fun h _ => (saturated_of_class C R Rnc cl iR iS h).1⟩⟩,
    fun S cl => class_eigen C cl⟩
  obtain ⟨i, iR, all⟩ := main.1.mp sing
  have T := P.geometry.closed_of_saturated iR all
  refine ⟨Finset.univ.filter fun k => ∃ h, k ∈ P.geometry.support i h, fun k hk => ?_, i, iR,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, [], ?_⟩⟩
  · obtain ⟨h, kh⟩ := (Finset.mem_filter.mp hk).2
    obtain ⟨sub, _, rows⟩ := T.2 h (stationary_adm C R Rnc h)
    have kX : k ∈ P.population h := sub kh
    obtain ⟨e0, child⟩ := rows () (Finset.mem_univ _) k kh
    refine ⟨P.population_nc h k kX, fun j c => Finset.mem_filter.mpr ⟨Finset.mem_univ _, () :: h,
      child j ?_ c⟩⟩
    show j ∈ P.population (() :: h)
    simp only [population, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨Classical.byContradiction fun coin => c ((P.exit_eq_zero_iff h () k).mp e0 j coin), k,
      kX, c⟩
  · refine Finset.mem_filter.mpr ⟨iR, ?_⟩
    simp [Geometry.carrier, Geometry.path]

end PacketTree

end Packets

end Ravel.LevelCarrier

#print axioms Ravel.LevelCarrier.Geometry.level_carrier
#print axioms Ravel.LevelCarrier.PacketTree.packet_carrier
#print axioms Ravel.LevelCarrier.PacketTree.stationary_carrier
#print axioms Ravel.LevelCarrier.Geometry.FiniteState.cutoff_det

#print axioms Ravel.LevelCarrier.Geometry.stable_capacity
#print axioms Ravel.LevelCarrier.Geometry.common_representative
