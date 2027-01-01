import Foundations.NumberTheory.AbelianSurfaces.PointCounts.CyclicSiteTracks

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

theorem combine_words {I : Type} [Fintype I] (b : I → Sites n) (a : ℂ)
    (ts : List Rows) (z : G) :
    (word ts (stage w (a • ∑ i, b i))).val z =
      a * ∑ i, (word ts (stage w (b i))).val z := by
  have eq : stage w (∑ i, b i) = ∑ i, stage w (b i) := by
    apply Subtype.ext
    funext x
    simp only [Submodule.coe_sum,Finset.sum_apply,stage_linear,map_sum]
  rw [stage_smul,eq,map_smul,map_sum,Submodule.coe_smul_of_tower,Submodule.coe_sum,
    Pi.smul_apply,smul_eq_mul,Finset.sum_apply]

/-- Transport each indexed term to one selected child. All earlier
protected paths retain their individual readings for every word. -/
theorem align (hw : w ∈ S) (F : Finset P) (r : Rows) (away : r.p ∉ F)
    (s : r.Sheet) (b : Sites n) :
    ∃ e : Sites n, Protect w S F b e ∧ ∀ ts : List Rows,
      (word ts (stage w e)).val (point r s) =
      (word (r :: ts) (stage w b)).val 1 / r.degree := by
  let _ := localSheetsGLFintype r.p n r.j r.hj
  choose g fix dg hit using fun t => deep_move w r (fun h => r.hp (h.symm ▸ hw)) F away s t
  let B := fun t => rotateSites (g t) b
  refine ⟨(r.degree : ℂ)⁻¹ • ∑ t, B t,?_,?_⟩
  · intro x nd sub ts
    have keep (t : r.Sheet) : (word ts (stage w (B t))).val (endAtPath x) =
        (word ts (stage w b)).val (endAtPath x) :=
      safe_rotation w hw _ (dg t) b F (fix t) x nd sub ts
    rw [combine_words]
    simp_rw [keep]
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    exact inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr r.degree_pos.ne') _
  intro ts
  have rot (t : r.Sheet) : (word ts (stage w (B t))).val (point r s) =
      (word ts (stage w b)).val (point r t) := by
    have h := rotate_child w hw (g t) (dg t) b ts r [] (by simp [primes])
      (by intro p hp; simp [primes] at hp) s
    rwa [endAtPath,one_mul,one_mul,hit] at h
  rw [combine_words]
  simp_rw [rot]
  rw [word,LinearMap.comp_apply,read_sheets,div_eq_inv_mul]
  simp only [one_mul]
  rfl

/-- An infinite sequence of child positions selected independently
of the equation. The continuation word is unrestricted. -/
theorem common_steps (hw : w ∈ S) (hn : 1 < n) (initial : Finset P)
    (b : ℕ → Sites n) :
    ∃ (i : ℕ → Pair n S) (e : ℕ → Sites n),
      Function.Injective (fun j => (i j).row.p) ∧
      (∀ m, Protect w S initial (b m) (e m)) ∧
      ∀ j m, j < m → ∀ ts : List Rows,
        (word ts (stage w (e m))).val (i j).y =
        (word ((i j).row :: ts) (stage w (b m))).val 1 / (i j).row.degree := by
  obtain ⟨_,c,_,live,_⟩ := survival (n:=n) w hw
  have step (j : ℕ) (F : Finset P) :
      ∃ i : Pair n S, i.row.p ∉ initial ∪ F ∧
        ∀ b : Sites n, ∃ e : Sites n, Protect w S (initial ∪ F) b e ∧ ∀ ts : List Rows,
          (word ts (stage w e)).val i.y = (word (i.row :: ts) (stage w b)).val 1 / i.row.degree := by
    obtain ⟨r,_,s,t,away,ne,_,_⟩ := fresh_pin w hw hn (initial ∪ F) [] (c j) ((live j).2.trans_ne one_ne_zero)
    let i : Pair n S := ⟨r,[],s,t,ne,by simp [primes]⟩
    refine ⟨i,away,fun b => ?_⟩
    simpa only [i,Pair.y,endAtPath,one_mul] using align w hw (initial ∪ F) r away s b
  choose pick away can using step
  let F := usedThrough pick
  let i := fun j => pick j (F j)
  have diff {j k : ℕ} (lt : j < k) : (i j).row.p ≠ (i k).row.p := by
    intro eq
    apply away k (F k)
    rw [← show (i j).row.p = (pick k (F k)).row.p from eq]
    apply Finset.mem_union_right
    apply covered_pair pick lt
    exact List.mem_toFinset.mpr List.mem_cons_self
  choose act keep hit using fun j c => can j (F j) c
  have prior (c : Sites n) (m : ℕ) : Protect w S initial c (applyCuts act c m) := by
    induction m with
    | zero => exact fun _ _ _ _ => rfl
    | succ m ih =>
      intro x nd sub ts
      exact (keep m _ x nd (Finset.Subset.trans sub Finset.subset_union_left) ts).trans
        (ih x nd sub ts)
  have fixed (c : Sites n) (j m : ℕ) (lt : j < m) (ts : List Rows) :
      (word ts (stage w (applyCuts act c m))).val (i j).y =
        (word ((i j).row :: ts) (stage w c)).val 1 / (i j).row.degree := by
    induction m with
    | zero => exact (Nat.not_lt_zero _ lt).elim
    | succ m ih =>
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ lt) with eq | earlier
      · subst m
        exact (hit j _ ts).trans (congrArg (· / ((i j).row.degree : ℂ))
          (Protect.root w (prior c j) ((i j).row :: ts)))
      exact (Protect.left w (i j) (keep m _)
        (Finset.Subset.trans (covered_pair pick earlier) Finset.subset_union_right)
        ts).trans (ih earlier)
  exact ⟨i,fun m => applyCuts act (b m) m,
    fun j k eq => le_antisymm (le_of_not_gt fun lt => diff lt eq.symm)
      (le_of_not_gt fun lt => diff lt eq),
    fun m => prior (b m) m,fun j m lt => fixed (b m) j m lt⟩

#print axioms common_steps
end Individual
end
end Foundations.NumberTheory.AbelianSurfaces.CyclicCut
