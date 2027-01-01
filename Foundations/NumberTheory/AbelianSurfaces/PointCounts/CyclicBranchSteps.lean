import Foundations.NumberTheory.AbelianSurfaces.PointCounts.CyclicCommonLaws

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

/-- Transport each indexed term to one selected child. All earlier
protected paths retain their individual readings for every word. -/
theorem align_path (hw : w ∈ S) (F : Finset P) (r : Rows) (away : r.p ∉ F)
    (s : r.Sheet) (b : Sites n) :
    ∃ e : Sites n, Protect w S F b e ∧
    ∀ x : List Addr, (primes x).Nodup → (primes x).toFinset ⊆ F → ∀ ts : List Rows,
      (word ts (stage w e)).val (endAtPath x * point r s) =
      (word (r :: ts) (stage w b)).val (endAtPath x) / r.degree := by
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
  intro x nd sub ts
  have dist : (r.p :: primes x).Nodup := List.nodup_cons.mpr
    ⟨fun h => away (sub (List.mem_toFinset.mpr h)),nd⟩
  have rot (t : r.Sheet) : (word ts (stage w (B t))).val (endAtPath x * point r s) =
      (word ts (stage w b)).val (endAtPath x * point r t) := by
    have h := rotate_child w hw (g t) (dg t) b ts r x dist
      (fun p hp => fix t p (sub hp)) s
    rwa [hit] at h
  rw [combine_words]
  simp_rw [rot]
  rw [word,LinearMap.comp_apply,read_sheets,div_eq_inv_mul]
  rfl


def branch (i : ℕ → Pair n S) (take : ℕ → Bool) : ℕ → List Addr
  | 0 => []
  | j+1 =>
    let x := branch i take j
    if take j then ⟨(i j).row,(i j).s⟩ :: x else x

/-- Each subset of the selected primes gives a compatible branch, and
all of the branches use the same coefficients. -/
theorem branch_steps (hw : w ∈ S) (hn : 1 < n) (initial : Finset P)
    (b : ℕ → Sites n) :
    ∃ (i : ℕ → Pair n S) (e : ℕ → Sites n),
      Function.Injective (fun j => (i j).row.p) ∧
      (∀ m, Protect w S initial (b m) (e m)) ∧
      ∀ (take : ℕ → Bool) (j m : ℕ), j ≤ m → ∀ ts : List Rows,
        let x := branch i take j
        (word ts (stage w (e m))).val (endAtPath x) =
        (word (ancestor x ++ ts) (stage w (b m))).val 1 / volume x := by
  obtain ⟨_,c,_,live,_⟩ := survival (n:=n) w hw
  have step (j : ℕ) (F : Finset P) :
      ∃ i : Pair n S, i.row.p ∉ initial ∪ F ∧
        ∀ b : Sites n, ∃ e : Sites n, Protect w S (initial ∪ F) b e ∧
          ∀ x : List Addr, (primes x).Nodup → (primes x).toFinset ⊆ initial ∪ F →
          ∀ ts : List Rows,
          (word ts (stage w e)).val (endAtPath x * point i.row i.s) = (word (i.row :: ts) (stage w b)).val (endAtPath x) / i.row.degree := by
    obtain ⟨r,_,s,t,away,ne,_,_⟩ := fresh_pin w hw hn (initial ∪ F) [] (c j) ((live j).2.trans_ne one_ne_zero)
    let i : Pair n S := ⟨r,[],s,t,ne,by simp [primes]⟩
    refine ⟨i,away,fun b => ?_⟩
    exact align_path w hw (initial ∪ F) r away s b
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

  have shape (take : ℕ → Bool) (j : ℕ) :
      (primes (branch i take j)).Nodup ∧ (primes (branch i take j)).toFinset ⊆ F j := by
    induction j with
    | zero => simp [branch,primes]
    | succ j ih =>
      have sub : F j ⊆ F (j+1) := used_mono pick (Nat.le_succ j)
      rw [branch]
      split
      · change ((i j).row.p :: primes (branch i take j)).Nodup ∧
          ((i j).row.p :: primes (branch i take j)).toFinset ⊆ F (j+1)
        refine ⟨List.nodup_cons.mpr ⟨fun h => away j (F j)
          (Finset.mem_union_right _ (ih.2 (List.mem_toFinset.mpr h))),ih.1⟩,?_⟩
        rw [List.toFinset_cons]
        apply Finset.insert_subset
        · apply covered_pair pick (Nat.lt_succ_self j)
          exact List.mem_toFinset.mpr List.mem_cons_self
        exact Finset.Subset.trans ih.2 sub
      exact ⟨ih.1,Finset.Subset.trans ih.2 sub⟩
  have fixed (c : Sites n) (take : ℕ → Bool) (j m : ℕ) (le : j ≤ m) (ts : List Rows) :
      let x := branch i take j
      (word ts (stage w (applyCuts act c m))).val (endAtPath x) =
        (word (ancestor x ++ ts) (stage w c)).val 1 / volume x := by
    induction m generalizing j ts with
    | zero =>
      obtain rfl := Nat.eq_zero_of_le_zero le
      simp only [branch,applyCuts,endAtPath,ancestor,List.nil_append,volume,div_one]
    | succ m ih =>
      have skip (k : ℕ) (sub : k ≤ m) :
          (word ts (stage w (applyCuts act c (m+1)))).val (endAtPath (branch i take k)) =
          (word (ancestor (branch i take k) ++ ts) (stage w c)).val 1 / volume (branch i take k) :=
        (keep m _ _ (shape take k).1 (Finset.Subset.trans
          (Finset.Subset.trans (shape take k).2 (used_mono pick sub)) Finset.subset_union_right)
          ts).trans (ih k sub ts)
      rcases Nat.eq_or_lt_of_le le with eq | earlier
      · subst j
        dsimp only
        rw [branch]
        split
        · let x := branch i take m
          have h := hit m (applyCuts act c m) x (shape take m).1
            (Finset.Subset.trans (shape take m).2 Finset.subset_union_right) ts
          refine h.trans ?_
          rw [ih m le_rfl ((pick m (F m)).row :: ts),ancestor,List.append_assoc,
            List.singleton_append,volume,div_mul_eq_div_div]
        exact skip m le_rfl
      exact skip j (Nat.le_of_lt_succ earlier)
  exact ⟨i,fun m => applyCuts act (b m) m,
    fun j k eq => le_antisymm (le_of_not_gt fun lt => diff lt eq.symm)
      (le_of_not_gt fun lt => diff lt eq),
    fun m => prior (b m) m,fun take j m le => fixed (b m) take j m le⟩

#print axioms branch_steps
end Individual
end
end Foundations.NumberTheory.AbelianSurfaces.CyclicCut
