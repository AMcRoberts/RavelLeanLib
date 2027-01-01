import Foundations.NumberTheory.AbelianSurfaces.PointCounts.CyclicSiteEquation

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

theorem Protect.left (i : Pair n S) {F : Finset P} {b d : Sites n}
    (h : Protect w S F b d) (sub : i.used ⊆ F) (ts : List Rows) :
    (word ts (stage w d)).val i.y = (word ts (stage w b)).val i.y :=
  h (⟨i.row,i.s⟩::i.parents) i.distinct sub ts

theorem Protect.res (i : Pair n S) {F : Finset P} {b d : Sites n}
    (h : Protect w S F b d) (sub : i.used ⊆ F) (q : Rows) (a : ℂ) :
    (residual w q a d).val i.y = (residual w q a b).val i.y :=
  congrArg₂ (· - ·) (Protect.left w i h sub [q]) (congrArg (a * ·) (Protect.left w i h sub []))

/-- Solve all scheduled rows on one sequence while protecting an arbitrary
initial set of prime labels and every root word at every depth. -/
theorem concurrent (hw : w ∈ S) (hn : 1 < n) (initial : Finset P)
    (q : ℕ → Rows) (a : ℕ → ℂ) (b : ℕ → Sites n) :
    ∃ (i : ℕ → Pair n S) (e : ℕ → Sites n),
      Function.Injective (fun j => (i j).row.p) ∧
      (∀ m, Protect w S initial (b m) (e m)) ∧
      ∀ j m, j < m → (residual w (q j) (a j) (e m)).val (i j).y = 0 := by
  choose pick away can using fun j (F : Finset P) => solve_fresh w hw hn (initial ∪ F) (q j) (a j)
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
  have fixed (c : Sites n) (j m : ℕ) (lt : j < m) :
      (residual w (q j) (a j) (applyCuts act c m)).val (i j).y = 0 := by
    induction m with
    | zero => exact (Nat.not_lt_zero _ lt).elim
    | succ m ih =>
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ lt) with eq | earlier
      · subst m
        exact hit j _
      exact (Protect.res w (i j) (keep m _)
        (Finset.Subset.trans (covered_pair pick earlier) Finset.subset_union_right)
        (q j) (a j)).trans (ih earlier)
  exact ⟨i,fun m => applyCuts act (b m) m,
    fun j k eq => le_antisymm (le_of_not_gt fun lt => diff lt eq.symm)
      (le_of_not_gt fun lt => diff lt eq),
    fun m => prior (b m) m,fun j m => fixed (b m) j m⟩

theorem scheduled (hw : w ∈ S) (hn : 1 < n) :
    ∃ (α : P → Fin n → ℂ) (j : Pair n S), ∀ (q : ℕ → Rows) (v : ℂ),
      ∃ (i : ℕ → Pair n S) (e : ℕ → Sites n),
      Function.Injective (fun m => (i m).row.p) ∧
      (∀ m, signed (S:=S) w [] j.y j.z (e m) = v) ∧
      (∀ k m, k < m → equation (stage w (e m)).val α (q k) (i k).y) ∧
      ∀ ρ : Reader, let f := ρ.field fun m => stage w (e m)
        f 1 = 1 ∧ f j.y - f j.z = v ∧ IsCuspidal f ∧
        (∀ γ g, f (ratAdele n γ * g) = f g) ∧
        (∀ p ∉ S, IsUnramified p f) ∧
        (∀ g, Continuous (fun b : FiniteGL n => f (atFinite g b))) ∧
        (∀ ts : List Rows, rawWord ts f 1 = profile α ts) ∧
        (∀ r : Rows, r.j = n → ∀ g, equation f α r g) ∧
        ∀ k, equation f α (q k) (i k).y := by
  obtain ⟨α,c,top,live,read⟩ := survival (n:=n) w hw
  obtain ⟨r,x,s,t,ne,nd,set⟩ := pin w hw hn ([] : List Rows) (c 0) ((live 0).2.trans_ne one_ne_zero)
  let j : Pair n S := ⟨r,x,s,t,ne,nd⟩
  refine ⟨α,j,fun q v => ?_⟩
  choose b root hit using fun m => set v (c m)
  obtain ⟨i,e,inj,keep,law⟩ := concurrent w hw hn j.used q (fun k => (q k).expected α) b
  have same (m : ℕ) (ts : List Rows) :
      (word ts (stage w (e m))).val 1 = (word ts (stage w (c m))).val 1 :=
    (Protect.root w (keep m) ts).trans (root m ts)
  have norm (m : ℕ) : (stage w (e m)).val 1 = 1 := (same m []).trans (live m).2
  have contrast (m : ℕ) : signed (S:=S) w [] j.y j.z (e m) = v :=
    (Protect.pair w (keep m) j (Finset.Subset.refl _) []).trans (hit m)
  have ur (p) (hp : p ∉ S) (m : ℕ) :
      IsUnramified p (stage w (e m)).val := blend_unramified w hw _ p hp
  have eq (k m : ℕ) (lt : k < m) : equation (stage w (e m)).val α (q k) (i k).y := by
    rw [equation,as_sum _ _ (ur _ (q k).hp m)]
    exact sub_eq_zero.mp (law k m lt)
  refine ⟨i,e,inj,contrast,eq,?_⟩
  intro ρ f
  refine ⟨(congrArg ρ.L (funext norm)).trans (ρ.constant _),
    (preserved (S:=S) w [] j.y j.z v e norm contrast ρ).1,cusp w e ρ,ρ.left _,
    fun p hp => ρ.unramified _ p (ur p hp),finite_cont w e ρ,?_,?_,?_⟩
  · intro ts
    obtain ⟨k,hk⟩ := read ts
    unfold f
    rw [read_word]
    exact (ρ.agrees (y:=fun _ => profile α ts) k
      (fun m hm => (same m ts).trans (hk m hm))).trans (ρ.constant _)
  · intro r hr g
    refine ρ.apply_equation _ α r g (ur _ r.hp) 0 (fun m _ => ?_)
    have u := ur _ r.hp m
    rw [equation,as_sum _ _ u,central_action r hr _ u,top r hr,one_mul]
    exact blend_global w _ _ _
  intro k
  exact ρ.apply_equation _ α (q k) (i k).y (ur _ (q k).hp) (k+1) (eq k)

#print axioms scheduled
end Individual
end
end Foundations.NumberTheory.AbelianSurfaces.CyclicCut
