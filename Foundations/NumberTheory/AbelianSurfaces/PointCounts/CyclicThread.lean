import Foundations.NumberTheory.AbelianSurfaces.PointCounts.CyclicSections

namespace Foundations.NumberTheory.AbelianSurfaces.CyclicCut
open LocalHecke Matrix PointCounts.GlobalGLn PointCounts.GLOrbitTransport
open Foundations.Logic.Survival NumberField RamanujanBound.Statement
open scoped Classical NumberField.AdeleRing
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000

variable {n : ℕ} {S : Finset LocalHecke.Prime}
local notation "Rows" => HeckeConstraint n S
local instance spGroup : AddCommGroup ↥(space n) := Submodule.addCommGroup _
local instance sGroup : AddCommGroup ↥(spherical n S) := Submodule.addCommGroup _

def compatible (n : ℕ) (S : Finset LocalHecke.Prime) :
    Submodule ℂ (ℕ → ↥(spherical n S)) where
  carrier := {f | ∀ m k, m ≤ k → projectForm n S m (f k) = f m}
  zero_mem' := fun _ _ _ => map_zero _
  add_mem' := by
    intro x y hx hy m k le
    rw [Pi.add_apply,Pi.add_apply,map_add,hx m k le,hy m k le]
  smul_mem' := by
    intro c x hx m k le
    rw [Pi.smul_apply,Pi.smul_apply,map_smul,hx m k le]

def embedForm : ↥(spherical n S) →ₗ[ℂ] ↥(compatible n S) where
  toFun x := ⟨fun m => projectForm n S m x,fun _ _ h => Sections.earlier (centralSpace n S) _ decreases h x⟩
  map_add' x y := Subtype.ext (funext fun m => map_add (projectForm n S m) x y)
  map_smul' c x := Subtype.ext (funext fun m => map_smul (projectForm n S m) c x)

/-- The threshold only depends on the operation and the earlier finite set. -/
theorem enough (r : Rows) (m : ℕ) :
    ∃ b ≥ m, ∀ k ≥ b, ∀ x : spherical n S,
      projectForm n S m (onForms r (projectForm n S k x)) =
      projectForm n S m (onForms r x) := by
  choose cut ts mem eq _ using fun rs : List Rows => captures (rs ++ [r])
  let b := max m ((blocks n S m).sup cut)
  refine ⟨b,le_max_left _ _,fun k hk x => project_agree m ?_⟩
  intro rs hr
  have le : cut rs ≤ k := (Finset.le_sup hr).trans ((le_max_right _ _).trans hk)
  change (word rs (sheets r _)).val 1 = (word rs (sheets r _)).val 1
  rw [← word_snoc,← word_snoc,eq rs]
  exact preserve k x _ (grows le (mem rs))

def horizon (r : Rows) (m : ℕ) := (enough r m).choose

theorem same_output (r : Rows) (x : compatible n S) (m k : ℕ)
    (hk : horizon r m ≤ k) :
    projectForm n S m (onForms r (x.val k)) =
    projectForm n S m (onForms r (x.val (horizon r m))) := by
  have eq := (enough r m).choose_spec.2 (horizon r m) le_rfl (x.val k)
  rw [x.property _ _ hk] at eq
  exact eq.symm

def hecke (r : Rows) : Module.End ℂ ↥(compatible n S) where
  toFun x := ⟨fun m => projectForm n S m (onForms r (x.val (horizon r m))),by
    intro m l le
    let k := max (horizon r m) (horizon r l)
    dsimp only
    rw [← same_output r x l k (le_max_right _ _),← same_output r x m k (le_max_left _ _)]
    exact Sections.earlier (centralSpace n S) _ decreases le _⟩
  map_add' x y := by
    apply Subtype.ext
    funext m
    simp only [Submodule.coe_add,Pi.add_apply,map_add]
  map_smul' c x := by
    apply Subtype.ext
    funext m
    simp only [Submodule.coe_smul_of_tower,Pi.smul_apply,map_smul,RingHom.id_apply]

theorem on_original (r : Rows) (x : spherical n S) :
    hecke r (embedForm x) = embedForm (onForms r x) := by
  apply Subtype.ext
  funext m
  exact (enough r m).choose_spec.2 _ le_rfl x

theorem full_action (r : Rows) (x : compatible n S) (m k : ℕ)
    (hk : horizon r m ≤ k) :
    (hecke r x).val m = projectForm n S m (onForms r (x.val k)) ∧
    ∀ g : GL (Fin n) 𝔸[ℚ],
      (onForms r (x.val k)).val.val g =
        ∑ᶠ y ∈ MulAction.orbit (maximalCompact n r.p)
          (QuotientGroup.mk (heckeMatrix r.ϖ r.j) : LocalGL r.p n ⧸ maximalCompact n r.p),
          (x.val k).val.val (g * matrixAt r.p y.out) :=
  ⟨(same_output r x m k hk).symm,
    fun g => (as_sum r _ ((x.val k).property _ r.hp) g).symm⟩

theorem eigen_thread [NeZero n] (w : LocalHecke.Prime) (hw : w ∈ S) :
    ∃ (α : LocalHecke.Prime → Fin n → ℂ) (x : compatible n S),
      (∀ r : HeckeConstraint n S, r.j = n → r.expected α = 1) ∧
      x ≠ 0 ∧ (∀ m, IsCuspForm (x.val m).val.val ∧ (x.val m).val.val 1 = 1) ∧
      (∀ m, x.val m ∈ centralSpace n S) ∧
      ∀ r : HeckeConstraint n S, hecke r x = r.expected α • x := by
  obtain ⟨α,nz,_,t,⟨cusp,fixed,down,law⟩,_⟩ := representative_survival (n:=n) w hw
  let x : compatible n S := ⟨fun m => (t.val m).val,down⟩
  refine ⟨α,x,nz,?_,cusp,fixed,fun r => ?_⟩
  · intro hz
    have h := (cusp 0).2
    change (x.val 0).val.val 1 = 1 at h
    rw [hz] at h
    exact zero_ne_one h
  apply Subtype.ext
  funext m
  obtain ⟨b,_,hb⟩ := law r m
  let k := max (horizon r m) b
  exact (full_action r x m k (le_max_left _ _)).1.trans (hb k (le_max_right _ _))


theorem forced_value (α : LocalHecke.Prime → Fin n → ℂ) (x : compatible n S)
    (norm : (x.val 0).val.val 1 = 1)
    (eig : ∀ r : Rows, hecke r x = r.expected α • x) (rs : List Rows) :
    ∀ k us, us ∈ blocks n S k → word rs = word us →
      (word rs (x.val k).val).val 1 = profile α rs := by
  induction rs using List.reverseRecOn with
  | nil =>
    intro k _ _ _
    have eq := preserve 0 (x.val k) [] (Finset.mem_insert_self _ _)
    rw [x.property 0 k (Nat.zero_le _)] at eq
    exact eq.symm.trans norm
  | append_singleton rs r ih =>
    intro k us hk eu
    obtain ⟨m,ts,mem,eq,_⟩ := captures rs
    let l := max k (horizon r m)
    have prior := preserve k (x.val l) us hk
    rw [x.property k l (le_max_left _ _),← eu] at prior
    have step := (full_action r x m l (le_max_right _ _)).1
    rw [eig r] at step
    change r.expected α • x.val m = _ at step
    have read := preserve m (onForms r (x.val l)) ts mem
    rw [← step,Submodule.coe_smul_of_tower,map_smul,Submodule.coe_smul_of_tower,
      Pi.smul_apply,smul_eq_mul,← eq,ih m ts mem eq] at read
    rw [prior,word_snoc]
    refine read.symm.trans ?_
    simp only [profile,List.map_append,List.prod_append,List.map_cons,List.map_nil,
      List.prod_cons,List.prod_nil,mul_one]
    exact mul_comm _ _

theorem unique_eigen_thread [NeZero n] (w : LocalHecke.Prime) (hw : w ∈ S) :
    ∃ α : LocalHecke.Prime → Fin n → ℂ,
    (∀ r : HeckeConstraint n S, r.j = n → r.expected α = 1) ∧ ∃! x : compatible n S,
      (x.val 0).val.val 1 = 1 ∧
      (∀ m, IsCuspForm (x.val m).val.val) ∧
      (∀ m, x.val m ∈ centralSpace n S) ∧
      ∀ r : HeckeConstraint n S, hecke r x = r.expected α • x := by
  obtain ⟨α,x,nz,_,live,fixed,law⟩ := eigen_thread (n:=n) w hw
  refine ⟨α,nz,x,⟨(live 0).2,fun m => (live m).1,fixed,law⟩,?_⟩
  rintro y ⟨yn,_,_,yl⟩
  apply Subtype.ext
  funext m
  have eq := project_agree m (x:=y.val m) (y:=x.val m) (fun rs hr =>
    (forced_value α y yn yl rs m rs hr rfl).trans
      (forced_value α x (live 0).2 law rs m rs hr rfl).symm)
  rw [y.property m m le_rfl,x.property m m le_rfl] at eq
  exact eq

#print axioms full_action
#print axioms on_original
#print axioms eigen_thread
#print axioms unique_eigen_thread
end
end Foundations.NumberTheory.AbelianSurfaces.CyclicCut
