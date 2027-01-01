import Foundations.NumberTheory.AbelianSurfaces.PointCounts.CyclicTwist

namespace Foundations.NumberTheory.AbelianSurfaces.CyclicCut
open LocalHecke Matrix PointCounts.GlobalGLn PointCounts.GLOrbitTransport
open Foundations.Logic.Survival NumberField RamanujanBound.Statement
open scoped Classical NumberField.AdeleRing
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000
variable {n : ℕ} {S : Finset LocalHecke.Prime}
local notation "Rows" => HeckeConstraint n S
local notation "Steps" => List (CentralStep n S)
local instance liftSpace : AddCommGroup ↥(space n) := Submodule.addCommGroup _
local instance liftSph : AddCommGroup ↥(spherical n S) := Submodule.addCommGroup _

/-- The central translations are indexed by their primes. -/
def primesOf (a : Steps) : List LocalHecke.Prime := a.map fun r => r.val.p

theorem primes_determine (a b : Steps) (h : primesOf a = primesOf b) :
    travel a = travel b ∧ ∀ α, weight α a = weight α b := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => exact ⟨rfl,fun _ => rfl⟩
    | cons _ _ => cases h
  | cons r rs ih =>
    cases b with
    | nil => cases h
    | cons t ts =>
      obtain ⟨p,l⟩ := List.cons.inj h
      have mv : move r = move t := by unfold move; rw [show r.val.p = t.val.p from p]
      have lab : label r.val = label t.val := Prod.ext p (r.property.trans t.property.symm)
      obtain ⟨a,b⟩ := ih ts l
      exact ⟨congrArg₂ (· * ·) mv a,fun α =>
        congrArg₂ (· * ·) ((same_label _ _ lab).2 α) (b α)⟩

def orderSteps (n : ℕ) (S : Finset LocalHecke.Prime) :
    Set.range (primesOf (n:=n) (S:=S)) ↪ ℕ := by
  let _ : Countable LocalHecke.Prime := Scalar.Places.count_places ℚ
  exact (nonempty_embedding_nat _).some

def returns (n : ℕ) (S : Finset LocalHecke.Prime) (m : ℕ) :
    Finset (List (CentralStep n S)) :=
  insert [] (((Finset.range m).preimage (orderSteps n S)
    (orderSteps n S).injective.injOn).image fun i => i.property.choose)

theorem returns_mono : Monotone (returns n S) := by
  intro m k le
  apply Finset.insert_subset_insert
  apply Finset.image_mono
  intro x hx
  exact Finset.mem_preimage.mpr (Finset.range_mono le (Finset.mem_preimage.mp hx))

theorem covers_returns (a : Steps) :
    ∃ m, ∃ b ∈ returns n S m, travel a = travel b ∧ ∀ α, weight α a = weight α b := by
  let i : Set.range (primesOf (n:=n) (S:=S)) := ⟨primesOf a,a,rfl⟩
  exact ⟨orderSteps n S i + 1,i.property.choose,Finset.mem_insert_of_mem
    (Finset.mem_image.mpr ⟨i,Finset.mem_preimage.mpr
      (Finset.mem_range.mpr (Nat.lt_succ_self _)),rfl⟩),
    primes_determine _ _ i.property.choose_spec.symm⟩

def unseen (n : ℕ) (S : Finset LocalHecke.Prime) (m : ℕ) :
    Submodule ℂ ↥(spherical n S) where
  carrier := {φ | ∀ a ∈ returns n S m, ∀ rs ∈ blocks n S m, (word rs φ.val).val (travel a)⁻¹ = 0}
  zero_mem' := fun _ _ rs _ => by rw [Submodule.coe_zero,map_zero]; rfl
  add_mem' := by
    intro x y hx hy a ha rs hr
    rw [Submodule.coe_add,map_add,Submodule.coe_add,Pi.add_apply,hx a ha rs hr,hy a ha rs hr,add_zero]
  smul_mem' := by
    intro c x hx a ha rs hr
    rw [Submodule.coe_smul_of_tower,map_smul,Submodule.coe_smul_of_tower,Pi.smul_apply,
      hx a ha rs hr,smul_zero]

theorem unseen_anti : Antitone (unseen n S) :=
  fun _ _ h _ hx a ha rs hr => hx a (returns_mono h ha) rs (grows h hr)

def recut (n : ℕ) (S : Finset LocalHecke.Prime) := Sections.cut (centralSpace n S) (unseen n S)

theorem kept (m : ℕ) (φ : spherical n S) (a : Steps) (ha : a ∈ returns n S m)
    (rs : List Rows) (hr : rs ∈ blocks n S m) :
    (word rs (recut n S m φ).val).val (travel a)⁻¹ = (word rs φ.val).val (travel a)⁻¹ := by
  have e := (Sections.residual (centralSpace n S) (unseen n S) m φ) a ha rs hr
  rw [Submodule.coe_sub,map_sub,Submodule.coe_sub,Pi.sub_apply,sub_eq_zero] at e
  exact e.symm

variable (α : LocalHecke.Prime → Fin n → ℂ)
abbrev Reversible (S : Finset LocalHecke.Prime) (m : ℕ) :=
  {φ : spherical n S // recut n S m φ = φ ∧
    ∀ a ∈ returns n S m, ∀ rs ∈ blocks n S m,
      (word rs φ.val).val (travel a)⁻¹ = profile α rs / weight α a}

theorem only_one (m : ℕ) (x y : Reversible α S m) : x = y := by
  apply Subtype.ext
  refine x.property.1.symm.trans (Eq.trans ?_ y.property.1)
  apply Sections.agree (centralSpace n S) (unseen n S) unseen_anti
  intro a ha rs hr
  rw [Submodule.coe_sub,map_sub,Submodule.coe_sub,Pi.sub_apply,
    x.property.2 a ha rs hr,y.property.2 a ha rs hr,sub_self]

def retreat (S : Finset LocalHecke.Prime) (m : ℕ) (x : Reversible α S (m+1)) :
    Reversible α S m :=
  ⟨recut n S m x.val,Sections.earlier (centralSpace n S) _ unseen_anti le_rfl _,
    fun a ha rs hr => (kept m _ _ ha _ hr).trans
      (x.property.2 a (returns_mono (Nat.le_succ m) ha) rs (grows (Nat.le_succ m) hr))⟩

theorem to_stage (m : ℕ) (x : Reversible α S m) :
    ∃ y : Stage α S m, projectForm n S m x.val = y.val := by
  refine ⟨⟨projectForm n S m x.val,Sections.earlier (centralSpace n S) _ decreases le_rfl _,?_⟩,rfl⟩
  intro rs hr
  have e := x.property.2 [] (Finset.mem_insert_self _ _) rs hr
  change (word rs x.val.val).val (1:GL (Fin n) 𝔸[ℚ])⁻¹ = profile α rs / 1 at e
  rw [inv_one,div_one] at e
  exact (preserve m _ _ hr).trans e

theorem prescribed_survival [NeZero n] (w : LocalHecke.Prime) (hw : w ∈ S)
    (target : LocalHecke.Prime → ℂˣ) :
    ∃ β : LocalHecke.Prime → Fin n → ℂ,
      (∀ r : Rows, r.j = n → r.expected β = (target r.p : ℂ)) ∧
      CompleteSurvival.{0,0} (L:=Reversible β S) (retreat β S) ∧
      ∃! t : Thread (L:=Reversible β S) (retreat β S),
        (∀ m, IsCuspForm (t.val m).val.val.val) ∧
        (∀ m, ∀ y : Stage β S m, projectForm n S m (t.val m).val = y.val) ∧
        ∀ (a : Steps) (rs : List Rows), ∃ k, ∀ m ≥ k,
          (word rs (t.val m).val.val).val (travel a)⁻¹ = profile β rs / weight β a := by
  obtain ⟨β,samples,nz⟩ := choose_centre (n:=n) w hw target
  let _ : ∀ m, Subsingleton (Reversible β S m) := fun m => ⟨only_one β m⟩
  have live (m : ℕ) : Nonempty (Reversible β S m) := by
    obtain ⟨φ,_,_,good,law⟩ := samples (returns n S m) (blocks n S m)
    let x : spherical n S := ⟨φ,good⟩
    exact ⟨⟨recut n S m x,Sections.earlier (centralSpace n S) _ unseen_anti le_rfl _,
      fun a ha rs hr => (kept m x a ha rs hr).trans (law a ha rs hr)⟩⟩
  have cs := (complete_survival.{0,0} (L:=Reversible β S) (retreat β S)).1
  obtain ⟨t⟩ := cs.existence.mpr live
  refine ⟨β,nz,cs,t,⟨fun m => ?_,fun m y => ?_,fun a rs => ?_⟩,
    fun b _ => Subtype.ext (funext fun m => only_one β m _ _)⟩
  · obtain ⟨cont,bd,left,z⟩ := (t.val m).val.val.property
    refine ⟨?_,cont,bd,left,z⟩
    have e := (t.val m).property.2 [] (Finset.mem_insert_self _ _) [] (Finset.mem_insert_self _ _)
    change (t.val m).val.val.val (1:GL (Fin n) 𝔸[ℚ])⁻¹ = (1:ℂ) / 1 at e
    rw [inv_one,div_one] at e
    exact fun h => one_ne_zero (e.symm.trans (congrFun h 1))
  · obtain ⟨z,eq⟩ := to_stage β m (t.val m)
    rw [eq,unique_stage β m z y]
  obtain ⟨i,b,hi,move,wt⟩ := covers_returns a
  obtain ⟨j,ts,hj,eq,val⟩ := captures rs
  refine ⟨max i j,fun m hm => ?_⟩
  rw [move,wt β,eq,val β]
  exact (t.val m).property.2 b (returns_mono ((le_max_left _ _).trans hm) hi)
    ts (grows ((le_max_right _ _).trans hm) hj)

theorem fixed_read (φ : spherical n S) (fixed : φ ∈ centralSpace n S)
    (a : Steps) (rs : List Rows) (g : GL (Fin n) 𝔸[ℚ]) :
    (word rs φ.val).val (g * (travel a)⁻¹) = (word rs φ.val).val g := by
  have triv : transport (travel a) φ.val = φ.val := by
    induction a with
    | nil =>
      apply Subtype.ext
      funext z
      exact congrArg φ.val.val (mul_one z)
    | cons r a ih =>
      apply Subtype.ext
      funext z
      change φ.val.val (z * (move r * travel a)) = _
      rw [← mul_assoc]
      exact (congrFun (congrArg Subtype.val ih) (z * move r)).trans (fixed r.val.p z)
  have eq := transport_word a rs φ.val
  rw [triv] at eq
  have h := congrFun (congrArg Subtype.val eq) (g * (travel a)⁻¹)
  change _ = (word rs φ.val).val (g * (travel a)⁻¹ * travel a) at h
  rwa [inv_mul_cancel_right] at h

theorem inverse_survival [NeZero n] (w : LocalHecke.Prime) (hw : w ∈ S) :
    ∃ β : LocalHecke.Prime → Fin n → ℂ,
      (∀ r : Rows, r.j = n → r.expected β = 1) ∧
      CompleteSurvival.{0,0} (L:=Reversible β S) (retreat β S) ∧
      ∃! t : Thread (L:=Reversible β S) (retreat β S),
        (∀ m, IsCuspForm (t.val m).val.val.val ∧ (t.val m).val ∈ centralSpace n S) ∧
        (∀ m, ∀ y : Stage β S m, projectForm n S m (t.val m).val = y.val) ∧
        ∀ rs : List Rows, ∃ k, ∀ m ≥ k, ∀ a : Steps,
          (word rs (t.val m).val.val).val (travel a)⁻¹ = profile β rs / weight β a := by
  obtain ⟨β,x,central,_,norm,fixed,law⟩ := eigen_thread (n:=n) w hw
  have unit (a : Steps) : weight β a = 1 := by
    induction a with
    | nil => rfl
    | cons r a ih =>
      change r.val.expected β * weight β a = 1
      rw [central r.val r.property,ih,one_mul]
  let _ : ∀ m, Subsingleton (Reversible β S m) := fun m => ⟨only_one β m⟩
  have live (m : ℕ) : ∃ y : Reversible β S m, y.val ∈ centralSpace n S := by
    refine ⟨⟨recut n S m (x.val m),Sections.earlier (centralSpace n S) _ unseen_anti le_rfl _,
      fun a ha rs hr => ?_⟩,Sections.maps _ _ m (fixed m)⟩
    rw [kept _ _ _ ha _ hr,unit,div_one]
    have eq := fixed_read (x.val m) (fixed m) a rs 1
    rw [one_mul] at eq
    exact eq.trans (forced_value β x (norm 0).2 law rs m rs hr rfl)
  have cs := (complete_survival.{0,0} (L:=Reversible β S) (retreat β S)).1
  obtain ⟨t⟩ := cs.existence.mpr (fun m => ⟨(live m).choose⟩)
  have centralAll (m : ℕ) : (t.val m).val ∈ centralSpace n S := by
    rw [only_one β m (t.val m) (live m).choose]
    exact (live m).choose_spec
  refine ⟨β,central,cs,t,⟨fun m => ⟨?_,centralAll m⟩,fun m y => ?_,fun rs => ?_⟩,
    fun b _ => Subtype.ext (funext fun m => only_one β m _ _)⟩
  · obtain ⟨cont,bd,left,z⟩ := (t.val m).val.val.property
    refine ⟨?_,cont,bd,left,z⟩
    have e := (t.val m).property.2 [] (Finset.mem_insert_self _ _) [] (Finset.mem_insert_self _ _)
    change (t.val m).val.val.val (1:GL (Fin n) 𝔸[ℚ])⁻¹ = (1:ℂ) / 1 at e
    rw [inv_one,div_one] at e
    exact fun h => one_ne_zero (e.symm.trans (congrFun h 1))
  · obtain ⟨z,eq⟩ := to_stage β m (t.val m)
    rw [eq,unique_stage β m z y]
  obtain ⟨j,ts,hj,eq,val⟩ := captures rs
  refine ⟨j,fun m hm a => ?_⟩
  rw [unit,div_one,eq,val β]
  have e := fixed_read _ (centralAll m) a ts 1
  rw [one_mul] at e
  have f := (t.val m).property.2 [] (Finset.mem_insert_self _ _) ts (grows hm hj)
  change (word ts _).val (1:GL (Fin n) 𝔸[ℚ])⁻¹ = _ / (1:ℂ) at f
  rw [inv_one,div_one] at f
  exact e.trans f
#print axioms inverse_survival
end
end Foundations.NumberTheory.AbelianSurfaces.CyclicCut
