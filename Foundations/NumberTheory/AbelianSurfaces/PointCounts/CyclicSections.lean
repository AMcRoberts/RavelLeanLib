import Foundations.NumberTheory.AbelianSurfaces.PointCounts.CyclicReconstruction

namespace Foundations.NumberTheory.AbelianSurfaces.CyclicCut
open LocalHecke Matrix PointCounts.GlobalGLn PointCounts.GLOrbitTransport
open Foundations.Logic.Survival NumberField RamanujanBound.Statement
open scoped Classical NumberField.AdeleRing
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000

namespace Sections
variable {V : Type} [AddCommGroup V] [Module ℂ V]

/-- Extend a complement inside D first. The resulting projection therefore
preserves D as well as all readings modulo K. -/
theorem compatible_complement (D K : Submodule ℂ V) :
    ∃ p : Module.End ℂ V, (∀ x ∈ K, p x = 0) ∧ (∀ x, x - p x ∈ K) ∧
      ∀ x ∈ D, p x ∈ D := by
  obtain ⟨L,hL⟩ := (D ⊓ K).exists_isCompl
  have dis : Disjoint (D ⊓ L) K := by
    rw [Submodule.disjoint_def]
    exact fun x hx hk => Submodule.disjoint_def.mp hL.disjoint x ⟨hx.1,hk⟩ hx.2
  obtain ⟨U,sub,ok⟩ := dis.exists_isCompl
  refine ⟨U.projection K ok,fun _ h => (Submodule.projection_apply_eq_zero_iff ok).mpr h,
    Submodule.sub_projection_mem ok,fun x hx => ?_⟩
  obtain ⟨a,b,hab,_⟩ := Submodule.existsUnique_add_of_isCompl hL x
  have db : b.val ∈ D := by
    have eq : b.val = x - a.val := by rw [← hab,add_sub_cancel_left]
    rw [eq]
    exact D.sub_mem hx a.property.1
  have ub : b.val ∈ U := sub (show b.val ∈ D ⊓ L from ⟨db,b.property⟩)
  rw [← hab,map_add,(Submodule.projection_apply_eq_zero_iff ok).mpr a.property.2,
    Submodule.projection_apply_of_mem_left ok ub,zero_add]
  exact db

variable (D : Submodule ℂ V)

def raw (K : Submodule ℂ V) : Module.End ℂ V := (compatible_complement D K).choose

theorem erase (K : Submodule ℂ V) {x : V} (hx : x ∈ K) : raw D K x = 0 :=
  (compatible_complement D K).choose_spec.1 _ hx

theorem remainder (K : Submodule ℂ V) (x : V) : x - raw D K x ∈ K :=
  (compatible_complement D K).choose_spec.2.1 x

theorem stays (K : Submodule ℂ V) {x : V} (h : x ∈ D) : raw D K x ∈ D :=
  (compatible_complement D K).choose_spec.2.2 _ h

variable (K : ℕ → Submodule ℂ V)

def cut : ℕ → Module.End ℂ V
  | 0 => raw D (K 0)
  | m+1 => cut m + (raw D (K (m+1))).comp (LinearMap.id - cut m)

theorem residual (m : ℕ) (x : V) : x - cut D K m x ∈ K m := by
  cases m with
  | zero => exact remainder D _ _
  | succ m =>
    change x - (cut D K m x + raw D (K (m+1)) (x - cut D K m x)) ∈ K (m+1)
    rw [← sub_sub]
    exact remainder D _ _

theorem kill (anti : Antitone K) (m : ℕ) (x : V) (hx : x ∈ K m) : cut D K m x = 0 := by
  induction m with
  | zero => exact erase D _ hx
  | succ m ih =>
    change cut D K m x + raw D (K (m+1)) (x - cut D K m x) = 0
    rw [ih (anti (Nat.le_succ m) hx),sub_zero,erase D _ hx,zero_add]

theorem agree (anti : Antitone K) (m : ℕ) {x y : V} (h : x-y ∈ K m) :
    cut D K m x = cut D K m y := by
  apply sub_eq_zero.mp
  rw [← map_sub]
  exact kill D K anti m _ h

theorem earlier (anti : Antitone K) {m k : ℕ} (h : m ≤ k) (x : V) :
    cut D K m (cut D K k x) = cut D K m x :=
  (agree D K anti m (anti h (residual D K k x))).symm

theorem later (anti : Antitone K) {m k : ℕ} (h : m ≤ k) (x : V) :
    cut D K k (cut D K m x) = cut D K m x := by
  induction k, h using Nat.le_induction with
  | base => exact earlier D K anti le_rfl x
  | succ k _ ih =>
    rw [cut,LinearMap.add_apply,LinearMap.comp_apply,LinearMap.sub_apply,
      LinearMap.id_apply,ih,sub_self,map_zero,add_zero]

theorem maps (m : ℕ) {x : V} (h : x ∈ D) : cut D K m x ∈ D := by
  induction m with
  | zero => exact stays D _ h
  | succ m ih =>
    change cut D K m x + raw D (K (m+1)) (x - cut D K m x) ∈ D
    exact D.add_mem ih (stays D _ (D.sub_mem h ih))

end Sections

variable {n : ℕ} {S : Finset LocalHecke.Prime}
local notation "Rows" => HeckeConstraint n S

def spherical (n : ℕ) (S : Finset LocalHecke.Prime) : Submodule ℂ (space n) where
  carrier := {φ | ∀ p ∉ S, IsUnramified p φ.val}
  zero_mem' := fun _ _ _ _ _ => rfl
  add_mem' := fun a b p hp k hk g => congrArg₂ (· + ·) (a p hp k hk g) (b p hp k hk g)
  smul_mem' := fun c _ a p hp k hk g => congrArg (c * ·) (a p hp k hk g)

def label (r : Rows) := (r.p,r.j)
abbrev Labels (n : ℕ) (S : Finset LocalHecke.Prime) :=
  List (Set.range (label (n:=n) (S:=S)))

def numbering (n : ℕ) (S : Finset LocalHecke.Prime) : Labels n S ↪ ℕ := by
  let _ : Countable LocalHecke.Prime := Scalar.Places.count_places ℚ
  exact (nonempty_embedding_nat _).some

def canon (r : Set.range (label (n:=n) (S:=S))) := r.property.choose

def blocks (n : ℕ) (S : Finset LocalHecke.Prime) (m : ℕ) : Finset (List (HeckeConstraint n S)) :=
  insert [] (((Finset.range m).preimage (numbering n S)
    (numbering n S).injective.injOn).image (List.map canon))

theorem grows : Monotone (blocks n S) := by
  intro m k le
  apply Finset.insert_subset_insert
  apply Finset.image_mono
  intro x hx
  exact Finset.mem_preimage.mpr (Finset.range_mono le (Finset.mem_preimage.mp hx))

theorem same_label (r t : Rows) (h : label r = label t) :
    sheets r = sheets t ∧ ∀ α, r.expected α = t.expected α := by
  obtain ⟨p,hp,π,hπ,i,li,hi,g⟩ := r
  obtain ⟨q,hq,ρ,hρ,j,lj,hj,z⟩ := t
  change (p,i) = (q,j) at h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
  exact ⟨rfl,fun _ => rfl⟩

theorem captures (rs : List Rows) :
    ∃ m, ∃ ts ∈ blocks n S m, word rs = word ts ∧ ∀ α, profile α rs = profile α ts := by
  let f := fun r : Rows => (⟨label r,r,rfl⟩ : Set.range (label (n:=n) (S:=S)))
  let l := rs.map f
  refine ⟨numbering n S l + 1,l.map canon,Finset.mem_insert_of_mem
    (Finset.mem_image.mpr ⟨l,Finset.mem_preimage.mpr (Finset.mem_range.mpr (Nat.lt_succ_self _)),rfl⟩),?_⟩
  unfold l
  induction rs with
  | nil => exact ⟨rfl,fun _ => rfl⟩
  | cons r rs ih =>
    have h := same_label (canon (f r)) r (f r).property.choose_spec
    simp only [List.map_cons,word,h.1,ih.1]
    exact ⟨trivial,fun α => congrArg₂ (· * ·) (h.2 α).symm (ih.2 α)⟩

def invisible (n : ℕ) (S : Finset LocalHecke.Prime) (m : ℕ) :
    Submodule ℂ ↥(spherical n S) where
  carrier := {φ | ∀ rs ∈ blocks n S m, (word rs φ.val).val 1 = 0}
  zero_mem' := fun rs _ => by rw [Submodule.coe_zero,map_zero]; rfl
  add_mem' := by
    intro x y hx hy rs hr
    rw [Submodule.coe_add,map_add,Submodule.coe_add,Pi.add_apply,hx rs hr,hy rs hr,add_zero]
  smul_mem' := by
    intro c x hx rs hr
    rw [Submodule.coe_smul_of_tower,map_smul,Submodule.coe_smul_of_tower,Pi.smul_apply,
      hx rs hr,smul_zero]

theorem decreases : Antitone (invisible n S) :=
  fun _ _ h _ hx rs hr => hx rs (grows h hr)

local instance spaceGroup : AddCommGroup ↥(space n) := Submodule.addCommGroup _
local instance sphericalGroup : AddCommGroup ↥(spherical n S) := Submodule.addCommGroup _

def centralSpace (n : ℕ) (S : Finset LocalHecke.Prime) : Submodule ℂ ↥(spherical n S) where
  carrier := {φ | ∀ p g, φ.val.val (g * centralStep n p) = φ.val.val g}
  zero_mem' := fun _ _ => rfl
  add_mem' := fun a b p g => congrArg₂ (· + ·) (a p g) (b p g)
  smul_mem' := fun c _ a p g => congrArg (c * ·) (a p g)

def projectForm (n : ℕ) (S : Finset LocalHecke.Prime) :=
  Sections.cut (centralSpace n S) (invisible n S)

theorem preserve (m : ℕ) (φ : spherical n S) (rs : List Rows) (hr : rs ∈ blocks n S m) :
    (word rs (projectForm n S m φ).val).val 1 = (word rs φ.val).val 1 := by
  have h := Sections.residual (centralSpace n S) (invisible n S) m φ
  have e := h rs hr
  rw [Submodule.coe_sub,map_sub,Submodule.coe_sub,Pi.sub_apply,sub_eq_zero] at e
  exact e.symm


theorem project_agree (m : ℕ) {x y : spherical n S}
    (h : ∀ rs ∈ blocks n S m, (word rs x.val).val 1 = (word rs y.val).val 1) :
    projectForm n S m x = projectForm n S m y := by
  apply Sections.agree (centralSpace n S) (invisible n S) decreases
  intro rs hr
  rw [Submodule.coe_sub,map_sub,Submodule.coe_sub,Pi.sub_apply,h rs hr,sub_self]

variable (α : LocalHecke.Prime → Fin n → ℂ)

abbrev Stage (S : Finset LocalHecke.Prime) (m : ℕ) :=
  {φ : spherical n S // projectForm n S m φ = φ ∧
    ∀ rs ∈ blocks n S m, (word rs φ.val).val 1 = profile α rs}

theorem unique_stage (m : ℕ) (a b : Stage α S m) : a = b := by
  apply Subtype.ext
  exact a.property.1.symm.trans ((project_agree m
    (fun rs hr => (a.property.2 rs hr).trans (b.property.2 rs hr).symm)).trans b.property.1)

def down (S : Finset LocalHecke.Prime) (m : ℕ) (x : Stage α S (m+1)) : Stage α S m :=
  ⟨projectForm n S m x.val,Sections.earlier (centralSpace n S) _ decreases le_rfl _,
    fun rs hr => (preserve m x.val rs hr).trans (x.property.2 rs (grows (Nat.le_succ m) hr))⟩

theorem stage_cusp (m : ℕ) (a : Stage α S m) :
    IsCuspForm a.val.val.val ∧ a.val.val.val 1 = 1 := by
  have one : a.val.val.val 1 = 1 := a.property.2 [] (Finset.mem_insert_self _ _)
  obtain ⟨co,bd,left,z⟩ := a.val.val.property
  exact ⟨⟨fun h => one_ne_zero (one.symm.trans (congrFun h 1)),co,bd,left,z⟩,one⟩

theorem restriction {m k : ℕ} (h : m ≤ k) (a : Stage α S m) (b : Stage α S k) :
    projectForm n S m b.val = a.val := by
  exact (project_agree m (x:=b.val) (y:=a.val) (fun rs hr =>
    (b.property.2 rs (grows h hr)).trans (a.property.2 rs hr).symm)).trans a.property.1

theorem word_snoc (rs : List Rows) (r : Rows) (φ : space n) :
    word (rs ++ [r]) φ = word rs (sheets r φ) := by
  induction rs with
  | nil => rfl
  | cons s rs ih => exact congrArg (sheets s) ih

def onForms (r : Rows) : Module.End ℂ ↥(spherical n S) :=
  (sheets r).restrict fun φ h p hp => compact_transport r p φ (h p hp)

theorem projected_action (r : Rows) (m : ℕ) :
    ∃ b ≥ m, ∀ k ≥ b, ∀ x : Stage α S k, ∀ y : Stage α S m,
      projectForm n S m (onForms r x.val) = r.expected α • y.val := by
  choose cut ts mem eq val using fun rs : List Rows => captures (rs ++ [r])
  let b := max m ((blocks n S m).sup cut)
  refine ⟨b,le_max_left _ _,fun k hk x y => ?_⟩
  have same := project_agree m (x:=onForms r x.val) (y:=r.expected α • y.val) (by
    intro rs hr
    have le : cut rs ≤ k :=
      (Finset.le_sup hr).trans ((le_max_right _ _).trans hk)
    change (word rs (sheets r x.val.val)).val 1 = _
    rw [← word_snoc,eq rs,x.property.2 _ (grows le (mem rs)),← val rs α,
      Submodule.coe_smul_of_tower,map_smul,Submodule.coe_smul_of_tower,
      Pi.smul_apply,smul_eq_mul,y.property.2 _ hr]
    simp only [profile,List.map_append,List.prod_append,List.map_cons,List.map_nil,
      List.prod_cons,List.prod_nil,mul_one]
    exact mul_comm _ _)
  rw [same,map_smul,y.property.1]

variable [NeZero n] (w : LocalHecke.Prime)

theorem representative_survival (hw : w ∈ S) :
    ∃ β : LocalHecke.Prime → Fin n → ℂ,
      (∀ r : HeckeConstraint n S, r.j = n → r.expected β = 1) ∧
      CompleteSurvival.{0,0} (L:=Stage β S) (down β S) ∧
      ∃! t : Thread (L:=Stage β S) (down β S),
        (∀ m, IsCuspForm (t.val m).val.val.val ∧ (t.val m).val.val.val 1 = 1) ∧
        (∀ m, (t.val m).val ∈ centralSpace n S) ∧
        (∀ m k, m ≤ k → projectForm n S m (t.val k).val = (t.val m).val) ∧
        ∀ r : Rows, ∀ m, ∃ b ≥ m, ∀ k ≥ b,
          projectForm n S m (onForms r (t.val k).val) = r.expected β • (t.val m).val := by
  obtain ⟨β,nz,_,t,ht,_⟩ := primal_survival (n:=n) w hw
  let _ : ∀ m, Subsingleton (Stage β S m) := fun m => ⟨unique_stage β m⟩
  have live (m : ℕ) : ∃ a : Stage β S m, a.val ∈ centralSpace n S := by
    choose cut ok using fun rs : List Rows => reaches w rs
    let k := (blocks n S m).sup cut
    obtain ⟨φ,hφ,read⟩ := (t.val k).property
    let v : spherical n S := ⟨φ,hφ.good⟩
    refine ⟨⟨projectForm n S m v,Sections.earlier (centralSpace n S) _ decreases le_rfl _,fun rs hr => ?_⟩,
      Sections.maps (centralSpace n S) (invisible n S) m (x:=v) hφ.centre⟩
    have ha : admitted w k rs := retained w (Finset.le_sup hr) rs (ok rs)
    exact (preserve m v rs hr).trans (exact_word w β hφ rs ha)
  have cs := (complete_survival.{0,0} (L:=Stage β S) (down β S)).1
  obtain ⟨b⟩ := cs.existence.mpr (fun m => ⟨(live m).choose⟩)
  refine ⟨β,nz,cs,b,⟨fun m => stage_cusp β m _,?_,fun m k h => restriction β h _ _,?_⟩,?_⟩
  · intro m
    rw [unique_stage β m (b.val m) (live m).choose]
    exact (live m).choose_spec
  · intro r m
    obtain ⟨c,le,law⟩ := projected_action β r m
    exact ⟨c,le,fun k hk => law k hk _ _⟩
  · exact fun a _ => Subtype.ext (funext fun m => unique_stage β m _ _)

#print axioms representative_survival
end
end Foundations.NumberTheory.AbelianSurfaces.CyclicCut
