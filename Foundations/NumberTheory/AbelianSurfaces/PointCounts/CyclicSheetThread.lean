import Foundations.NumberTheory.AbelianSurfaces.PointCounts.CyclicSheetAverage

namespace Foundations.NumberTheory.AbelianSurfaces.CyclicCut
open LocalHecke Matrix PointCounts.GlobalGLn PointCounts.GLOrbitTransport
open PointCounts.GlobalGLn.Challenge ATG ATG.Phase Scalar.Places Scalar.Betti
open Foundations.Logic.Survival NumberField RamanujanBound.Statement
open scoped Classical NumberField.AdeleRing
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
variable {n : ℕ} {S : Finset LocalHecke.Prime}
local notation "Rows" => HeckeConstraint n S
local notation "G" => GL (Fin n) 𝔸[ℚ]
local notation "Steps" => List (CentralStep n S)
local instance sheetSpace : AddCommGroup ↥(space n) := Submodule.addCommGroup _
local instance sheetSph : AddCommGroup ↥(spherical n S) := Submodule.addCommGroup _

def rowLabels (n : ℕ) (S : Finset LocalHecke.Prime) :
    Set.range (label (n:=n) (S:=S)) ↪ ℕ := by
  let _ : Countable LocalHecke.Prime := count_places ℚ
  exact (nonempty_embedding_nat _).some

def active (n : ℕ) (S : Finset LocalHecke.Prime) (m : ℕ) :=
  (Finset.range m).preimage (rowLabels n S) (rowLabels n S).injective.injOn

def selected (n : ℕ) (S : Finset LocalHecke.Prime) (m : ℕ)
    (i : ↥(active n S m)) := canon i.val

def balanced (m : ℕ) (x : spherical n S) : spherical n S :=
  ⟨meanOp (selected n S m) x.val,fun p hp => mean_good _ _ _ (x.property p hp)⟩

theorem balanced_fixed (m : ℕ) (x : spherical n S) (hx : x ∈ centralSpace n S) :
    balanced m x ∈ centralSpace n S :=
  mean_central (selected n S m) x.val hx

theorem balanced_keeps (m : ℕ) (x : spherical n S) (hx : x ∈ centralSpace n S)
    (a : Steps) (rs : List Rows) :
    (word rs (balanced m x).val).val (travel a)⁻¹ = (word rs x.val).val (travel a)⁻¹ := by
  have u := fixed_read (balanced m x) (balanced_fixed m x hx) a rs 1
  have v := fixed_read x hx a rs 1
  rw [one_mul] at u v
  rw [u,v]
  change (word rs (meanOp (selected n S m) x.val)).val 1 = _
  rw [mean_word _ _ x.property,mean_one]

theorem retract_mean (m : ℕ) (x : spherical n S) (hx : x ∈ centralSpace n S) (k : ℕ) :
    recut n S k (balanced m x) = recut n S k x := by
  apply Sections.agree (centralSpace n S) (unseen n S) unseen_anti
  intro a _ rs _
  rw [Submodule.coe_sub,map_sub,Submodule.coe_sub,Pi.sub_apply,balanced_keeps m x hx,sub_self]

variable (β : LocalHecke.Prime → Fin n → ℂ)

abbrev SheetLevel (S : Finset LocalHecke.Prime) (m : ℕ) :=
  { x : spherical n S // ∃ y : Reversible β S m,
    y.val ∈ centralSpace n S ∧ x = balanced m y.val }

theorem only_sheet (m : ℕ) (a b : SheetLevel β S m) : a = b := by
  obtain ⟨x,_,ax⟩ := a.property
  obtain ⟨y,_,by'⟩ := b.property
  exact Subtype.ext (ax.trans ((congrArg (fun z : Reversible β S m => balanced m z.val)
    (only_one β m x y)).trans by'.symm))

def dropSheet (S : Finset LocalHecke.Prime) (m : ℕ) (x : SheetLevel β S (m+1)) :
    SheetLevel β S m := by
  refine ⟨balanced m (recut n S m x.val),?_⟩
  obtain ⟨y,hy,eq⟩ := x.property
  rw [eq,retract_mean _ _ hy]
  exact ⟨retreat β S m y,Sections.maps _ _ m hy,rfl⟩

theorem sheet_cusp (m : ℕ) (x : SheetLevel β S m) :
    IsCuspForm x.val.val.val ∧ x.val.val.val 1 = 1 ∧ x.val ∈ centralSpace n S := by
  obtain ⟨y,hy,h⟩ := x.property
  rw [h]
  have e := y.property.2 [] (Finset.mem_insert_self _ _) [] (Finset.mem_insert_self _ _)
  change y.val.val.val (1:G)⁻¹ = (1:ℂ) / 1 at e
  rw [inv_one,div_one] at e
  have one : (balanced m y.val).val.val 1 = 1 := (mean_one _ _).trans e
  obtain ⟨co,bd,left,z⟩ := (balanced m y.val).val.property
  exact ⟨⟨fun h => one_ne_zero (one.symm.trans (congrFun h 1)),co,bd,left,z⟩,
    one,balanced_fixed m y.val hy⟩

theorem sheet_survival [NeZero n] (w : LocalHecke.Prime) (hw : w ∈ S) :
    ∃ α : LocalHecke.Prime → Fin n → ℂ,
      (∀ r : Rows, r.j = n → r.expected α = 1) ∧
      CompleteSurvival.{0,0} (L:=SheetLevel α S) (dropSheet α S) ∧
      ∃! b : Thread (L:=SheetLevel α S) (dropSheet α S),
        (∀ m, IsCuspForm (b.val m).val.val.val ∧ (b.val m).val.val.val 1 = 1 ∧
          (b.val m).val ∈ centralSpace n S) ∧
        ∀ rs : List Rows, ∃ k, ∀ m ≥ k,
          (word rs (b.val m).val.val).val 1 = profile α rs := by
  obtain ⟨α,top,_,t,⟨live,_,read⟩,_⟩ := inverse_survival (n:=n) w hw
  let _ : ∀ m, Subsingleton (SheetLevel α S m) := fun m => ⟨only_sheet α m⟩
  have full (m : ℕ) : Nonempty (SheetLevel α S m) :=
    ⟨⟨_,t.val m,(live m).2,rfl⟩⟩
  have cs := (complete_survival.{0,0} (L:=SheetLevel α S) (dropSheet α S)).1
  obtain ⟨b⟩ := cs.existence.mpr full
  refine ⟨α,top,cs,b,⟨fun m => sheet_cusp α m _,fun rs => ?_⟩,
    fun a _ => Subtype.ext (funext fun m => only_sheet α m _ _)⟩
  obtain ⟨k,hk⟩ := read rs
  refine ⟨k,fun m hm => ?_⟩
  obtain ⟨y,hy,eq⟩ := (b.val m).property
  have e := hk m hm []
  change (word rs _).val (1:G)⁻¹ = _ / (1:ℂ) at e
  rw [inv_one,div_one] at e
  have same := balanced_keeps m (t.val m).val (live m).2 [] rs
  change (word rs _).val (1:G)⁻¹ = (word rs _).val (1:G)⁻¹ at same
  rw [inv_one] at same
  rw [eq,only_one α m y (t.val m)]
  exact same.trans e


theorem swap_label {a b : Rows} (h : label a = label b) (φ : space n) (rs : List Rows)
    (all : ∀ s : a.Sheet, (word rs φ).val (point a s) = (word (a::rs) φ).val 1 / a.degree) :
    ∀ s : b.Sheet, (word rs φ).val (point b s) = (word (b::rs) φ).val 1 / b.degree := by
  obtain ⟨p,hp,π,hπ,i,li,hi,g⟩ := a
  obtain ⟨q,hq,ρ,hρ,j,lj,hj,z⟩ := b
  change (p,i) = (q,j) at h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
  exact all

theorem individual (t : Rows) :
    ∃ k, ∀ m ≥ k, ∀ x : SheetLevel β S m, ∀ rs : List Rows, ∀ s : t.Sheet,
      (word rs x.val.val).val (point t s) = (word (t::rs) x.val.val).val 1 / t.degree := by
  let i : Set.range (label (n:=n) (S:=S)) := ⟨label t,t,rfl⟩
  refine ⟨rowLabels n S i + 1,fun m hm x rs => ?_⟩
  let j : ↥(active n S m) := ⟨i,Finset.mem_preimage.mpr (Finset.mem_range.mpr hm)⟩
  have h : label (selected n S m j) = label t := i.property.choose_spec
  apply swap_label h
  obtain ⟨y,_,eq⟩ := x.property
  rw [eq]
  intro s
  let r := selected n S m j
  have base : (word (r::rs) (balanced m y.val).val).val 1 = (word (r::rs) y.val.val).val 1 := by
    change (word (r::rs) (meanOp (selected n S m) y.val.val)).val 1 = _
    rw [mean_word _ _ y.val.property,mean_one]
  exact (sheet_read (selected n S m) j y.val.val y.val.property rs s).trans
    (congrArg (· / (r.degree : ℂ)) base.symm)

theorem every_child [NeZero n] (w : LocalHecke.Prime) (hw : w ∈ S) :
    ∃ (α : LocalHecke.Prime → Fin n → ℂ) (b : Thread (L:=SheetLevel α S) (dropSheet α S)),
      (∀ m, IsCuspForm (b.val m).val.val.val ∧ (b.val m).val.val.val 1 = 1 ∧
        (∀ p ∉ S, IsUnramified p (b.val m).val.val.val) ∧
        ∀ r : Rows, r.j = n → ∀ g : G, equation (b.val m).val.val.val α r g) ∧
      ∀ t r : Rows, ∀ rs : List Rows, ∃ k, ∀ m ≥ k, ∀ s : t.Sheet,
        ∀ γ : GL (Fin n) ℚ, ∀ u : goodMoves n S, ∀ a : Steps,
        let z := ratAdele n γ * (point t s * (travel a)⁻¹) * u.val
        (word rs (b.val m).val.val).val z = t.expected α * profile α rs / t.degree ∧
        equation (word rs (b.val m).val.val).val α r z := by
  obtain ⟨α,top,_,b,⟨good,read⟩,_⟩ := sheet_survival (n:=n) w hw
  refine ⟨α,b,fun m => ⟨(good m).1,(good m).2.1,(b.val m).val.property,?_⟩,?_⟩
  · intro r hr g
    have ur := (b.val m).val.property r.p r.hp
    rw [equation,as_sum r _ ur,central_action r hr _ ur,top r hr,one_mul]
    exact (good m).2.2 r.p g
  intro t r rs
  obtain ⟨i,hi⟩ := individual α t
  obtain ⟨j,hj⟩ := read (t::rs)
  obtain ⟨l,hl⟩ := read (t::r::rs)
  refine ⟨max i (max j l),fun m hm s γ u a => ?_⟩
  let x := (b.val m).val
  let z := ratAdele n γ * (point t s * (travel a)⁻¹) * u.val
  obtain ⟨mi,mjl⟩ := max_le_iff.mp hm
  obtain ⟨mj,ml⟩ := max_le_iff.mp mjl
  have eval (ts : List Rows) :
      (word ts x.val).val z = (word (t::ts) x.val).val 1 / t.degree := by
    unfold z
    rw [same_value _ (homogeneous_word x.val x.property ts),
      fixed_read x (good m).2.2 a ts (point t s)]
    exact hi m mi (b.val m) ts s
  have h0 : (word rs x.val).val z = t.expected α * profile α rs / t.degree :=
    (eval rs).trans (congrArg (· / (t.degree:ℂ)) (hj m mj))
  refine ⟨h0,?_⟩
  rw [equation,as_sum r _ (homogeneous_word x.val x.property rs r.p r.hp)]
  change (word (r::rs) x.val).val z = r.expected α * (word rs x.val).val z
  rw [eval,h0,hl m ml]
  change t.expected α * (r.expected α * profile α rs) / (t.degree:ℂ) = _
  rw [mul_left_comm,mul_div_assoc]

#print axioms sheet_survival
#print axioms every_child
end
end Foundations.NumberTheory.AbelianSurfaces.CyclicCut
