import Foundations.NumberTheory.AbelianSurfaces.PointCounts.CyclicAllArguments
import Foundations.NumberTheory.AbelianSurfaces.PointCounts.CyclicFullSchedule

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
namespace FullHistory
open Preselect

/-- The full family of normalized readers separates the quotient by transient. -/
theorem reader_separation (x : ℕ → ℂ) :
    (∀ ρ : Reader, ρ.L x = 0) ↔ x ∈ transient := by
  refine ⟨fun hx => ?_,fun h ρ => ρ.erase _ h⟩
  by_contra out
  obtain ⟨l,restr,lx⟩ := LinearMap.exists_extend_of_notMem
    (0 : Module.Dual ℂ transient) out (1:ℂ)
  obtain ⟨ρ⟩ := reader_exists
  let σ : Reader := {
    L := ρ.L + (l - l 1 • ρ.L)
    norm := by
      rw [LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,ρ.norm,
        smul_eq_mul,mul_one,sub_self,add_zero]
    erase := by
      intro y hy
      have ly : l y = 0 := LinearMap.congr_fun restr (⟨y,hy⟩ : transient)
      rw [LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,ρ.erase y hy,
        ly,smul_zero,sub_zero,add_zero] }
  have e := hx σ
  change (ρ.L + (l - l 1 • ρ.L)) x = 0 at e
  rw [LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,hx ρ,lx,
    smul_zero,sub_zero,zero_add] at e
  exact one_ne_zero e

theorem averaged (F : Finset LocalHecke.Prime) (hw : w ∈ S) (hn : 1 < n) :
    ∃ (α : LocalHecke.Prime → Fin n → ℂ) (b e : ℕ → Sites n),
      Joint w F e S ∧
      (∀ m, Protect w S F (b m) (e m)) ∧
      (∀ m, (stage w (e m)).val 1 = 1) ∧
      ∀ y, Target w F S y → ∀ ts : List Rows, ∃ k, ∀ m ≥ k,
        (word ts (stage w (e m))).val y = profile α ts * (stage w (e m)).val y := by
  obtain ⟨α,b,top,live,read⟩ := survival (n:=n) w hw
  choose e keep step using fun m => joint_cut w F (blocks n S m) hw (b m)
  have support : Joint w F e S := by
    intro x
    obtain ⟨k,hk⟩ := path_cut x
    refine ⟨k,fun m hm g fix dg ts => ?_⟩
    rw [rotate_word w hw g dg]
    exact step m _ (hk m hm) ⟨g,fix,dg⟩ ts
  have norm (m : ℕ) : (stage w (e m)).val 1 = 1 :=
    (Protect.root w (keep m) []).trans (live m).2
  refine ⟨α,b,e,support,keep,norm,?_⟩
  intro y hy ts
  let x := fun m => (word ts (stage w (e m))).val y
  let z := fun m => (stage w (e m)).val y
  suffices h : x - profile α ts • z ∈ transient by
    obtain ⟨k,hk⟩ := h
    exact ⟨k,fun m hm => sub_eq_zero.mp (hk m hm)⟩
  apply (reader_separation _).mp
  intro ρ
  let f := ρ.field fun m => stage w (e m)
  have root (ts : List Rows) : rawWord ts f 1 = profile α ts := by
    obtain ⟨k,hk⟩ := read ts
    unfold f
    rw [read_word]
    exact (ρ.agrees (y:=fun _ => profile α ts) k
      (fun m hm => (Protect.root w (keep m) ts).trans (hk m hm))).trans (ρ.constant _)
  rw [map_sub,map_smul,smul_eq_mul,sub_eq_zero]
  have eq := target_words w F e ρ α hw hn support root y hy ts
  dsimp only at eq
  rw [read_word] at eq
  exact eq


/-- The auxiliary witness cannot itself be used as the challenge field,
even after selecting stages with the pair thread. -/
theorem averaged_not_field (hw : w ∈ S) (hn : 1 < n) (F : Finset LocalHecke.Prime)
    (e : ℕ → Sites n) (support : Joint w F e S) (j : ℕ → ℕ) (late : ∀ m, m ≤ j m)
    (ρ : Reader) (norm : ρ.field (fun m => stage w (e (j m))) 1 = 1) :
    ¬ Continuous (ρ.field fun m => stage w (e (j m))) := by
  have joint : Joint w F (e ∘ j) S := by
    intro x
    obtain ⟨k,h⟩ := support x
    exact ⟨k, fun m hm => h (j m) (hm.trans (late m))⟩
  exact joint_continuity_test w hw hn F (e ∘ j) joint ρ norm

variable (F : Finset LocalHecke.Prime) (α : LocalHecke.Prime → Fin n → ℂ)

def defect (ts : List Rows) (y : G) : Sites n →ₗ[ℂ] ℂ where
  toFun c := (word ts (stage w c)).val y - profile α ts * (stage w c).val y
  map_add' x y := by
    rw [stage_add,map_add,Submodule.coe_add,Submodule.coe_add,Pi.add_apply,Pi.add_apply,
      mul_add,add_sub_add_comm]
  map_smul' k x := by
    simp only [stage_smul,map_smul,Submodule.coe_smul_of_tower,Pi.smul_apply,
      smul_eq_mul,RingHom.id_apply,mul_sub]
    rw [mul_left_comm (profile α ts)]

/-- Rotate only the Hecke residual, leaving the individual point readings free. -/
def JointRows (e : ℕ → Sites n) (S : Finset LocalHecke.Prime) : Prop :=
  ∀ (x : List (Address n S)) (u : List (HeckeConstraint n S)), ∃ k, ∀ m ≥ k,
    ∀ g : allowed w F n,
    defect w α u (endAtPath x * shiftBy g.val) (e m) = defect w α u (endAtPath x) (e m)

def restrictions (S : Finset LocalHecke.Prime) (m : ℕ) : Submodule ℂ (Sites n) where
  carrier := {c | ∀ y ∈ ends (blocks n S m), ∀ u ∈ blocks n S m,
    (Target w F S y → defect w α u y c = 0) ∧
    ∀ g : allowed w F n, defect w α u (y * shiftBy g.val) c = defect w α u y c}
  zero_mem' := fun _ _ _ _ => ⟨fun _ => map_zero _,fun _ => (map_zero _).trans (map_zero _).symm⟩
  add_mem' := by
    intro x y hx hy z hz u hu
    obtain ⟨vx,rx⟩ := hx z hz u hu
    obtain ⟨vy,ry⟩ := hy z hz u hu
    constructor
    · intro h
      rw [map_add,vx h,vy h,add_zero]
    intro g
    rw [map_add,rx g,ry g,map_add]
  smul_mem' := by
    intro k x hx z hz u hu
    obtain ⟨vx,rx⟩ := hx z hz u hu
    constructor
    · intro h
      rw [map_smul,vx h,smul_zero]
    intro g
    rw [map_smul,rx g,map_smul]

def select (S : Finset LocalHecke.Prime) (m : ℕ) (b : Sites n) :=
  b - Sections.raw (Preselect.invisible w F S) (restrictions w F α S m) b

theorem keeps (m : ℕ) (b d : Sites n) (saved : Protect w S F b d)
    (hd : d ∈ restrictions w F α S m) :
    Protect w S F b (select w F α S m b) := by
  have diff : b-d ∈ Preselect.invisible w F S := by
    intro x nd sub ts
    rw [stage_sub,map_sub,Submodule.coe_sub,Pi.sub_apply,saved x nd sub ts,sub_self]
  have h := Sections.stays (Preselect.invisible w F S) (restrictions w F α S m) diff
  rw [map_sub,Sections.erase _ _ hd,sub_zero] at h
  intro x nd sub ts
  rw [select,stage_sub,map_sub,Submodule.coe_sub,Pi.sub_apply,h x nd sub ts,sub_zero]
namespace Occupation

variable (F : Finset LocalHecke.Prime) (ts : List (HeckeConstraint n S))

omit [NeZero n] in
theorem path_of_route (a : Route ts) : ∃ x : List Addr, endAtPath x = walk ts a := by
  suffices h : ∀ l : List Addr, ∃ x : List Addr,
      endAtPath x = endAtPath l * walk ts a by
    obtain ⟨x,hx⟩ := h []
    change endAtPath x = 1 * walk ts a at hx
    rw [one_mul] at hx
    exact ⟨x,hx⟩
  induction ts with
  | nil => exact fun l => ⟨l,(mul_one (endAtPath l)).symm⟩
  | cons r ts ih =>
    intro l
    change r.Sheet × Route ts at a
    obtain ⟨x,hx⟩ := ih a.2 (⟨r,a.1⟩::l)
    change endAtPath x = endAtPath l * point r a.1 * walk ts a.2 at hx
    exact ⟨x,hx.trans (mul_assoc (endAtPath l) (point r a.1) (walk ts a.2))⟩

end Occupation

theorem word_history (hw : w ∈ S) (hn : 1 < n) :
    ∃ (β : LocalHecke.Prime → Fin n → ℂ) (b c : ℕ → Sites n),
      JointRows w F β c S ∧
      (∀ m, Protect w S F (b m) (c m)) ∧
      (∀ m, (stage w (c m)).val 1 = 1) ∧
      ∀ y, Target w F S y → ∀ ts : List Rows, ∃ k, ∀ m ≥ k,
        (word ts (stage w (c m))).val y = profile β ts * (stage w (c m)).val y := by
  obtain ⟨β,b,e,joint,save,norm,words⟩ := averaged w F hw hn
  have ready (m : ℕ) : ∃ k, e k ∈ restrictions w F β S m := by
    let I := ↥((ends (blocks n S m)) ×ˢ (blocks n S m))
    have step (i : I) : ∃ k, ∀ l ≥ k,
        (Target w F S i.val.1 → defect w β i.val.2 i.val.1 (e l) = 0) ∧
        ∀ g : allowed w F n, defect w β i.val.2 (i.val.1 * shiftBy g.val) (e l) =
          defect w β i.val.2 i.val.1 (e l) := by
      obtain ⟨u,_,hu⟩ := Finset.mem_biUnion.mp (Finset.mem_product.mp i.property).1
      obtain ⟨a,eq⟩ := Shared.site_walk u 1 i.val.1 hu
      obtain ⟨x,hx⟩ := Occupation.path_of_route u a
      rw [one_mul,← hx] at eq
      obtain ⟨k,hk⟩ := joint x
      have start : ∃ j, ∀ l ≥ j, Target w F S i.val.1 →
          defect w β i.val.2 i.val.1 (e l) = 0 := by
        by_cases hit : Target w F S i.val.1
        · obtain ⟨j,hj⟩ := words _ hit i.val.2
          exact ⟨j,fun l hl _ => sub_eq_zero.mpr (hj l hl)⟩
        exact ⟨0,fun _ _ h => (hit h).elim⟩
      obtain ⟨j,hj⟩ := start
      refine ⟨max j k,?_⟩
      intro l hl
      obtain ⟨h₁,h₂⟩ := max_le_iff.mp hl
      refine ⟨hj l h₁,?_⟩
      intro g
      have row (v : List Rows) :
          (word v (stage w (e l))).val (i.val.1 * shiftBy g.val) =
          (word v (stage w (e l))).val i.val.1 := by
        have h := hk l h₂ g.val g.property.1 g.property.2 v
        rw [rotate_word w hw _ g.property.2] at h
        rw [eq]
        exact h
      exact congrArg₂ (· - ·) (row i.val.2) (congrArg (profile β i.val.2 * ·) (row []))
    choose cut ok using step
    refine ⟨Finset.univ.sup cut,?_⟩
    intro y hy u hu
    let i : I := ⟨(y,u),Finset.mem_product.mpr ⟨hy,hu⟩⟩
    exact ok i _ (Finset.le_sup (Finset.mem_univ i))
  choose k hk using ready
  let d m := b (k m)
  let c m := select w F β S m (d m)
  have safe (m) : Protect w S F (d m) (c m) := keeps w F β _ _ _ (save (k m)) (hk m)
  have mem (m) : c m ∈ restrictions w F β S m :=
    Sections.remainder (Preselect.invisible w F S) _ (d m)
  have atPath (x : List Addr) (u : List Rows) : ∃ h, ∀ m ≥ h,
      (Target w F S (endAtPath x) → defect w β u (endAtPath x) (c m) = 0) ∧
      ∀ g : allowed w F n, defect w β u (endAtPath x * shiftBy g.val) (c m) =
        defect w β u (endAtPath x) (c m) := by
    obtain ⟨l,hl⟩ := path_cut x
    obtain ⟨j,v,hv,op,val⟩ := captures u
    refine ⟨max l j,?_⟩
    intro m hm
    obtain ⟨h₁,h₂⟩ := max_le_iff.mp hm
    have same (y : G) : defect w β u y = defect w β v y := by
      apply LinearMap.ext
      intro b
      simp only [defect,LinearMap.coe_mk,AddHom.coe_mk,op,val]
    simp only [same]
    exact mem m _ (hl m h₁) v (grows h₂ hv)
  refine ⟨β,d,c,?_,safe,?_,?_⟩
  · intro x u
    obtain ⟨h,hh⟩ := atPath x u
    exact ⟨h,fun m hm => (hh m hm).2⟩
  · intro m
    exact (Protect.root w (safe m) []).trans
      ((Protect.root w (save (k m)) []).symm.trans (norm (k m)))
  intro y hy u
  obtain ⟨x,hx,ev⟩ := representative w F hw y hy
  obtain ⟨h,hh⟩ := atPath x u
  refine ⟨h,?_⟩
  intro m hm
  have first : (stage w (c m)).val y = (stage w (c m)).val (endAtPath x) := ev _ []
  rw [ev _ u,first]
  exact sub_eq_zero.mp ((hh m hm).1 hx)

#print axioms averaged_not_field
#print axioms word_history
end FullHistory
end Individual
end
end Foundations.NumberTheory.AbelianSurfaces.CyclicCut
