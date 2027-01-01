import Foundations.NumberTheory.AbelianSurfaces.PointCounts.CyclicCharacter

namespace Foundations.NumberTheory.AbelianSurfaces.CyclicCut
open LocalHecke Matrix PointCounts.GlobalGLn PointCounts.GLOrbitTransport
open Foundations.Logic.Survival NumberField RamanujanBound.Statement
open scoped Classical NumberField.AdeleRing
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000

section Filtration
variable {V : Type} [AddCommMonoid V] [Module ℂ V] {I : Type}
    (v : V) (T : I → Module.End ℂ V) (code : Set.range T ↪ ℕ)

def menu (m : ℕ) : Finset (Set.range T) := (Finset.range m).preimage code code.injective.injOn

def tests : ℕ → Finset V
  | 0 => {v}
  | m+1 =>
    let E := tests m
    E ∪ ((menu T code (m+1)) ×ˢ E).image (fun z => z.1.val z.2)

theorem tests_mono : Monotone (tests v T code) :=
  monotone_nat_of_le_succ fun m => by
    rw [tests]
    exact Finset.subset_union_left

theorem starts (m : ℕ) : v ∈ tests v T code m :=
  tests_mono v T code (Nat.zero_le m) (by rw [tests]; exact Finset.mem_singleton_self _)

theorem append_test (r : I) (x : V) (m : ℕ) (h : x ∈ tests v T code m) :
    ∃ k, T r x ∈ tests v T code k := by
  let t : Set.range T := ⟨T r,r,rfl⟩
  let b := max m (code t)
  refine ⟨b+1,?_⟩
  rw [tests]
  apply Finset.mem_union_right
  refine Finset.mem_image.mpr ⟨(t,x),Finset.mem_product.mpr ⟨?_,?_⟩,rfl⟩
  · exact Finset.mem_preimage.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le (le_max_right _ _)))
  · exact tests_mono v T code (le_max_left m _) h

variable (d : I → ℂ) (R : Set (V →ₗ[ℂ] ℂ))

/-- Tables identify samples only when all readings on this finite test space agree. -/
def Table (m : ℕ) := {f : ↥(tests v T code m) → ℂ //
  ∃ l ∈ R, (∀ x, f x = l x.val) ∧ l v = 1 ∧
    ∀ i x, x ∈ tests v T code m → T i x ∈ tests v T code m → l (T i x) = d i * l x}

theorem forced (m : ℕ) (a b : Table v T code d R m) : a = b := by
  obtain ⟨f,_,ef,one,fa⟩ := a.property
  obtain ⟨g,_,eg,two,gb⟩ := b.property
  have agree (k : ℕ) (le : k ≤ m) : ∀ x ∈ tests v T code k, f x = g x := by
    induction k with
    | zero =>
      rw [tests]
      intro x hx
      rw [Finset.mem_singleton.mp hx,one,two]
    | succ k ih =>
      have old := ih (Nat.le_of_succ_le le)
      intro x hx
      have full := tests_mono v T code le hx
      rw [tests] at hx
      rcases Finset.mem_union.mp hx with h|h
      · exact old _ h
      obtain ⟨⟨t,y⟩,hy,rfl⟩ := Finset.mem_image.mp h
      obtain ⟨_,i,rfl⟩ := t
      have prev := (Finset.mem_product.mp hy).2
      have up := tests_mono v T code (Nat.le_of_succ_le le) prev
      change f (T i y) = g (T i y)
      rw [fa i y up full,gb i y up full,old _ prev]
  exact Subtype.ext (funext fun x => (ef x).trans ((agree m le_rfl _ x.property).trans (eg x).symm))

def truncate (m : ℕ) (a : Table v T code d R (m+1)) : Table v T code d R m := by
  have sub := tests_mono v T code (Nat.le_succ m)
  refine ⟨fun x => a.val ⟨x.val,sub x.property⟩,?_⟩
  obtain ⟨l,hl,eq,one,law⟩ := a.property
  exact ⟨l,hl,fun x => eq _,one,fun i x u z => law i x (sub u) (sub z)⟩

end Filtration

variable {n : ℕ} [NeZero n] (w : LocalHecke.Prime) {S : Finset LocalHecke.Prime}

abbrev Sites (n : ℕ) := GL (Fin n) 𝔸[ℚ] →₀ ℂ

def probe (c : Sites n) : Module.Dual ℂ ↥(sourceOrbit (n:=n) w S) where
  toFun x := c.sum (fun g a => a * x.val.val g)
  map_add' x y := by
    simp only [Finsupp.sum,Submodule.coe_add,Pi.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul' a x := by
    simp only [Finsupp.sum,Submodule.coe_smul_of_tower,Pi.smul_apply,smul_eq_mul,
      RingHom.id_apply,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

def realize (c : Sites n) : space n →ₗ[ℂ] space n :=
  c.sum fun g a => a • transport g

theorem probe_eq (c : Sites n) (x : sourceOrbit (n:=n) w S) :
    (realize c x.val).val 1 = probe w c x := by
  simp only [realize,Finsupp.sum,LinearMap.sum_apply,LinearMap.smul_apply,
    Submodule.coe_sum,Finset.sum_apply,Submodule.coe_smul_of_tower,Pi.smul_apply,
    smul_eq_mul]
  change (∑ g ∈ c.support, c g * x.val.val (1*g)) = _
  simp only [one_mul]
  rfl

theorem realize_cusp (c : Sites n) (h : probe w c (start w S) = 1) :
    IsCuspForm (realize c (source w n)).val := by
  obtain ⟨cont,bd,left,zero⟩ := (realize c (source w n)).property
  refine ⟨?_,cont,bd,left,zero⟩
  intro dead
  have one := (probe_eq w c (start w S)).trans h
  change (realize c (source w n)).val 1 = 1 at one
  rw [dead] at one
  exact zero_ne_one one

abbrev Code (n : ℕ) [NeZero n] (w : LocalHecke.Prime) (S : Finset LocalHecke.Prime) :=
  Set.range (action (n:=n) (S:=S) w) ↪ ℕ

def coding (n : ℕ) [NeZero n] (w : LocalHecke.Prime) (S : Finset LocalHecke.Prime) :
    Code n w S := by
  let _ := Set.countable_coe_iff.mpr (action_countable (n:=n) (S:=S) w)
  exact (nonempty_embedding_nat _).some

abbrev windowTests (n : ℕ) [NeZero n] (w : LocalHecke.Prime) (S : Finset LocalHecke.Prime) :=
  tests (start (n:=n) w S) (action w) (coding n w S)

set_option maxHeartbeats 3000000 in
theorem covers_orbit (x : sourceOrbit (n:=n) w S) :
    ∃ m, x ∈ Submodule.span ℂ (↑(windowTests n w S m) : Set ↥(sourceOrbit (n:=n) w S)) := by
  let W (m : ℕ) := Submodule.span ℂ (↑(windowTests n w S m) : Set ↥(sourceOrbit (n:=n) w S))
  have mono : Monotone W := fun _ _ h =>
    Submodule.span_mono (Finset.coe_subset.mpr (tests_mono _ _ _ h))
  obtain ⟨x,hx⟩ := x
  change x ∈ Submodule.span ℂ _ at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨rs,rfl⟩ := hx
    have step (s : List (HeckeConstraint n S)) :
        ∃ m, (⟨word s (source w n),Submodule.subset_span ⟨s,rfl⟩⟩ : sourceOrbit w S) ∈
          windowTests n w S m := by
      induction s with
      | nil => exact ⟨0,starts _ _ _ _⟩
      | cons r rs ih =>
        obtain ⟨m,h⟩ := ih
        exact append_test _ _ _ r _ m h
    obtain ⟨m,h⟩ := step rs
    exact ⟨m,Submodule.subset_span h⟩
  | zero => exact ⟨0,(W 0).zero_mem⟩
  | add x y hx hy a b =>
    obtain ⟨i,hi⟩ := a
    obtain ⟨j,hj⟩ := b
    exact ⟨max i j,(W _).add_mem (mono (le_max_left i j) hi) (mono (le_max_right i j) hj)⟩
  | smul c x hx a =>
    obtain ⟨i,hi⟩ := a
    exact ⟨i,(W i).smul_mem c hi⟩

variable (α : LocalHecke.Prime → Fin n → ℂ)

abbrev readings (S : Finset LocalHecke.Prime) :=
  Table (start (n:=n) w S) (action w) (coding n w S)
    (fun r => HeckeConstraint.expected α r) (Set.range (probe w))

abbrev forget (S : Finset LocalHecke.Prime) :=
  truncate (start (n:=n) w S) (action w) (coding n w S)
    (fun r => HeckeConstraint.expected α r) (Set.range (probe w))

theorem unique_readings (m : ℕ) (a b : readings w α S m) : a = b :=
  forced _ _ _ _ _ m a b

theorem sampling_survival (hw : w ∈ S) :
    ∃ (β : LocalHecke.Prime → Fin n → ℂ) (L : Module.Dual ℂ ↥(sourceOrbit (n:=n) w S)),
      (∀ r : HeckeConstraint n S, r.j = n → r.expected β = 1) ∧
      L (start w S) = 1 ∧
      (∀ r : HeckeConstraint n S, ∀ x, L (action w r x) = r.expected β * L x) ∧
      CompleteSurvival.{0,0} (L:=readings w β S) (forget w β S) ∧
      ∃! b : Thread (L:=readings w β S) (forget w β S),
        ∀ m x, (b.val m).val x = L x.val := by
  obtain ⟨L,β,nz,one,law⟩ := dual_satake (n:=n) w hw
  let _ : ∀ m, Subsingleton (readings w β S m) := fun m => ⟨unique_readings w β m⟩
  have level (m : ℕ) : ∃ a : readings w β S m, ∀ x, a.val x = L x.val := by
    obtain ⟨c,hc⟩ := finite_readout w L (windowTests n w S m)
    refine ⟨⟨fun x => L x.val,probe w c,⟨c,rfl⟩,
      fun x => (hc _ x.property).symm,?_,?_⟩,fun _ => rfl⟩
    · exact (hc _ (starts _ _ _ m)).trans one
    · intro r x hx hy
      exact (hc _ hy).trans ((law r x).trans (congrArg (r.expected β * ·) (hc _ hx).symm))
  have cs := (complete_survival.{0,0} (L:=readings w β S) (forget w β S)).1
  obtain ⟨b⟩ := cs.existence.mpr fun m => ⟨(level m).choose⟩
  refine ⟨β,L,nz,one,law,cs,b,fun m => ?_,fun a _ => ?_⟩
  · rw [unique_readings w β m (b.val m) (level m).choose]
    exact (level m).choose_spec
  · exact Subtype.ext (funext fun m => unique_readings w β m _ _)

theorem sampled_forms (hw : w ∈ S) :
    ∃ (β : LocalHecke.Prime → Fin n → ℂ) (c : ℕ → Sites n)
      (L : Module.Dual ℂ ↥(sourceOrbit (n:=n) w S)),
      (∀ m, IsCuspForm (realize (c m) (source w n)).val ∧
        (realize (c m) (source w n)).val 1 = 1) ∧
      (∀ x : sourceOrbit (n:=n) w S, ∃ k, ∀ m ≥ k, (realize (c m) x.val).val 1 = L x) ∧
      ∀ r : HeckeConstraint n S, ∀ x : sourceOrbit (n:=n) w S, ∃ k, ∀ m ≥ k,
        (realize (c m) (sheets r x.val)).val 1 =
          r.expected β * (realize (c m) x.val).val 1 := by
  obtain ⟨β,L,_,one,law,_,b,hb,_⟩ := sampling_survival (n:=n) w hw
  have stage (m : ℕ) : ∃ c : Sites n, ∀ x ∈ windowTests n w S m, probe w c x = L x := by
    obtain ⟨_,⟨c,rfl⟩,eq,_,_⟩ := (b.val m).property
    exact ⟨c,fun x hx => (eq ⟨x,hx⟩).symm.trans (hb m ⟨x,hx⟩)⟩
  choose c read using stage
  have across (x : sourceOrbit (n:=n) w S) : ∃ k, ∀ m ≥ k,
      (realize (c m) x.val).val 1 = L x := by
    obtain ⟨k,hk⟩ := covers_orbit w x
    refine ⟨k,fun m hm => ?_⟩
    rw [probe_eq w (c m) x]
    exact LinearMap.eqOn_span (f:=probe w (c m)) (g:=L) (s:=↑(windowTests n w S k))
      (fun ⦃a⦄ ha => read m a (tests_mono _ _ _ hm ha)) hk
  refine ⟨β,c,L,fun m => ?_,across,fun r x => ?_⟩
  · have h : probe w (c m) (start w S) = 1 := (read m _ (starts _ _ _ _)).trans one
    exact ⟨realize_cusp w _ h,(probe_eq w (c m) (start w S)).trans h⟩
  obtain ⟨i,hi⟩ := across x
  obtain ⟨j,hj⟩ := across (action w r x)
  refine ⟨max i j,fun m hm => ?_⟩
  exact (hj m ((le_max_right i j).trans hm)).trans ((law r x).trans
    (congrArg (r.expected β * ·) (hi m ((le_max_left i j).trans hm)).symm))

#print axioms sampled_forms
#print axioms sampling_survival
end
end Foundations.NumberTheory.AbelianSurfaces.CyclicCut
