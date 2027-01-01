import Foundations.NumberTheory.AbelianSurfaces.PointCounts.CyclicExactFrames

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

attribute [local instance] routeFinite

namespace Shared

/-- A cut can introduce new real frames and previously unseen words, or
revisit a prime at any depth. Its past is retained by the kernel below. -/
structure Window (n : ℕ) (S : Finset P) where
  frames : Finset (GL (Fin n) ℝ)
  words : Finset (List (HeckeConstraint n S))
  rows : Finset (HeckeConstraint n S)

variable (W : ℕ → Window n S)

def seen (m : ℕ) (z : G) : Prop :=
  z = 1 ∨ ∃ i ≤ m, ∃ x ∈ columns (W i).words (W i).rows,
    ∃ y ∈ frameOrbit (W i).frames, z = y*x

omit [NeZero n] in
theorem seen_mono {m k : ℕ} (le : m ≤ k) {z : G} (h : seen W m z) : seen W k z := by
  rcases h with h | ⟨i,hi,rest⟩
  · exact Or.inl h
  exact Or.inr ⟨i,hi.trans le,rest⟩

def kernel (m : ℕ) : Submodule ℂ (Sites n) where
  carrier := {d | ∀ z, seen W m z → (stage w d).val z = 0}
  zero_mem' := fun z _ => by rw [stage_linear,map_zero]
  add_mem' := by
    intro c d hc hd z hz
    rw [stage_add,Submodule.coe_add,Pi.add_apply,hc z hz,hd z hz,add_zero]
  smul_mem' := by
    intro a c hc z hz
    rw [stage_smul,Submodule.coe_smul_of_tower,Pi.smul_apply,hc z hz,smul_zero]

theorem kernel_anti : Antitone (kernel w W) :=
  fun _ _ le _ h z hz => h z (seen_mono W le hz)

abbrev family (c : ℕ → Sites n) := Submodule.span ℂ (Set.range c)

variable (c : ℕ → Sites n) (ρ : Reader)

def proj := Sections.cut (family c) (kernel w W)

theorem retains (m : ℕ) (d : Sites n) (z : G) (hz : seen W m z) :
    (stage w (proj w W c m d)).val z = (stage w d).val z := by
  have e := Sections.residual (family c) (kernel w W) m d
  have h := e z hz
  rw [stage_sub,Submodule.coe_sub,Pi.sub_apply,sub_eq_zero] at h
  exact h.symm

omit [NeZero n] in
theorem columns_mono {u v : Finset (List Rows)} {a b : Finset Rows}
    (hu : u ⊆ v) (ha : a ⊆ b) : columns u a ⊆ columns v b := by
  apply Finset.insert_subset_insert
  intro z hz
  obtain ⟨ts,ht,h⟩ := Finset.mem_biUnion.mp hz
  exact Finset.mem_biUnion.mpr ⟨ts,Finset.union_subset_union hu (Finset.image_mono _ ha) ht,h⟩

/-- One simultaneous representative for the whole cut, including the
normalization. No extension is selected separately for a single row. -/
theorem supply (hw : w ∈ S) (m : ℕ) :
    ∃ d ∈ family c, ∀ z, seen W m z →
      (stage w d).val z = ρ.field (fun l => stage w (c l)) z := by
  let J := Finset.range (m+1)
  let U := J.biUnion fun i => (W i).frames
  let V := J.biUnion fun i => (W i).words
  let Q := J.biUnion fun i => (W i).rows
  obtain ⟨d,⟨a,eq⟩,one,hit⟩ := table_sites w hw c ρ U V Q m
  refine ⟨d,?_,?_⟩
  · rw [eq,Finsupp.sum]
    exact (family c).sum_mem fun i _ =>
      (family c).smul_mem _ (Submodule.subset_span (Set.mem_range_self i.val))
  intro z hz
  rcases hz with rfl | ⟨i,hi,x,hx,y,hy,rfl⟩
  · exact one
  have mem : i ∈ J := Finset.mem_range.mpr (Nat.lt_succ_of_le hi)
  have us : (W i).frames ⊆ U := fun z h => Finset.mem_biUnion.mpr ⟨i,mem,h⟩
  have vs : (W i).words ⊆ V := fun z h => Finset.mem_biUnion.mpr ⟨i,mem,h⟩
  have qs : (W i).rows ⊆ Q := fun z h => Finset.mem_biUnion.mpr ⟨i,mem,h⟩
  exact hit x (columns_mono vs qs hx) y (expand_frames us hy)

variable (hw : w ∈ S)

/-- Level m retains the next projected extension too. Only compatible
extensions can survive restriction from all subsequent levels. -/
def sample (hw : w ∈ S) (m : ℕ) : Sites n := (supply w W c ρ hw m).choose

theorem sample_read (m : ℕ) :
    ∀ z, seen W m z → (stage w (sample w W c ρ hw m)).val z =
      ρ.field (fun l => stage w (c l)) z :=
  (supply w W c ρ hw m).choose_spec.2

theorem earlier {m l : ℕ} (le : m ≤ l) :
    proj w W c m (sample w W c ρ hw l) = proj w W c m (sample w W c ρ hw m) := by
  apply Sections.agree (family c) (kernel w W) (kernel_anti w W)
  intro z hz
  rw [stage_sub,Submodule.coe_sub,Pi.sub_apply,sample_read w W c ρ hw l z (seen_mono W le hz),
    sample_read w W c ρ hw m z hz,sub_self]

def level (m : ℕ) : Set (Sites n) :=
  {d | ∃ l ≥ m, d = proj w W c (m+1) (sample w W c ρ hw l)}

instance finiteLevel (m : ℕ) : Finite ↥(level w W c ρ hw m) := by
  apply Set.finite_coe_iff.mpr
  let pick (l : ℕ) := proj w W c (m+1) (sample w W c ρ hw l)
  apply ((Set.finite_singleton (pick (m+1))).insert (pick m)).subset
  rintro d ⟨l,le,rfl⟩
  rcases le.eq_or_lt with rfl | lt
  · exact Set.mem_insert _ _
  exact Or.inr (earlier w W c ρ hw (show m+1 ≤ l from lt))

def restrict (m : ℕ) (d : ↥(level w W c ρ hw (m+1))) : ↥(level w W c ρ hw m) :=
  ⟨proj w W c (m+1) d.val,by
    obtain ⟨l,hl,eq⟩ := d.property
    refine ⟨l,(Nat.le_succ m).trans hl,?_⟩
    rw [eq]
    exact Sections.earlier (family c) (kernel w W) (kernel_anti w W) (Nat.le_succ _) _⟩

abbrev Tower (hw : w ∈ S) := Thread (L:=fun m => ↥(level w W c ρ hw m)) (restrict w W c ρ hw)

theorem survives :
    CompleteSurvival.{0,0} (L:=fun m => ↥(level w W c ρ hw m)) (restrict w W c ρ hw) ∧
    Nonempty (Tower w W c ρ hw) := by
  have cs := (complete_survival.{0,0} (L:=fun m => ↥(level w W c ρ hw m)) (restrict w W c ρ hw)).1
  exact ⟨cs,cs.existence.mpr (fun m => ⟨⟨_,m,le_rfl,rfl⟩⟩)⟩

theorem canonical (b : Tower w W c ρ hw) (m : ℕ) :
    (b.val m).val = proj w W c (m+1) (sample w W c ρ hw (m+1)) := by
  have eq : proj w W c (m+1) (b.val (m+1)).val = (b.val m).val :=
    congrArg Subtype.val (b.property m)
  obtain ⟨l,hl,e⟩ := (b.val (m+1)).property
  rw [← eq,e]
  exact (Sections.earlier (family c) (kernel w W) (kernel_anti w W) (Nat.le_succ _) _).trans
    (earlier w W c ρ hw hl)

theorem unique : ∃! b : Tower w W c ρ hw, ∀ m, (b.val m).val = proj w W c (m+1) (sample w W c ρ hw (m+1)) := by
  obtain ⟨b⟩ := (survives w W c ρ hw).2
  refine ⟨b,canonical w W c ρ hw b,fun a _ => ?_⟩
  apply Subtype.ext
  funext m
  exact Subtype.ext ((canonical w W c ρ hw a m).trans (canonical w W c ρ hw b m).symm)

#print axioms unique
end Shared
end Individual
end
end Foundations.NumberTheory.AbelianSurfaces.CyclicCut
