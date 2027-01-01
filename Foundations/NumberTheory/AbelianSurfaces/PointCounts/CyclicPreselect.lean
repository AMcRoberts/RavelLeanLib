import Foundations.NumberTheory.AbelianSurfaces.PointCounts.CyclicSharedField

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
namespace Preselect

variable (F : Finset LocalHecke.Prime) (α : LocalHecke.Prime → Fin n → ℂ)

def invisible (S : Finset P) : Submodule ℂ (Sites n) where
  carrier := {c | ∀ x : List (Address n S), (primes x).Nodup → (primes x).toFinset ⊆ F →
    ∀ ts : List (HeckeConstraint n S), (word ts (stage w c)).val (endAtPath x) = 0}
  zero_mem' := by
    intro x _ _ ts
    have h : stage w (0 : Sites n) = 0 := by
      apply Subtype.ext
      funext g
      rw [stage_linear,map_zero]
      rfl
    rw [h,map_zero]
    rfl
  add_mem' := by
    intro b c hb hc x nd sub ts
    rw [stage_add,map_add,Submodule.coe_add,Pi.add_apply,hb x nd sub ts,hc x nd sub ts,add_zero]
  smul_mem' := by
    intro a b h x nd sub ts
    rw [stage_smul,map_smul,Submodule.coe_smul_of_tower,Pi.smul_apply,h x nd sub ts,smul_zero]

def test (q : Rows) (y : G) : Sites n →ₗ[ℂ] ℂ where
  toFun b := (residual w q (q.expected α) b).val y
  map_add' := by
    intro a b
    have eq := residual_shift w q (q.expected α) a b 1
    rw [one_smul,one_smul] at eq
    rw [eq]
    rfl
  map_smul' := by
    intro k a
    simp only [residual,stage_smul,map_smul,RingHom.id_apply,Submodule.coe_sub,
      Submodule.coe_smul_of_tower,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,mul_sub]
    rw [mul_left_comm (q.expected α)]

def nullRows (T : Finset (Rows × G)) : Submodule ℂ (Sites n) :=
  ⨅ t : ↥T, LinearMap.ker (test w α t.val.1 t.val.2)

def correct (T : Finset (Rows × G)) (c : Sites n) :=
  c - Sections.raw (invisible w F S) (nullRows w α T) c

theorem zero (T : Finset (Rows × G)) (c : Sites n) (t : Rows × G) (ht : t ∈ T) :
    (residual w t.1 (t.1.expected α) (correct w F α T c)).val t.2 = 0 := by
  have mem : correct w F α T c ∈ nullRows w α T :=
    Sections.remainder (invisible w F S) (nullRows w α T) c
  exact LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp mem (⟨t,ht⟩ : ↥T))

theorem safe (T : Finset (Rows × G)) (c d : Sites n) (prior : Protect w S F c d)
    (van : ∀ t ∈ T, (residual w t.1 (t.1.expected α) d).val t.2 = 0) :
    Protect w S F c (correct w F α T c) := by
  have hid : c-d ∈ invisible w F S := by
    intro x nd sub ts
    rw [stage_sub,map_sub,Submodule.coe_sub,Pi.sub_apply,prior x nd sub ts,sub_self]
  have mem : d ∈ nullRows w α T := by
    apply (Submodule.mem_iInf _).mpr
    intro t
    exact LinearMap.mem_ker.mpr (van t.val t.property)
  have erased := Sections.erase (invisible w F S) (nullRows w α T) mem
  have stay := Sections.stays (invisible w F S) (nullRows w α T) hid
  rw [map_sub,erased,sub_zero] at stay
  intro x nd sub ts
  rw [correct,stage_sub,map_sub,Submodule.coe_sub,Pi.sub_apply,stay x nd sub ts,sub_zero]

theorem retain_sum {ι : Type} (a : ι →₀ ℂ) (b d : ι → Sites n)
    (keep : ∀ i, Protect w S F (b i) (d i)) :
    Protect w S F (a.sum fun i z => z • b i) (a.sum fun i z => z • d i) := by
  have distribute (c : ι → Sites n) :
      stage w (a.sum fun i z => z • c i) =
        a.sum (fun i z => z • stage w (c i)) := by
    apply Subtype.ext
    funext y
    rw [combine]
    simp only [Finsupp.sum,Submodule.coe_sum,Submodule.coe_smul_of_tower,Finset.sum_apply,
      Pi.smul_apply,smul_eq_mul]
  intro x nd sub ts
  rw [distribute d,distribute b]
  simp only [Finsupp.sum,map_sum,map_smul,Submodule.coe_sum,
    Submodule.coe_smul_of_tower,Finset.sum_apply,Pi.smul_apply]
  exact Finset.sum_congr rfl fun i _ => congrArg (a i • ·) (keep i x nd sub ts)

#print axioms zero
#print axioms safe
end Preselect
end Individual
end
end Foundations.NumberTheory.AbelianSurfaces.CyclicCut
