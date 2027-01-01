import Foundations.NumberTheory.AbelianSurfaces.PointCounts.CyclicOutsideLaws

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
local notation "Γ" => GL (Fin n) ℤ
variable (p : P)


def Acts (F : Finset P) (r t : Rows) (s : r.Sheet) (σ : Equiv.Perm t.Sheet) :=
  ∀ c : Sites n, ∃ d : Sites n, Protect w S F c d ∧
    ∀ x : List Addr, (primes x).Nodup → (primes x).toFinset ⊆ F → ∀ ts : List Rows,
      (word ts (stage w d)).val (endAtPath x * point r s) =
        (word ts (stage w c)).val (endAtPath x * point r s) ∧
      ∀ a : t.Sheet, (word ts (stage w d)).val (endAtPath x * point r s * point t a) =
        (word ts (stage w c)).val (endAtPath x * point r s * point t (σ a))



theorem acts_id (F : Finset P) (r t : Rows) (s : r.Sheet) : Acts w F r t s 1 :=
  fun c => ⟨c,fun _ _ _ _ => rfl,fun _ _ _ _ => ⟨rfl,fun _ => rfl⟩⟩

theorem acts_mul {F : Finset P} {r t : Rows} {s : r.Sheet} {σ τ : Equiv.Perm t.Sheet}
    (h : Acts w F r t s σ) (k : Acts w F r t s τ) : Acts w F r t s (σ*τ) := by
  intro c
  obtain ⟨b,first,u⟩ := h c
  obtain ⟨d,second,v⟩ := k b
  refine ⟨d,fun x nd sub ts => (second x nd sub ts).trans (first x nd sub ts),?_⟩
  intro x nd sub ts
  exact ⟨(v x nd sub ts).1.trans (u x nd sub ts).1,
    fun a => ((v x nd sub ts).2 a).trans ((u x nd sub ts).2 (τ a))⟩

theorem acts_transitive (hw : w ∈ S) (hn : 1 < n)
    (r t : Rows) (hr : r.j = 1) (ht : t.j = n-1) (same : r.p = t.p)
    (F : Finset P) (away : r.p ∉ F) (s : r.Sheet) (a b : t.Sheet)
    (ha : ¬ returnsTo r t s a) (hb : ¬ returnsTo r t s b) :
    ∃ σ : Equiv.Perm t.Sheet, Acts w F r t s σ ∧ σ a = b := by
  obtain ⟨p,hp,π,hπ,d,ld,hd,z⟩ := r
  obtain ⟨q,hq,τ,hτ,e,le,he,y⟩ := t
  change p = q at same
  change d = 1 at hr
  change e = n-1 at ht
  subst q d e
  have ne : p ≠ w := fun h => hp (h.symm ▸ hw)
  obtain ⟨g,l,fix,dg,first,second⟩ := arbitrary_first p w F hp hn away ne s a b
    (fun h => ha ((return_local p hp hn s a).mpr h))
    (fun h => hb ((return_local p hp hn s b).mpr h))
  let D := Sheets (glK p n) (glHecke p n (n-1))
  let σ := MulAction.toPermHom (glK p n) D l
  refine ⟨σ,?_,second⟩
  intro c
  refine ⟨rotateSites g c,safe_rotation w hw g dg c F fix,?_⟩
  intro x nd sub ts
  have fresh : p ∉ primes x := fun h => away (sub (List.mem_toFinset.mpr h))
  have prior : Fixes (primes x).toFinset g := fun v h => fix v (sub h)
  refine ⟨rotate_block w p hw hp g dg _ _ l first x nd fresh prior ts c,?_⟩
  intro j
  let X := s.out.val * glHecke p n 1
  let Y := glHecke p n (n-1)
  obtain ⟨k,hk⟩ := column_action p l j
  let target : D := l • j
  have move : (intAt p n g).val * (X * (j.out.val * Y)) = X * (target.out.val * Y) * k.val := by
    rw [← mul_assoc,show (intAt p n g).val * X = X * l.val from first,mul_assoc,
      show l.val * (j.out.val * Y) = target.out.val * Y * k.val from hk,← mul_assoc]
  change (word ts (stage w (rotateSites g c))).val (endAtPath x * matrixAt p X * matrixAt p (j.out.val * Y)) =
    (word ts (stage w c)).val (endAtPath x * matrixAt p X * matrixAt p (target.out.val * Y))
  rw [mul_assoc,mul_assoc (endAtPath x) (matrixAt p X),← map_mul,← map_mul]
  exact rotate_block w p hw hp g dg _ _ k move x nd fresh prior ts c


#print axioms acts_transitive
end Individual
end
end Foundations.NumberTheory.AbelianSurfaces.CyclicCut
