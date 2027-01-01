import Foundations.NumberTheory.AbelianSurfaces.PointCounts.CyclicRepeatMove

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

theorem rotate_block (hw : w ∈ S) (hp : p ∉ S)
    (g : Γ) (dg : deep w g) (u v : LocalGL p n)
    (k : glK p n) (move : (intAt p n g).val * u = v * k.val)
    (x : List Addr) (nd : (primes x).Nodup) (away : p ∉ primes x)
    (fix : Fixes (primes x).toFinset g) (ts : List Rows) (c : Sites n) :
    (word ts (stage w (rotateSites g c))).val (endAtPath x * matrixAt p u) =
    (word ts (stage w c)).val (endAtPath x * matrixAt p v) := by
  let φ := word ts (stage w c)
  have ur (q) (hq : q ∉ S) : IsUnramified q φ.val :=
    homogeneous_word _ (blend_unramified w hw c) ts q hq
  let ψ := transport (matrixAt p v) φ
  have good (q) (hq : q ∈ primes x) : IsUnramified q ψ.val := by
    have ne : q ≠ p := fun e => away (e ▸ hq)
    have h : q ∉ S := by
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp hq
      exact a.1.hp
    intro l hl z
    change φ.val (z * matrixAt q l * matrixAt p v) = φ.val (z * matrixAt p v)
    rw [mul_assoc,disjoint q p ne,← mul_assoc,ur q h l hl]
  have same : x.map (turn g) = x := by
    refine (List.map_congr_left (g:=id) ?_).trans (List.map_id _)
    intro a ha
    have mem : a.1.p ∈ (primes x).toFinset :=
      List.mem_toFinset.mpr (List.mem_map.mpr ⟨a,ha,rfl⟩)
    unfold turn
    rw [keep_other _ _ _ fix mem]
    rfl
  have shift := path_turn ψ x nd good g
  rw [same] at shift
  let b : glK p n := k * (intAt p n g)⁻¹
  have eq : (intAt p n g).val * u * (intAt p n g).val⁻¹ = v * b.val := by
    rw [move,mul_assoc]
    rfl
  rw [rotate_word w hw g dg]
  change φ.val (endAtPath x * matrixAt p u * shiftBy g) = φ.val (endAtPath x * matrixAt p v)
  rw [mul_assoc,slide,eq,← mul_assoc,map_mul (matrixAt p),← mul_assoc,
    ur p hp b.val (by rw [compact_eq]; exact b.property)]
  exact shift

theorem move_child (hw : w ∈ S) (hn : 1 < n)
    (r t : Rows) (hr : r.j = 1) (ht : t.j = n-1) (same : r.p = t.p)
    (F : Finset P) (away : r.p ∉ F) (s : r.Sheet) (a b : t.Sheet)
    (ha : ¬ returnsTo r t s a) (hb : ¬ returnsTo r t s b) :
    ∃ g : Γ, Fixes F g ∧ deep w g ∧
    ∀ (x : List Addr), (primes x).Nodup → (primes x).toFinset ⊆ F →
    ∀ (ts : List Rows) (c : Sites n),
      (word ts (stage w (rotateSites g c))).val (endAtPath x * point r s) =
        (word ts (stage w c)).val (endAtPath x * point r s) ∧
      (word ts (stage w (rotateSites g c))).val (endAtPath x * point r s * point t a) =
        (word ts (stage w c)).val (endAtPath x * point r s * point t b) := by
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
  refine ⟨g,fix,dg,fun x nd sub ts c => ?_⟩
  have fresh : p ∉ primes x := fun h => away (sub (List.mem_toFinset.mpr h))
  have prior : Fixes (primes x).toFinset g := fun v h => fix v (sub h)
  refine ⟨rotate_block w p hw hp g dg _ _ l first x nd fresh prior ts c,?_⟩
  let X := s.out.val * glHecke p n 1
  let Y := glHecke p n (n-1)
  obtain ⟨k,hk⟩ := column_action p l a
  rw [second] at hk
  have move : (intAt p n g).val * (X * (a.out.val * Y)) = X * (b.out.val * Y) * k.val := by
    rw [← mul_assoc,show (intAt p n g).val * X = X * l.val from first,mul_assoc,
      show l.val * (a.out.val * Y) = b.out.val * Y * k.val from hk,← mul_assoc]
  change (word ts (stage w (rotateSites g c))).val (endAtPath x * matrixAt p X * matrixAt p (a.out.val * Y)) =
    (word ts (stage w c)).val (endAtPath x * matrixAt p X * matrixAt p (b.out.val * Y))
  rw [mul_assoc,mul_assoc (endAtPath x) (matrixAt p X),← map_mul,← map_mul]
  exact rotate_block w p hw hp g dg _ _ k move x nd fresh prior ts c

#print axioms move_child
end Individual
end
end Foundations.NumberTheory.AbelianSurfaces.CyclicCut
