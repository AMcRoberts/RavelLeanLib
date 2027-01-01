import Foundations.NumberTheory.AbelianSurfaces.PointCounts.CyclicJointHistory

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
variable {F : Finset LocalHecke.Prime} {e : ℕ → Sites n}

/-- A fresh prime can be rotated while fixing the whole prefix. -/
theorem first_flat (hw : w ∈ S) (h : Joint w F e S) (ρ : Reader)
    (r : Rows) (away : r.p ∉ F) (x : List Addr) (nd : (r.p :: primes x).Nodup)
    (s t : r.Sheet) (ts : List Rows) :
    let f := ρ.field fun m => stage w (e m)
    rawWord ts f (endAtPath x * point r s) = rawWord ts f (endAtPath x * point r t) := by
  have hp : r.p ∉ F ∪ (primes x).toFinset := by
    rw [Finset.mem_union,List.mem_toFinset]
    exact fun b => b.elim away (List.nodup_cons.mp nd).1
  obtain ⟨g,fix,dg,hit⟩ := deep_move w r (fun a => r.hp (a.symm ▸ hw)) _ hp s t
  obtain ⟨k,hk⟩ := h (⟨r,s⟩::x)
  intro f
  unfold f
  rw [read_word,read_word]
  apply ρ.agrees k
  intro m hm
  have eq := rotate_child w hw g dg (e m) ts r x nd (fun p a => fix p (Finset.mem_union_right _ a)) s
  rw [hit] at eq
  exact (hk m hm g (fun p a => fix p (Finset.mem_union_left _ a)) dg ts).symm.trans eq

theorem first_value (hw : w ∈ S) (h : Joint w F e S) (ρ : Reader)
    (r : Rows) (away : r.p ∉ F) (x : List Addr) (nd : (r.p :: primes x).Nodup)
    (s : r.Sheet) (ts : List Rows) :
    let f := ρ.field fun m => stage w (e m)
    rawWord ts f (endAtPath x * point r s) = rawWord (r::ts) f (endAtPath x) / r.degree := by
  intro f
  let _ := localSheetsGLFintype r.p n r.j r.hj
  rw [rawWord_cons]
  change _ = (∑ a : r.Sheet, rawWord ts f (endAtPath x * point r a)) / _
  have same (a : r.Sheet) : rawWord ts f (endAtPath x * point r a) =
      rawWord ts f (endAtPath x * point r s) := first_flat w hw h ρ r away x nd a s ts
  simp_rw [same]
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  exact (mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr r.degree_pos.ne')).symm

theorem outside_flat (hw : w ∈ S) (hn : 1 < n) (h : Joint w F e S) (ρ : Reader)
    (r t : Rows) (hr : r.j = 1) (ht : t.j = n-1) (same : r.p = t.p) (away : r.p ∉ F)
    (x : List Addr) (nd : (r.p :: primes x).Nodup) (s : r.Sheet) (a b : t.Sheet)
    (ha : ¬ returnsTo r t s a) (hb : ¬ returnsTo r t s b) (ts : List Rows) :
    let f := ρ.field fun m => stage w (e m)
    rawWord ts f (endAtPath x * point r s * point t a) =
    rawWord ts f (endAtPath x * point r s * point t b) := by
  have hp : r.p ∉ F ∪ (primes x).toFinset := by
    rw [Finset.mem_union,List.mem_toFinset]
    exact fun b => b.elim away (List.nodup_cons.mp nd).1
  obtain ⟨g,fix,dg,act⟩ := move_child w hw hn r t hr ht same _ hp s a b ha hb
  obtain ⟨k,hk⟩ := h (⟨t,a⟩::⟨r,s⟩::x)
  intro f
  unfold f
  rw [read_word,read_word]
  apply ρ.agrees k
  intro m hm
  exact (hk m hm g (fun p z => fix p (Finset.mem_union_left _ z)) dg ts).symm.trans
    (act x (List.nodup_cons.mp nd).2 Finset.subset_union_right ts (e m)).2

theorem outside_value (hw : w ∈ S) (hn : 1 < n) (h : Joint w F e S) (ρ : Reader)
    (r t : Rows) (hr : r.j = 1) (ht : t.j = n-1) (same : r.p = t.p) (away : r.p ∉ F)
    (x : List Addr) (nd : (r.p :: primes x).Nodup) (s : r.Sheet) (a : t.Sheet)
    (ha : ¬ returnsTo r t s a) (ts : List Rows) :
    let f := ρ.field fun m => stage w (e m)
    rawWord ts f (endAtPath x * point r s * point t a) =
      (rawWord (r::t::ts) f (endAtPath x) / r.degree - rawWord ts f (endAtPath x)) /
        ((t.degree - 1 : ℕ) : ℂ) := by
  intro f
  let _ := localSheetsGLFintype t.p n t.j t.hj
  let v (b : t.Sheet) := rawWord ts f (endAtPath x * point r s * point t b)
  obtain ⟨b,hb,uniq⟩ := single_return r t hr ht same s
  let _ : Unique {a : t.Sheet // returnsTo r t s a} :=
    ⟨⟨⟨b,hb⟩⟩,fun a => Subtype.ext (uniq a.val a.property)⟩
  have ret : (∑ i : {i : t.Sheet // returnsTo r t s i}, v i.val) = rawWord ts f (endAtPath x) := by
    rw [Fintype.sum_unique]
    exact return_read w hw e ρ r t s b hb ts _
  let I := {i : t.Sheet // ¬ returnsTo r t s i}
  let _ : Nonempty I := ⟨⟨a,ha⟩⟩
  have eq : (∑ i : I, v i.val) = (Fintype.card I : ℂ) * v a := by
    have flat (i : I) : v i.val = v a := outside_flat w hw hn h ρ r t hr ht same away x nd s _ _ i.property ha ts
    simp_rw [flat]
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have all : (∑ i : t.Sheet, v i) = rawWord (t::ts) f (endAtPath x * point r s) := by
    rw [rawWord_cons]
  have split := Fintype.sum_subtype_add_sum_subtype (returnsTo r t s) v
  have one : rawWord (t::ts) f (endAtPath x * point r s) =
      rawWord (r::t::ts) f (endAtPath x) / r.degree := first_value w hw h ρ r away x nd s _
  rw [ret,eq,all,one,add_comm] at split
  rw [← split,add_sub_cancel_right,← outside_count r t hr ht same s]
  exact (mul_div_cancel_left₀ (v a) (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')).symm

#print axioms outside_value
end Individual
end
end Foundations.NumberTheory.AbelianSurfaces.CyclicCut
