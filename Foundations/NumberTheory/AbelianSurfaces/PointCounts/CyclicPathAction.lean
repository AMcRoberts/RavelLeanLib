import Foundations.NumberTheory.AbelianSurfaces.PointCounts.CyclicSheetThread

namespace Foundations.NumberTheory.AbelianSurfaces.CyclicCut
open LocalHecke Matrix PointCounts.GlobalGLn PointCounts.GLOrbitTransport
open PointCounts.GlobalGLn.Challenge ATG ATG.Phase Scalar.Places Scalar.Betti
open NumberField RamanujanBound.Statement
open scoped Classical NumberField.AdeleRing
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
variable {n : ℕ} {S : Finset LocalHecke.Prime}
local notation "Rows" => HeckeConstraint n S
local notation "Γ" => GL (Fin n) ℤ
local notation "G" => GL (Fin n) 𝔸[ℚ]

theorem keep_other (r : Rows) (F : Finset LocalHecke.Prime)
    (g : Γ) (fix : Fixes F g) (hp : r.p ∈ F) (s : r.Sheet) : perm r g s = s := by
  induction s using QuotientGroup.induction_on with
  | _ a =>
    change (QuotientGroup.mk (intAt r.p n g * a) : r.Sheet) = QuotientGroup.mk a
    apply QuotientGroup.eq.mpr
    apply diagonal_overlap _ _ _ (fun _ => 1)
    rw [map_mul,map_inv,map_mul,reduce_int,fix _ hp,one_mul,inv_mul_cancel,Units.val_one,
      diagonal_one]

theorem move_one (r : Rows) (F : Finset LocalHecke.Prime) (hp : r.p ∉ F)
    (s t : r.Sheet) : ∃ g : Γ, Fixes F g ∧ perm r g s = t := by
  obtain ⟨a,ha,ea⟩ := reach_away r.p F hp r.j s
  obtain ⟨b,hb,eb⟩ := reach_away r.p F hp r.j t
  refine ⟨b*a⁻¹,fun q hq => by rw [map_mul,map_inv,hb q hq,ha q hq,inv_one,one_mul],?_⟩
  rw [← ea,← eb]
  change QuotientGroup.mk (intAt r.p n (b*a⁻¹) * intAt r.p n a) =
    (QuotientGroup.mk (intAt r.p n b) : r.Sheet)
  rw [map_mul,map_inv,inv_mul_cancel_right]

theorem slide_at (r : Rows) (φ : space n) (u : IsUnramified r.p φ.val)
    (g : Γ) (s : r.Sheet) (z : G) :
    φ.val (z * point r s * shiftBy g) = φ.val (z * shiftBy g * point r (perm r g s)) := by
  have h : (intAt r.p n g).val⁻¹ ∈ maximalCompact n r.p := by
    rw [compact_eq]
    exact (glK r.p n).inv_mem (intAt r.p n g).property
  have eq : perm r g s = QuotientGroup.mk (intAt r.p n g * s.out) := by
    change (intAt r.p n g) • s = (intAt r.p n g) • (QuotientGroup.mk s.out : r.Sheet)
    exact congrArg (fun t : r.Sheet => intAt r.p n g • t) (Quotient.out_eq' s).symm
  rw [eq]
  let k := intAt r.p n g * s.out
  let a := (QuotientGroup.mk k : r.Sheet).out.val * glHecke r.p n r.j
  let b := k.val * glHecke r.p n r.j
  have mem : a⁻¹ * b ∈ maximalCompact n r.p := by
    rw [compact_eq]
    exact QuotientGroup.eq.mp (column_eq _ _ k)
  have he := u _ mem (z * shiftBy g * matrixAt r.p a)
  rw [mul_assoc (z * shiftBy g),← map_mul,mul_inv_cancel_left] at he
  change φ.val (z * matrixAt r.p (s.out.val * glHecke r.p n r.j) * shiftBy g) =
    φ.val (z * shiftBy g * matrixAt r.p a)
  rw [mul_assoc z,slide,← mul_assoc z,map_mul (matrixAt r.p),← mul_assoc (z * shiftBy g),
    u _ h,← mul_assoc (intAt r.p n g).val]
  exact he

abbrev Address (n : ℕ) (S : Finset LocalHecke.Prime) := Σ r : HeckeConstraint n S, r.Sheet
local notation "Addr" => Address n S

def primes (x : List Addr) := x.map fun s => s.1.p
def endAtPath : List Addr → G
  | [] => 1
  | s::x => endAtPath x * point s.1 s.2

def turn (g : Γ) (s : Addr) : Addr := ⟨s.1,perm s.1 g s.2⟩

theorem path_turn (φ : space n) (x : List Addr) (distinct : (primes x).Nodup)
    (u : ∀ p ∈ primes x, IsUnramified p φ.val) (g : Γ) :
    φ.val (endAtPath x * shiftBy g) = φ.val (endAtPath (x.map (turn g))) := by
  induction x generalizing φ with
  | nil =>
    change φ.val (1 * ratAdele n (toRat n g)⁻¹) = φ.val 1
    rw [one_mul]
    exact (congrArg φ.val (mul_one _).symm).trans (φ.property.2.2.1 _ _)
  | cons s x ih =>
    obtain ⟨r,s⟩ := s
    change (r.p :: primes x).Nodup at distinct
    change ∀ p ∈ r.p :: primes x, IsUnramified p φ.val at u
    let b := point r (perm r g s)
    let ψ := transport b φ
    have good (p) (hp : p ∈ primes x) : IsUnramified p ψ.val := by
      intro k hk z
      have ne : p ≠ r.p := by
        rintro rfl
        exact (List.nodup_cons.mp distinct).1 hp
      change φ.val (z * matrixAt p k * b) = φ.val (z*b)
      unfold b point
      rw [mul_assoc,disjoint p r.p ne,← mul_assoc,u p (List.mem_cons_of_mem _ hp) k hk]
    rw [endAtPath,List.map_cons,endAtPath]
    change φ.val (endAtPath x * point r s * shiftBy g) = _
    rw [slide_at r φ (u _ (List.mem_cons_self)) g s]
    exact ih ψ (List.nodup_cons.mp distinct).2 good

variable {I : Type} [Fintype I] (R : I → HeckeConstraint n S)
local instance pathFintype : Fintype (GroupImage R) := Fintype.ofFinite _

omit [Fintype I] in
def Covered (x : List Addr) := ∀ s ∈ x, ∃ i, label (R i) = label s.1

omit [Fintype I] in
theorem same_turn (s : Addr) (i : I) (h : label (R i) = label s.1)
    {a b : Γ} (e : rotations R a = rotations R b) : turn a s = turn b s := by
  have q : perm (R i) a = perm (R i) b := congrFun e i
  suffices ∀ (r t : Rows), label r = label t → perm r a = perm r b → perm t a = perm t b by
    unfold turn
    rw [this _ _ h q]
  rintro ⟨p,hp,π,hπ,j,lj,hj,g⟩ ⟨u,hu,ρ,hρ,k,lk,hk,z⟩ eq
  change (p,j) = (u,k) at eq
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  exact id

theorem mean_turn (φ : space n) (u : ∀ p ∉ S, IsUnramified p φ.val)
    (x : List Addr) (distinct : (primes x).Nodup) (cover : Covered R x) (g : Γ) :
    (meanOp R φ).val (endAtPath x) = (meanOp R φ).val (endAtPath (x.map (turn g))) := by
  have permutes : primes (x.map (turn g)) = primes x := by
    rw [primes,List.map_map]
    rfl
  have good (p) (hp : p ∈ primes x) : IsUnramified p φ.val := by
    obtain ⟨s,_,rfl⟩ := List.mem_map.mp hp
    exact u _ s.1.hp
  let b : GroupImage R := ⟨rotations R g,g,rfl⟩
  rw [mean_eval,mean_eval]
  apply congrArg
  rw [← Equiv.sum_comp (Equiv.mulRight b)
    (fun a : GroupImage R => φ.val (endAtPath x * shiftBy (rep R a)))]
  apply Finset.sum_congr rfl
  intro a _
  have d : (primes (x.map (turn g))).Nodup := permutes.symm ▸ distinct
  rw [path_turn φ x distinct good,path_turn φ _ d (by rw [permutes]; exact good),List.map_map]
  apply congrArg φ.val
  apply congrArg endAtPath
  apply List.map_congr_left
  intro s hs
  obtain ⟨i,hi⟩ := cover s hs
  have eq : rotations R (rep R (a*b)) = rotations R (rep R a * g) := by
    rw [map_mul,show rotations R (rep R a) = a.val from a.property.choose_spec]
    exact (a*b).property.choose_spec
  change turn (rep R (a*b)) s = turn (rep R a) (turn g s)
  rw [same_turn R s i hi eq]
  simp only [turn,map_mul]
  rfl

theorem sheet_flat (φ : space n) (u : ∀ p ∉ S, IsUnramified p φ.val)
    (r : Rows) (s t : r.Sheet) (x : List Addr) (distinct : (r.p :: primes x).Nodup)
    (cover : Covered R (⟨r,s⟩::x)) :
    (meanOp R φ).val (endAtPath x * point r s) =
    (meanOp R φ).val (endAtPath x * point r t) := by
  obtain ⟨g,fix,eq⟩ := move_one r (primes x).toFinset
    (fun h => (List.nodup_cons.mp distinct).1 (List.mem_toFinset.mp h)) s t
  have same : x.map (turn g) = x := by
    refine (List.map_congr_left (g:=id) ?_).trans (List.map_id _)
    intro a ha
    have p : a.1.p ∈ (primes x).toFinset :=
      List.mem_toFinset.mpr (List.mem_map.mpr ⟨a,ha,rfl⟩)
    unfold turn
    rw [keep_other _ _ _ fix p]
    rfl
  have law := mean_turn R φ u (⟨r,s⟩::x) distinct cover g
  rw [List.map_cons,same] at law
  change _ = (meanOp R φ).val (endAtPath x * point r (perm r g s)) at law
  rw [eq] at law
  exact law

def ancestor : List Addr → List Rows
  | [] => []
  | s::x => ancestor x ++ [s.1]

def volume : List Addr → ℂ
  | [] => 1
  | s::x => volume x * s.1.degree

theorem path_read (φ : space n) (u : ∀ p ∉ S, IsUnramified p φ.val)
    (x : List Addr) (distinct : (primes x).Nodup) (cover : Covered R x)
    (rs : List Rows) :
    (word rs (meanOp R φ)).val (endAtPath x) =
      (word (ancestor x ++ rs) φ).val 1 / volume x := by
  induction x generalizing rs with
  | nil =>
    rw [mean_word _ _ u,endAtPath,mean_one,ancestor,List.nil_append,volume,div_one]
  | cons a x ih =>
    obtain ⟨r,s⟩ := a
    change (r.p :: primes x).Nodup at distinct
    let _ := localSheetsGLFintype r.p n r.j r.hj
    have flat (t : r.Sheet) :
        (word rs (meanOp R φ)).val (endAtPath x * point r t) =
        (word rs (meanOp R φ)).val (endAtPath x * point r s) := by
      rw [mean_word _ _ u]
      exact (sheet_flat R _ (homogeneous_word _ u rs) r s t x distinct cover).symm
    have tail := ih (List.nodup_cons.mp distinct).2
      (fun a ha => cover a (List.mem_cons_of_mem _ ha)) (r :: rs)
    rw [word,LinearMap.comp_apply,read_sheets] at tail
    change (∑ t : r.Sheet, (word rs (meanOp R φ)).val (endAtPath x * point r t)) =
      (word (ancestor x ++ r::rs) φ).val 1 / volume x at tail
    simp_rw [flat] at tail
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at tail
    rw [ancestor,List.append_assoc,List.singleton_append,volume,div_mul_eq_div_div]
    apply (eq_div_iff (Nat.cast_ne_zero.mpr r.degree_pos.ne')).mpr
    exact (mul_comm _ _).trans tail

#print axioms path_read
end
end Foundations.NumberTheory.AbelianSurfaces.CyclicCut
