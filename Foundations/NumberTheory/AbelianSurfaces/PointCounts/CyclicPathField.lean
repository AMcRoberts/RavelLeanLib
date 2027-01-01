import Foundations.NumberTheory.AbelianSurfaces.PointCounts.CyclicPathAction

namespace Foundations.NumberTheory.AbelianSurfaces.CyclicCut
open LocalHecke Matrix PointCounts.GlobalGLn PointCounts.GLOrbitTransport
open PointCounts.GlobalGLn.Challenge ATG ATG.Phase Scalar.Places Scalar.Betti
open NumberField RamanujanBound.Statement Foundations.Logic.Survival
open scoped Classical NumberField.AdeleRing
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
variable {n : ℕ} {S : Finset LocalHecke.Prime}
local notation "Rows" => HeckeConstraint n S
local notation "G" => GL (Fin n) 𝔸[ℚ]
local notation "Steps" => List (CentralStep n S)
local notation "Addr" => Address n S

theorem ancestor_mem (x : List Addr) (s : Addr) (h : s ∈ x) : s.1 ∈ ancestor x := by
  induction x with
  | nil => exact (List.not_mem_nil h).elim
  | cons t x ih =>
    rw [ancestor,List.mem_append]
    rcases List.mem_cons.mp h with e|e
    · exact Or.inr (List.mem_singleton.mpr (congrArg Sigma.fst e))
    exact Or.inl (ih e)

theorem active_cut (ts : List Rows) :
    ∃ k, ∀ m ≥ k, ∀ x : List Addr, ancestor x = ts → Covered (selected n S m) x := by
  let idx (r : Rows) : Set.range (label (n:=n) (S:=S)) := ⟨label r,r,rfl⟩
  let f (r : Rows) := rowLabels n S (idx r) + 1
  refine ⟨ts.toFinset.sup f,fun m hm x hx s hs => ?_⟩
  have e : s.1 ∈ ts.toFinset := List.mem_toFinset.mpr (hx ▸ ancestor_mem x s hs)
  have bound : f s.1 ≤ m := (Finset.le_sup e).trans hm
  let i : ↥(active n S m) := ⟨idx s.1,Finset.mem_preimage.mpr (Finset.mem_range.mpr bound)⟩
  exact ⟨i,(idx s.1).property.choose_spec⟩

theorem at_path {α : LocalHecke.Prime → Fin n → ℂ} {m : ℕ}
    (y : SheetLevel α S m) (x : List Addr)
    (distinct : (primes x).Nodup) (cover : Covered (selected n S m) x)
    (rs : List Rows) (γ : GL (Fin n) ℚ) (u : goodMoves n S) (a : Steps) :
    (word rs y.val.val).val (ratAdele n γ * (endAtPath x * (travel a)⁻¹) * u.val) =
      (word (ancestor x ++ rs) y.val.val).val 1 / volume x := by
  rw [same_value _ (homogeneous_word _ y.val.property rs),
    fixed_read _ (sheet_cusp α m y).2.2]
  obtain ⟨v,hv,eq⟩ := y.property
  rw [eq]
  have e : (word (ancestor x ++ rs) (balanced m v.val).val).val 1 =
      (word (ancestor x ++ rs) v.val.val).val 1 := by
    change (word _ (meanOp (selected n S m) v.val.val)).val 1 = _
    rw [mean_word _ _ v.val.property,mean_one]
  exact (path_read _ _ v.val.property x distinct cover rs).trans
    (congrArg (· / volume x) e.symm)

/-- A cutoff for row labels works simultaneously for all their individual
sheet choices. The tested word and the final Hecke row may reuse primes. -/
theorem path_field [NeZero n] (w : LocalHecke.Prime) (hw : w ∈ S) :
    ∃ (α : LocalHecke.Prime → Fin n → ℂ) (b : Thread (L:=SheetLevel α S) (dropSheet α S)),
      (∀ m, IsCuspForm (b.val m).val.val.val ∧ (b.val m).val.val.val 1 = 1 ∧
        (∀ p ∉ S, IsUnramified p (b.val m).val.val.val) ∧
        ∀ r : Rows, r.j = n → ∀ g : G, equation (b.val m).val.val.val α r g) ∧
      ∀ ts rs : List Rows, ∀ r : Rows, ∃ k, ∀ m ≥ k, ∀ x : List Addr,
        ancestor x = ts → (primes x).Nodup →
        ∀ γ : GL (Fin n) ℚ, ∀ u : goodMoves n S, ∀ a : Steps,
        let z := ratAdele n γ * (endAtPath x * (travel a)⁻¹) * u.val
        (word rs (b.val m).val.val).val z = profile α ts * profile α rs / volume x ∧
        equation (word rs (b.val m).val.val).val α r z := by
  obtain ⟨α,top,_,b,⟨good,read⟩,_⟩ := sheet_survival (n:=n) w hw
  refine ⟨α,b,fun m => ⟨(good m).1,(good m).2.1,(b.val m).val.property,?_⟩,?_⟩
  · intro r hr g
    have ur := (b.val m).val.property r.p r.hp
    rw [equation,as_sum r _ ur,central_action r hr _ ur,top r hr,one_mul]
    exact (good m).2.2 r.p g
  intro ts rs r
  obtain ⟨i,hi⟩ := active_cut ts
  obtain ⟨j,hj⟩ := read (ts ++ rs)
  obtain ⟨l,hl⟩ := read (ts ++ r::rs)
  refine ⟨max i (max j l),fun m hm x hx distinct γ u a => ?_⟩
  obtain ⟨mi,mjl⟩ := max_le_iff.mp hm
  obtain ⟨mj,ml⟩ := max_le_iff.mp mjl
  let z := ratAdele n γ * (endAtPath x * (travel a)⁻¹) * u.val
  let y := (b.val m).val
  have eval (vs : List Rows) (h : (word (ts ++ vs) y.val).val 1 = profile α (ts ++ vs)) :
      (word vs y.val).val z = profile α ts * profile α vs / volume x := by
    have e := at_path (b.val m) x distinct (hi m mi x hx) vs γ u a
    rw [hx,h] at e
    simpa only [profile,List.map_append,List.prod_append] using e
  have firstEq := eval rs (hj m mj)
  refine ⟨firstEq,?_⟩
  rw [equation,as_sum r _ (homogeneous_word y.val y.property rs r.p r.hp)]
  change (word (r::rs) y.val).val z = r.expected α * (word rs y.val).val z
  rw [eval _ (hl m ml),firstEq]
  change profile α ts * (r.expected α * profile α rs) / volume x = _
  rw [mul_left_comm,mul_div_assoc]

#print axioms path_field
end
end Foundations.NumberTheory.AbelianSurfaces.CyclicCut
