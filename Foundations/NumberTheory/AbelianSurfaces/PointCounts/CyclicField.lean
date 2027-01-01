import Foundations.NumberTheory.AbelianSurfaces.PointCounts.CyclicBounded

namespace Foundations.NumberTheory.AbelianSurfaces.CyclicCut
open LocalHecke Matrix PointCounts.GlobalGLn PointCounts.GLOrbitTransport
open PointCounts.GlobalGLn.Challenge ATG ATG.Phase Scalar.Places
open Foundations.Logic.Survival NumberField RamanujanBound.Statement
open scoped Classical NumberField.AdeleRing
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
variable {n : ℕ} [NeZero n] (w : LocalHecke.Prime) {S : Finset LocalHecke.Prime}
local notation "G" => GL (Fin n) 𝔸[ℚ]
local notation "Rows" => HeckeConstraint n S

/-- The double coset in the challenge is evaluated before taking any projection. -/
def equation (φ : G → ℂ) (β : LocalHecke.Prime → Fin n → ℂ) (r : Rows) (g : G) :=
  ∑ᶠ y ∈ MulAction.orbit (maximalCompact n r.p)
    (QuotientGroup.mk (heckeMatrix r.ϖ r.j) : LocalGL r.p n ⧸ maximalCompact n r.p),
    φ (g * matrixAt r.p y.out) = r.expected β * φ g

theorem simultaneous_field (hw : w ∈ S) :
    ∃ (β : LocalHecke.Prime → Fin n → ℂ) (t : Thread (L:=Reversible β S) (retreat β S)),
      (∀ m, IsCuspForm (t.val m).val.val.val ∧ (t.val m).val.val.val 1 = 1 ∧
        (∀ p ∉ S, IsUnramified p (t.val m).val.val.val) ∧
        ∀ r : Rows, r.j = n → ∀ g : G, equation (t.val m).val.val.val β r g) ∧
      ∀ F : Finset LocalHecke.Prime, ∃ k, ∀ m ≥ k,
        ∀ r : Rows, r.p ∈ F → ∀ γ : GL (Fin n) ℚ, ∀ u : goodMoves n S,
          ∀ a : List (CentralStep n S),
            equation (t.val m).val.val.val β r (ratAdele n γ * (travel a)⁻¹ * u.val) := by
  obtain ⟨β,top,_,t,⟨live,_,read⟩,_⟩ := inverse_survival (n:=n) w hw
  have root (m : ℕ) : (t.val m).val.val.val 1 = 1 := by
    have e := (t.val m).property.2 [] (Finset.mem_insert_self _ _) [] (Finset.mem_insert_self _ _)
    change (t.val m).val.val.val (1:G)⁻¹ = (1:ℂ) / 1 at e
    rwa [inv_one,div_one] at e
  have at_one (r : Rows) :
      ∃ k, ∀ m ≥ k, (sheets r (t.val m).val.val).val 1 = r.expected β := by
    obtain ⟨k,hk⟩ := read [r]
    refine ⟨k,fun m hm => ?_⟩
    have e := hk m hm []
    change (sheets r (t.val m).val.val).val (1:G)⁻¹ = r.expected β * 1 / 1 at e
    rwa [inv_one,div_one,mul_one] at e
  refine ⟨β,t,fun m => ⟨(live m).1,root m,(t.val m).val.property,?_⟩,fun F => ?_⟩
  · intro r hr g
    have good := (t.val m).val.property r.p r.hp
    rw [equation,as_sum r _ good,central_action r hr _ good,top r hr,one_mul]
    exact (live m).2 r.p g
  let I := ↥(F \ S) × Fin n
  let row (i : I) : Rows := ⟨i.1.val,(Finset.mem_sdiff.mp i.1.property).2,
    localPi i.1.val,val_localPi i.1.val,i.2.val+1,Nat.succ_pos _,i.2.isLt,1⟩
  choose cut valid using fun i => at_one (row i)
  let k := Finset.univ.sup cut
  refine ⟨k,fun m hm r hr γ u a => ?_⟩
  let i : I := (⟨r.p,Finset.mem_sdiff.mpr ⟨hr,r.hp⟩⟩,
    ⟨r.j-1,by have := r.lo; have := r.hj; omega⟩)
  have labelEq : label (row i) = label r :=
    Prod.ext rfl (Nat.sub_add_cancel r.lo)
  have eq := valid i m ((Finset.le_sup (Finset.mem_univ i)).trans hm)
  rw [(same_label _ _ labelEq).1,(same_label _ _ labelEq).2 β] at eq
  let x := (t.val m).val
  have keep (rs : List Rows) :
      (word rs x.val).val (ratAdele n γ * (travel a)⁻¹ * u.val) = (word rs x.val).val 1 := by
    rw [same_value _ (homogeneous_word x.val x.property rs)]
    have e := fixed_read x (live m).2 a rs 1
    rwa [one_mul] at e
  rw [equation,as_sum r _ (x.property r.p r.hp)]
  exact (keep [r]).trans (eq.trans (by
    have h : x.val.val (ratAdele n γ * (travel a)⁻¹ * u.val) = 1 := (keep []).trans (root m)
    exact (congrArg (r.expected β * ·) h |>.trans (mul_one _)).symm))

#print axioms simultaneous_field
end
end Foundations.NumberTheory.AbelianSurfaces.CyclicCut
