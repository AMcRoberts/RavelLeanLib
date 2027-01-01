import Foundations.NumberTheory.AbelianSurfaces.PointCounts.CyclicCompatibility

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

def corrected (S : Finset LocalHecke.Prime) (m : ℕ) (c : Sites n) : space n :=
  source w n + meanOp (selected n S m) (blend w c (source w n) - source w n)

theorem corrected_good (hw : w ∈ S) (m : ℕ) (c : Sites n)
    (p : LocalHecke.Prime) (hp : p ∉ S) : IsUnramified p (corrected w S m c).val := by
  have u := source_good w (n:=n) p (fun h => hp (h.symm ▸ hw))
  have d : IsUnramified p (blend w c (source w n) - source w n).val :=
    fun k hk g => congrArg₂ (· - ·) (blend_unramified w hw c p hp k hk g) (u k hk g)
  exact fun k hk g => congrArg₂ (· + ·) (u k hk g)
    (mean_good (selected n S m) _ p d k hk g)

theorem corrected_central (m : ℕ) (c : Sites n) (p : LocalHecke.Prime) (g : G) :
    (corrected w S m c).val (g * centralStep n p) = (corrected w S m c).val g := by
  have d (q : LocalHecke.Prime) (z : G) :
      (blend w c (source w n) - source w n).val (z * centralStep n q) =
      (blend w c (source w n) - source w n).val z :=
    congrArg₂ (· - ·) (blend_global w c q z) (source_centre w q z)
  exact congrArg₂ (· + ·) (source_centre w p g)
    (mean_central (selected n S m) _ d p g)

theorem corrected_total (hw : w ∈ S) (m : ℕ) (c : Sites n) (rs : List Rows) :
    (word rs (corrected w S m c)).val 1 = probe w c (node w rs) := by
  have d (p) (hp : p ∉ S) : IsUnramified p (blend w c (source w n) - source w n).val :=
    fun k hk g => congrArg₂ (· - ·) (blend_unramified w hw c p hp k hk g)
      (source_good w p (fun h => hp (h.symm ▸ hw)) k hk g)
  rw [corrected,map_add,Submodule.coe_add,Pi.add_apply,mean_word _ _ d,mean_one,
    map_sub,Submodule.coe_sub,Pi.sub_apply,add_comm,sub_add_cancel,
    blend_word w hw,blend_one w hw c (node w rs),probe_eq]

/-- Only the discrepancy in the total is spread uniformly. -/
theorem corrected_path (hw : w ∈ S) (m : ℕ) (c : Sites n)
    (x : List Addr) (nd : (primes x).Nodup) (cover : Covered (selected n S m) x)
    (rs : List Rows) :
    (word rs (corrected w S m c)).val (endAtPath x) =
      (word rs (source w n)).val (endAtPath x) +
      (probe w c (node w (ancestor x ++ rs)) -
        (word (ancestor x ++ rs) (source w n)).val 1) / volume x := by
  have d (p) (hp : p ∉ S) : IsUnramified p (blend w c (source w n) - source w n).val :=
    fun k hk g => congrArg₂ (· - ·) (blend_unramified w hw c p hp k hk g)
      (source_good w p (fun h => hp (h.symm ▸ hw)) k hk g)
  rw [corrected,map_add,Submodule.coe_add,Pi.add_apply,path_read _ _ d x nd cover,
    map_sub,Submodule.coe_sub,Pi.sub_apply,blend_word w hw,
    blend_one w hw c (node w (ancestor x ++ rs)),probe_eq]

theorem corrected_track (hw : w ∈ S) (m : ℕ) (c : Sites n)
    (x : List Addr) (nd : (primes x).Nodup) (cover : Covered (selected n S m) x)
    (z : G) (h : track x z) :
    (corrected w S m c).val z - (source w n).val z =
      (probe w c (node w (ancestor x)) - (word (ancestor x) (source w n)).val 1) / volume x := by
  obtain ⟨a,u,rfl⟩ := h
  have keep (φ : spherical n S) (fix : φ ∈ centralSpace n S) :
      φ.val.val (endAtPath x * (travel a)⁻¹ * u.val) = φ.val.val (endAtPath x) := by
    have e := same_value φ.val φ.property (endAtPath x * (travel a)⁻¹) 1 u
    rw [map_one,one_mul] at e
    exact e.trans (fixed_read φ fix a [] (endAtPath x))
  have e := corrected_path w hw m c x nd cover []
  rw [List.append_nil] at e
  rw [keep ⟨_,corrected_good w hw m c⟩ (corrected_central w m c),
      keep ⟨_,fun p hp => source_good w p (fun eq => hp (eq.symm ▸ hw))⟩ (source_centre w)]
  exact sub_eq_iff_eq_add.mpr (e.trans (add_comm _ _))

theorem correction_survival (hw : w ∈ S) :
    ∃ (α : LocalHecke.Prime → Fin n → ℂ) (c : ℕ → Sites n),
      (∀ r : Rows, r.j = n → r.expected α = 1) ∧
      (∀ m, IsCuspForm (corrected w S m (c m)).val ∧
        (corrected w S m (c m)).val 1 = 1) ∧
      ∀ rs : List Rows, ∃ k, ∀ m ≥ k,
        (word rs (corrected w S m (c m))).val 1 = profile α rs := by
  obtain ⟨α,L,top,one,law,_,b,hb,_⟩ := sampling_survival (n:=n) w hw
  have stage (m : ℕ) : ∃ c : Sites n, ∀ x ∈ windowTests n w S m, probe w c x = L x := by
    obtain ⟨_,⟨c,rfl⟩,eq,_,_⟩ := (b.val m).property
    exact ⟨c,fun x hx => (eq ⟨x,hx⟩).symm.trans (hb m ⟨x,hx⟩)⟩
  choose c read using stage
  refine ⟨α,c,top,fun m => ?_,fun rs => ?_⟩
  · have e : (corrected w S m (c m)).val 1 = 1 :=
      (corrected_total w hw m _ []).trans ((read m _ (starts _ _ _ m)).trans one)
    obtain ⟨co,bd,left,z⟩ := (corrected w S m (c m)).property
    exact ⟨⟨fun h => one_ne_zero (e.symm.trans (congrFun h 1)),co,bd,left,z⟩,e⟩
  have value (ts : List Rows) : L (node w ts) = profile α ts := by
    induction ts with
    | nil => exact one
    | cons r ts ih => exact (law r (node w ts)).trans (congrArg (r.expected α * ·) ih)
  obtain ⟨k,hk⟩ := reaches w rs
  exact ⟨k,fun m hm => (corrected_total w hw m _ rs).trans
    ((read m _ (node_in w rs (retained w hm rs hk))).trans (value rs))⟩

#print axioms corrected_track
#print axioms correction_survival
end
end Foundations.NumberTheory.AbelianSurfaces.CyclicCut
