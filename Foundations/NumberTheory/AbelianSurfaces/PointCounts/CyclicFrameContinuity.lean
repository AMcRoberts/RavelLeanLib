import Foundations.NumberTheory.AbelianSurfaces.PointCounts.CyclicArchimedean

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

local notation "Y" => (Fin n → Fin n → AdeleClass ℚ)

/- Test a complete word against the common translating operator. -/
omit [NeZero n] in
theorem word_killed (hw : w ∈ S) {k : ℕ} {g : G} {D : Module.End ℂ (Y → ℂ)}
    (rs : List Rows) {φ : space n} (h : φ ∈ killed w k g D) :
    word rs φ ∈ killed w k g D := by
  induction rs with
  | nil => exact h
  | cons r rs ih =>
    rw [word,LinearMap.comp_apply]
    simp only [sheets_indexed,LinearMap.sum_apply]
    apply Submodule.sum_mem
    intro j _
    apply shifted_killed w ih
    have ne : w ≠ r.p := fun e => r.hp (e ▸ hw)
    rw [pr,matrix_at,projGLAt_embedGLAt_ne n ne]
    exact (glK w n).one_mem

omit [NeZero n] in
theorem raw_cont (rs : List Rows) (f : G → ℂ) (h : Continuous f) :
    Continuous (rawWord rs f) := by
  induction rs with
  | nil => exact h
  | cons r rs ih =>
    let _ := localSheetsGLFintype r.p n r.j r.hj
    rw [rawWord_cons]
    change Continuous (fun g : G => ∑ i : r.Sheet, rawWord rs f (g * point r i))
    exact continuous_finsetSum _ (fun i _ => ih.comp (continuous_id.mul continuous_const))

theorem word_track (hw : w ∈ S) (m : ℕ) (c : Sites n) (rs : List Rows)
    (x : List Addr) (nd : (primes x).Nodup) (cover : Covered (selected n S m) x)
    (z : G) (h : track x z) :
    (word rs (corrected w S m c)).val z - (word rs (source w n)).val z =
      (probe w c (node w (ancestor x ++ rs)) -
        (word (ancestor x ++ rs) (source w n)).val 1) / volume x := by
  obtain ⟨a,u,rfl⟩ := h
  have keep (φ : spherical n S) (fix : φ ∈ centralSpace n S) :
      (word rs φ.val).val (endAtPath x * (travel a)⁻¹ * u.val) =
        (word rs φ.val).val (endAtPath x) := by
    have e := same_value _ (homogeneous_word _ φ.property rs) (endAtPath x * (travel a)⁻¹) 1 u
    rw [map_one,one_mul] at e
    exact e.trans (fixed_read φ fix a rs (endAtPath x))
  rw [keep ⟨_,corrected_good w hw m c⟩ (corrected_central w m c),
      keep ⟨_,fun p hp => source_good w p (fun eq => hp (eq.symm ▸ hw))⟩ (source_centre w)]
  exact sub_eq_iff_eq_add.mpr ((corrected_path w hw m c x nd cover rs).trans (add_comm _ _))

variable (c : ℕ → Sites n) (ρ : Reader)

def differenceWord (rs : List Rows) (m : ℕ) :=
  word rs (corrected w S m (c m) - source w n)

theorem through_difference (rs : List Rows) (g : G) :
    ρ.field (differenceWord w c rs) g =
      rawWord rs (ρ.field fun m => corrected w S m (c m)) g - (word rs (source w n)).val g := by
  rw [read_word]
  unfold Reader.field differenceWord
  simp only [map_sub,Submodule.coe_sub,Pi.sub_apply]
  exact (map_sub ρ.L (fun m => (word rs (corrected w S m (c m))).val g)
    (fun _ => (word rs (source w n)).val g)).trans (by rw [ρ.constant])

theorem difference_flat (hw : w ∈ S) (rs : List Rows) :
    SameSheets S (ρ.field (differenceWord w c rs)) := by
  intro r x s t nd g h hg hh
  obtain ⟨i,hi⟩ := active_cut (ancestor (⟨r,s⟩::x))
  apply ρ.agrees i
  intro m hm
  have a := word_track w hw m (c m) rs (⟨r,s⟩::x) nd (hi m hm _ rfl) g hg
  have b := word_track w hw m (c m) rs (⟨r,t⟩::x) nd (hi m hm _ rfl) h hh
  simp only [differenceWord,map_sub,Submodule.coe_sub,Pi.sub_apply]
  exact a.trans b.symm

theorem difference_cancels (hw : w ∈ S) (rs : List Rows) :
    FiniteCancellation w (ρ.field (differenceWord w c rs)) := by
  intro k lo hi g
  obtain ⟨a,s,l,ne,kill⟩ := common_product w g k lo hi
  let D := Cancellation.product a s l
  have van (m : ℕ) : D (sectionAt k g (differenceWord w c rs m).val) = 0 := by
    have seedKill : seed w ∈ killed w k g D := kill
    have hn := lt_of_le_of_lt lo hi
    have both := Submodule.sub_mem (killed w k g D)
      (corrected_killed (S:=S) w hn seedKill m (c m)) (source_killed w hn seedKill)
    have one : pr w (1:G) ∈ glK w n := by
      rw [pr,map_one,map_one]
      exact (glK w n).one_mem
    have e := word_killed w hw rs both 1 one
    rw [mul_one] at e
    exact e
  refine ⟨a,s,l,ne,?_⟩
  funext z
  have e := Cancellation.through_reader a s l ρ
    (fun m => sectionAt k g (differenceWord w c rs m).val) z
  refine e.trans ?_
  change ρ.L (fun m => D (sectionAt k g (differenceWord w c rs m).val) z) = 0
  simp only [van,Pi.zero_apply]
  exact map_zero ρ.L

theorem cancellation_of_constant (f : G → ℂ) (h : FiniteCancellation w f) (hn : 1 < n)
    (hc : ∀ x, f (unipotent 1 x) = f 1) : f 1 = 0 := by
  obtain ⟨a,s,l,ne,z⟩ := h 1 zero_lt_one hn 1
  have e : sectionAt 1 1 f = fun _ => f 1 := by
    funext t
    rw [sectionAt,mul_one,hc]
  rw [e] at z
  have prod (u : List (LocalTypes w n)) : ∃ b : ℂ, b ≠ 0 ∧
      Cancellation.product a s u (fun _ => f 1) = fun _ => b * f 1 := by
    induction u with
    | nil => exact ⟨1,one_ne_zero,funext fun _ => (one_mul _).symm⟩
    | cons i u ih =>
      obtain ⟨b,nz,eq⟩ := ih
      refine ⟨(1-s i)*b,mul_ne_zero (sub_ne_zero.mpr (ne i).symm) nz,?_⟩
      rw [Cancellation.product,LinearMap.comp_apply,eq]
      funext t
      change b * f 1 - s i * (b * f 1) = (1-s i) * b * f 1
      rw [mul_assoc,sub_mul,one_mul]
  obtain ⟨b,nz,hb⟩ := prod l
  rw [hb] at z
  exact (mul_eq_zero.mp (show b * f 1 = 0 from congrFun z 0)).resolve_left nz

theorem continuous_totals (hn : 1 < n) (hw : w ∈ S)
    (h : Continuous (ρ.field fun m => corrected w S m (c m))) (rs : List Rows) :
    rawWord rs (ρ.field fun m => corrected w S m (c m)) 1 = (word rs (source w n)).val 1 := by
  have cont : Continuous (ρ.field (differenceWord w c rs)) := by
    rw [funext (through_difference w c ρ rs)]
    exact (raw_cont rs _ h).sub (word rs (source w n)).property.1
  have zero := cancellation_of_constant w _ (difference_cancels w c ρ hw rs) hn
    (same_unipotent hn _ (difference_flat w c ρ hw rs) (ρ.left _) cont)
  rw [through_difference] at zero
  exact sub_eq_zero.mp zero

#print axioms continuous_totals
end
end Foundations.NumberTheory.AbelianSurfaces.CyclicCut
