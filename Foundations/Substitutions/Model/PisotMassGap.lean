import Foundations.Substitutions.Dynamics.PisotResolution
import Foundations.Substitutions.Model.NeutralSpectrum
import Foundations.Substitutions.Model.UnmatchedOverlap

/-! The gap of the native overlap Hamiltonian for irreducible Pisot substitutions.

The nodes are all realized overlaps of the substitution, and the outgoing edges are all
overlapping pairs of subtiles. Deleting the coincidences leaves the matrix of unmatched
overlaps; the native Hamiltonian is `(1 - P)ᵀ (1 - P)`, where `P` is that matrix weighted by
overlap length and divided by the inflation factor.

This is a gap of a finite matrix. It is neither a lower bound for the frequencies of the
tiling flow nor a statement about a quantum field theory. -/

namespace Foundations.Substitutions.Model.PisotMassGap

open PisotSpec PisotSpec.Subst PisotSpec.OverlapCoincidence PairedOccurrenceEnumeration
open Foundations.Substitutions.Dynamics.SurvivalMass

variable {n : ℕ} {σ : Subst n} {β : ℝ} {ℓ : Fin n → ℝ}

/-- The substitution as data for the native overlap enumeration. -/
noncomputable def data (σ : Subst n) (β : ℝ) (ℓ : Fin n → ℝ) : SubstitutionData (Fin n) ℝ := ⟨β,σ.img,ℓ⟩

/-- An overlap with its first tile starting at the origin. -/
def place (o : Overlap n) : PairState (Fin n) ℝ := ⟨o.1,o.2.1,0,o.2.2⟩

theorem place_injective : Function.Injective (place (n := n)) := by
  rintro ⟨a,b,u⟩ ⟨c,d,v⟩ h
  simp only [place,PairState.mk.injEq] at h
  simp [h.1,h.2.1,h.2.2.2]

theorem prefixOffset_eq (ℓ : Fin n → ℝ) (w : List (Fin n)) (j : ℕ) : prefixOffset ℓ w j = pos ℓ w j := by
  induction w generalizing j with
  | nil => cases j <;> simp [prefixOffset,pos]
  | cons a w ih =>
    cases j with
    | zero => simp [prefixOffset,pos]
    | succ j => simp only [prefixOffset,ih,pos,List.take_succ_cons,List.map_cons,List.sum_cons]

theorem wordLength_eq (ℓ : Fin n → ℝ) (w : List (Fin n)) : wordLength ℓ w = (w.map ℓ).sum := by
  induction w with
  | nil => rfl
  | cons a w ih => simp only [wordLength,ih,List.map_cons,List.sum_cons]

theorem overlap_iff (o : Overlap n) : InteriorOverlap (data σ β ℓ) (place o) ↔ IsOverlap ℓ o := by
  simp only [InteriorOverlap,place,data,IsOverlap,zero_add]
  constructor
  · rintro ⟨h,k⟩
    exact ⟨k,by linarith⟩
  · rintro ⟨h,k⟩
    exact ⟨by linarith,h⟩

theorem separation_overlap (s : PairState (Fin n) ℝ) :
    InteriorOverlap (data σ β ℓ) s ↔ IsOverlap ℓ (s.plusLabel,s.minusLabel,separation s) := by
  rw [← normalise_overlap_iff,← overlap_iff (σ := σ) (β := β)]
  rfl

/-- Native children are exactly the children used in the trap theorem. -/
theorem child_of_mem {o : Overlap n} {e : (ℕ×ℕ) × PairState (Fin n) ℝ}
    (h : e ∈ overlappingChildren (data σ β ℓ) (place o)) :
    σ.IsChild β ℓ o (e.2.plusLabel,e.2.minusLabel,separation e.2) := by
  obtain ⟨⟨j,k⟩,t⟩ := e
  obtain ⟨⟨ha,hb,hx,hy⟩,ov⟩ := (mem_children_iff _ _ _ _ _).mp h
  obtain ⟨hj,ea⟩ := List.getElem?_eq_some_iff.mp ha
  obtain ⟨hk,eb⟩ := List.getElem?_eq_some_iff.mp hb
  refine ⟨j,k,hj,hk,?_,(separation_overlap t).mp ov⟩
  refine Prod.ext ea.symm (Prod.ext eb.symm ?_)
  simp only [separation,hx,hy,data,place,prefixOffset_eq,mul_zero,zero_add]

theorem mem_of_child {o c : Overlap n} (h : σ.IsChild β ℓ o c) :
    ∃ e ∈ overlappingChildren (data σ β ℓ) (place o), normalise e.2 = place c := by
  obtain ⟨j,k,hj,hk,rfl,ov⟩ := h
  let t : PairState (Fin n) ℝ := ⟨(σ.img o.1)[j],(σ.img o.2.1)[k],pos ℓ (σ.img o.1) j,β*o.2.2+pos ℓ (σ.img o.2.1) k⟩
  refine ⟨((j,k),t),(mem_children_iff _ _ _ _ _).mpr ⟨⟨?_,?_,?_,?_⟩,(separation_overlap t).mpr ov⟩,rfl⟩
  · exact List.getElem?_eq_getElem hj
  · exact List.getElem?_eq_getElem hk
  · simp [t,data,place,prefixOffset_eq]
  · simp [t,data,place,prefixOffset_eq]

theorem real_overlap {o : Overlap n} (real : σ.RealOverlap β ℓ o) : IsOverlap ℓ o := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,h⟩ := real
  exact h

/-- The realized overlaps. -/
abbrev Node (σ : Subst n) (β : ℝ) (ℓ : Fin n → ℝ) := {o : Overlap n // σ.RealOverlap β ℓ o}

noncomputable def nodeFintype (pisot : IsPisotPoly σ.mat.charpoly β) (det : σ.mat.det ≠ 0)
    (lengths : σ.LengthVec β ℓ) : Fintype (Node σ β ℓ) :=
  (realized_finite pisot (Resolution.rational_irreducible det pisot) lengths).fintype

open Classical in
/-- The target of an edge; off the actual edges the value is irrelevant. -/
noncomputable def target (i : Node σ β ℓ) (jk : ℕ×ℕ) : Node σ β ℓ :=
  if h : ∃ c : Node σ β ℓ, ∃ t, (jk,t) ∈ overlappingChildren (data σ β ℓ) (place i.1) ∧ normalise t = place c.1
  then h.choose else i

theorem target_spec (hb : 0 < β) (lengths : σ.LengthVec β ℓ) (i : Node σ β ℓ)
    (e : (ℕ×ℕ) × PairState (Fin n) ℝ) (he : e ∈ overlappingChildren (data σ β ℓ) (place i.1)) :
    normalise e.2 = place (target i e.1).1 := by
  have h : ∃ c : Node σ β ℓ, ∃ t, (e.1,t) ∈ overlappingChildren (data σ β ℓ) (place i.1) ∧ normalise t = place c.1 :=
    ⟨⟨_,realOverlap_child_realized σ β hb ℓ lengths i.2 (child_of_mem he)⟩,e.2,he,rfl⟩
  obtain ⟨t,ht,eq⟩ := h.choose_spec
  have same : t = e.2 := by
    have p := childAt_of_legal _ _ _ _ _ ((mem_children_iff _ _ _ _ _).mp ht).1
    have q := childAt_of_legal _ _ _ _ _ ((mem_children_iff _ _ _ _ _).mp (show ((e.1.1,e.1.2),e.2) ∈ _ from he)).1
    exact Option.some.inj (p.symm.trans q)
  rw [target,dif_pos h,← eq,same]

section Packet

variable (pisot : IsPisotPoly σ.mat.charpoly β) (det : σ.mat.det ≠ 0) (lengths : σ.LengthVec β ℓ)

/-- The complete native packet of an irreducible Pisot substitution. -/
noncomputable def packet : letI := nodeFintype pisot det lengths; letI := Classical.decEq (Node σ β ℓ)
    CompletePacket (Fin n) (Node σ β ℓ) ℝ :=
  letI := nodeFintype pisot det lengths
  letI := Classical.decEq (Node σ β ℓ)
  { system := data σ β ℓ
    beta_gt_one := pisot.2.1
    length_positive := lengths.1
    substitution_length := fun a => (wordLength_eq ℓ _).trans (σ.len_img lengths a)
    state := fun i => place i.1
    state_injective := fun i j h => Subtype.ext (place_injective h)
    normalised := fun i => by simp [normalise,separation,place]
    overlap := fun i => (overlap_iff i.1).mpr (real_overlap i.2)
    target := target
    child_normalises := fun i e he => target_spec (zero_lt_one.trans pisot.2.1) lengths i e he }

theorem coincidence_iff (i : Node σ β ℓ) :
    letI := nodeFintype pisot det lengths; letI := Classical.decEq (Node σ β ℓ)
    (packet pisot det lengths).coincidence i = true ↔ coincident i.1 := by
  simp [CompletePacket.coincidence,packet,place,separation,coincident]

/-- Every unmatched node has a path to a coincidence: this is the no-trap theorem. -/
theorem access : letI := nodeFintype pisot det lengths; letI := Classical.decEq (Node σ β ℓ)
    ∀ i : (packet pisot det lengths).NC, (packet pisot det lengths).ReachesCoincidence i := by
  letI := nodeFintype pisot det lengths
  letI := Classical.decEq (Node σ β ℓ)
  have hb := zero_lt_one.trans pisot.2.1
  let C := packet pisot det lengths
  have no (i : Node σ β ℓ) : C.coincidence i = false ↔ ¬ coincident i.1 := by
    rw [← coincidence_iff pisot det lengths i,Bool.not_eq_true]
  rintro ⟨⟨o,real⟩,nc⟩
  obtain ⟨c,path,same⟩ := reaches_coincidence pisot (Resolution.rational_irreducible det pisot) det lengths real
  have main : ∀ (a : Overlap n), Relation.ReflTransGen (σ.IsChild β ℓ) a c →
      ∀ (ra : σ.RealOverlap β ℓ a) (na : C.coincidence ⟨a,ra⟩ = false), C.ReachesCoincidence ⟨⟨a,ra⟩,na⟩ := by
    intro a h
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl =>
      intro ra na
      exact ((no ⟨c,ra⟩).mp na same).elim
    | head step rest ih =>
      rename_i a b
      intro ra na
      have rb := realOverlap_child_realized σ β hb ℓ lengths ra step
      obtain ⟨e,he,eq⟩ := mem_of_child step
      have hit : C.target ⟨a,ra⟩ e.1 = ⟨b,rb⟩ :=
        C.state_injective ((C.child_normalises ⟨a,ra⟩ e he).symm.trans eq)
      cases hc : C.coincidence ⟨b,rb⟩ with
      | true => exact .exit _ e he (by rw [hit]; exact hc)
      | false => exact .step _ ⟨⟨b,rb⟩,hc⟩ e he hit (ih rb hc)
  exact main o path real nc

/-- The least eigenvalue of the native Hamiltonian is positive. -/
theorem ground_energy_pos : letI := nodeFintype pisot det lengths; letI := Classical.decEq (Node σ β ℓ)
    ∀ [Nonempty (packet pisot det lengths).NC], 0 < (packet pisot det lengths).neutralGroundEnergy := by
  letI := nodeFintype pisot det lengths
  letI := Classical.decEq (Node σ β ℓ)
  intro _
  exact (packet pisot det lengths).neutral_ground_positive_iff_access.mpr (access pisot det lengths)

end Packet

section Transfer

variable {Label V : Type*} [DecidableEq Label] [Fintype V] [DecidableEq V] (C : CompletePacket Label V ℝ)

/-- If every unmatched node reaches a coincidence, all eigenvalues of the unmatched
count matrix lie in a disc of radius smaller than the inflation factor. -/
theorem transfer_radius (paths : ∀ i : C.NC, C.ReachesCoincidence i) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < C.system.beta ∧ ∀ (μ : ℂ) (f : C.NC → ℂ), f ≠ 0 →
      (∀ i, ∑ j, (C.ncCountMatrix i j : ℂ) * f j = μ * f i) → ‖μ‖ ≤ ρ := by
  classical
  have β0 : 0 < C.system.beta := zero_lt_one.trans C.beta_gt_one
  rcases isEmpty_or_nonempty C.NC with empty | _
  · exact ⟨0,le_rfl,β0,fun μ f hf _ => (hf (Subsingleton.elim _ _)).elim⟩
  let K := C.ncKernel
  obtain ⟨h,q,q0,q1,block⟩ := reachable_gives_uniform_block K ()
    (fun i => C.reachesCoincidence_reachesAbsorption i (paths i))
  have h0 : h ≠ 0 := by
    rintro rfl
    have b := block (Classical.arbitrary _)
    simp only [Kernel.survival] at b
    linarith
  let r := q ^ ((h:ℝ)⁻¹)
  have r0 : 0 ≤ r := Real.rpow_nonneg q0 _
  have rh : r ^ h = q := Real.rpow_inv_natCast_pow q0 h0
  have r1 : r < 1 := by
    by_contra! le
    have := one_le_pow₀ (n := h) le
    rw [rh] at this
    linarith
  refine ⟨C.system.beta*r,mul_nonneg β0.le r0,mul_lt_of_lt_one_right β0 r1,fun μ f hf eigen => ?_⟩
  let w : C.NC → ℝ := fun i => ‖f i‖/C.mass i.val
  have w0 (i : C.NC) : 0 ≤ w i := div_nonneg (norm_nonneg _) (C.mass_positive i.val).le
  let x := ‖μ‖/C.system.beta
  have x0 : 0 ≤ x := div_nonneg (norm_nonneg _) β0.le
  -- one step of the weighted transfer
  have step (i : C.NC) : x*w i ≤ K.transfer () w i := by
    have b := norm_sum_le (Finset.univ : Finset C.NC) fun j => (C.ncCountMatrix i j : ℂ) * f j
    rw [eigen i,norm_mul] at b
    have m := C.mass_positive i.val
    have e : K.transfer () w i = (∑ j, ‖(C.ncCountMatrix i j : ℂ) * f j‖)/(C.system.beta*C.mass i.val) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      have mj := (C.mass_positive j.val).ne'
      change C.ncCountMatrix i j * C.mass j.val/(C.system.beta*C.mass i.val) * (‖f j‖/C.mass j.val) = _
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (C.ncCount_nonnegative i j)]
      field_simp
    rw [e]
    calc x*w i = ‖μ‖*‖f i‖/(C.system.beta*C.mass i.val) := by simp only [x,w]; field_simp
      _ ≤ _ := by gcongr
  have iter (k : ℕ) (i : C.NC) : x^k*w i ≤ ((K.transfer ())^[k]) w i := by
    induction k generalizing i with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      calc x^(k+1)*w i = x^k*(x*w i) := by ring
        _ ≤ x^k*K.transfer () w i := mul_le_mul_of_nonneg_left (step i) (pow_nonneg x0 k)
        _ = K.transfer () (fun j => x^k*w j) i := (K.transfer_mul_const () (x^k) w i).symm
        _ ≤ _ := K.transfer_mono () ih i
  obtain ⟨s,_,big⟩ := Finset.exists_max_image Finset.univ w Finset.univ_nonempty
  have pos : 0 < w s := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hf
    exact (div_pos (norm_pos_iff.mpr hi) (C.mass_positive i.val)).trans_le (big i (Finset.mem_univ i))
  have bound : x^h*w s ≤ q*w s := by
    calc x^h*w s ≤ w s*K.survival () h s :=
          (iter h s).trans (K.transfer_iterate_le_survival () h (w s) w (fun i => big i (Finset.mem_univ i)) s)
      _ ≤ w s*q := mul_le_mul_of_nonneg_left (block s) pos.le
      _ = q*w s := mul_comm _ _
  have xh : x^h ≤ r^h := rh ▸ le_of_mul_le_mul_right bound pos
  have xr : x ≤ r := le_of_pow_le_pow_left₀ h0 r0 xh
  calc ‖μ‖ = C.system.beta*x := by simp only [x]; field_simp
    _ ≤ C.system.beta*r := mul_le_mul_of_nonneg_left xr β0.le

end Transfer

section Gap

variable (pisot : IsPisotPoly σ.mat.charpoly β) (det : σ.mat.det ≠ 0) (lengths : σ.LengthVec β ℓ)

/-- The unmatched overlaps grow strictly more slowly than the tiling. -/
theorem transfer_gap : letI := nodeFintype pisot det lengths; letI := Classical.decEq (Node σ β ℓ)
    ∃ ρ : ℝ, 0 ≤ ρ ∧ 0 < β - ρ ∧ ∀ (μ : ℂ) (f : (packet pisot det lengths).NC → ℂ), f ≠ 0 →
      (∀ i, ∑ j, ((packet pisot det lengths).ncCountMatrix i j : ℂ) * f j = μ * f i) → ‖μ‖ ≤ ρ := by
  letI := nodeFintype pisot det lengths
  letI := Classical.decEq (Node σ β ℓ)
  obtain ⟨ρ,h0,h1,h⟩ := transfer_radius (packet pisot det lengths) (access pisot det lengths)
  exact ⟨ρ,h0,sub_pos.mpr h1,h⟩

/-- On at least two letters there are unmatched overlaps. -/
theorem nc_nonempty (size : 2 ≤ n) : letI := nodeFintype pisot det lengths; letI := Classical.decEq (Node σ β ℓ)
    Nonempty (packet pisot det lengths).NC := by
  letI := nodeFintype pisot det lengths
  letI := Classical.decEq (Node σ β ℓ)
  obtain ⟨o,real,no⟩ := UnmatchedOverlap.exists_unmatched size pisot (Resolution.rational_irreducible det pisot) det lengths
  refine ⟨⟨⟨o,real⟩,?_⟩⟩
  rw [← Bool.not_eq_true,coincidence_iff]
  exact no

end Gap

section Speed

variable {Label V : Type*} [DecidableEq Label] [Fintype V] [DecidableEq V] (C : CompletePacket Label V ℝ)

/-- The native velocity matrix: Hamiltonian entries times differences of offsets. -/
noncomputable def velocity : Matrix C.NC C.NC ℝ := fun i j =>
  C.neutralH i j * (separation (C.state j.val) - separation (C.state i.val))

theorem velocity_gram : ((velocity C).transpose * velocity C).PosSemidef :=
  Matrix.posSemidef_conjTranspose_mul_self (velocity C)

variable [Nonempty C.NC]

/-- The square of the native information speed: the greatest eigenvalue of `velocityᵀ velocity`. -/
noncomputable def speedSquared : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (velocity_gram C).isHermitian.eigenvalues

theorem speedSquared_pos_iff : 0 < speedSquared C ↔ velocity C ≠ 0 := by
  have P := velocity_gram C
  constructor
  · rintro pos zero
    obtain ⟨i,_,hi⟩ := (Finset.lt_sup'_iff _).mp pos
    have : P.isHermitian.eigenvalues = 0 := P.isHermitian.eigenvalues_eq_zero_iff.mpr (by rw [zero,Matrix.mul_zero])
    rw [this] at hi
    exact lt_irrefl _ hi
  · intro nonzero
    by_contra! le
    apply nonzero
    have : P.isHermitian.eigenvalues = 0 := by
      funext i
      exact le_antisymm ((Finset.le_sup' _ (Finset.mem_univ i)).trans le) (P.eigenvalues_nonneg i)
    exact Matrix.conjTranspose_mul_self_eq_zero.mp (P.isHermitian.eigenvalues_eq_zero_iff.mp this)

/-- The native mass gap, from `E = m c²`. The native machine calls it undefined at speed zero;
here the value is then zero. -/
noncomputable def massGap : ℝ := C.neutralGroundEnergy / speedSquared C

theorem massGap_pos_iff (paths : ∀ i : C.NC, C.ReachesCoincidence i) : 0 < massGap C ↔ velocity C ≠ 0 := by
  have E := C.neutral_ground_positive_iff_access.mpr paths
  rw [← speedSquared_pos_iff]
  constructor
  · intro h
    by_contra! le
    exact absurd (div_nonpos_of_nonneg_of_nonpos E.le le) (not_le.mpr h)
  · exact div_pos E

end Speed

/-- Irreducible Pisot substitutions on at least two letters, of any degree and determinant: the
native overlap Hamiltonian has a positive least eigenvalue, the unmatched overlaps grow strictly
slower than the tiling, and the native mass gap is positive exactly when the native velocity is
not zero. -/
theorem pisot_gap (size : 2 ≤ n) (pisot : IsPisotPoly σ.mat.charpoly β) (det : σ.mat.det ≠ 0)
    (lengths : σ.LengthVec β ℓ) : letI := nodeFintype pisot det lengths; letI := Classical.decEq (Node σ β ℓ)
    ∃ _ : Nonempty (packet pisot det lengths).NC,
      0 < (packet pisot det lengths).neutralGroundEnergy ∧
      (∃ ρ : ℝ, 0 ≤ ρ ∧ 0 < β - ρ ∧ ∀ (μ : ℂ) (f : (packet pisot det lengths).NC → ℂ), f ≠ 0 →
        (∀ i, ∑ j, ((packet pisot det lengths).ncCountMatrix i j : ℂ) * f j = μ * f i) → ‖μ‖ ≤ ρ) ∧
      (0 < massGap (packet pisot det lengths) ↔ velocity (packet pisot det lengths) ≠ 0) := by
  letI := nodeFintype pisot det lengths
  letI := Classical.decEq (Node σ β ℓ)
  have ne := nc_nonempty pisot det lengths size
  exact ⟨ne,ground_energy_pos pisot det lengths,transfer_gap pisot det lengths,
    massGap_pos_iff _ (access pisot det lengths)⟩

end Foundations.Substitutions.Model.PisotMassGap
