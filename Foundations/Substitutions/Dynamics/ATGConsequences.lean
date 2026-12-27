import Foundations.Substitutions.Dynamics.ATGCriticalCarrier
import Foundations.Substitutions.Dynamics.OneGhostGap
import Foundations.Substitutions.Model.ATGPacketGap
import Foundations.Substitutions.Model.NativeMass

/-! Critical and escaping outcomes of the same indexed overlap packet. -/
namespace PisotSpec.ATGConclusions

open Subst SplitSlow CriticalCarrier OverlapCoincidence BalanceRigidity StaggeredReturnFamily
open Foundations.Substitutions.Model Foundations.Substitutions.Model.PisotMassGap
open Foundations.Substitutions.Dynamics.SurvivalMass
open Foundations.Substitutions.Geometry Foundations.Substitutions.Geometry.PhysicalWordRealization
open CompactOriginalPhysicalSource MeasureTheory Matrix Polynomial
open PairedOccurrenceEnumeration Filter Topology

variable {n : ℕ} {σ : Subst n} {β : ℝ} {ℓ : Fin n → ℝ}

/-- Full unmatched width on an actual same-letter return at every depth. -/
def Saturated (σ : Subst n) (β : ℝ) (ℓ : Fin n → ℝ) : Prop :=
  ∃ o, σ.RealOverlap β ℓ o ∧ ∀ k, unmatchedWidth σ β ℓ k o = β^k * ovLen ℓ o

theorem full_width (len : σ.LengthVec β ℓ) (hb : 0 < β)
    {T : Finset (Overlap n)} (tr : σ.IsTrapSet β ℓ T) {o : Overlap n} (ho : o ∈ T)
    (m : ℕ) : unmatchedWidth σ β ℓ m o = β^m * ovLen ℓ o := by
  classical
  have step (w : List (Overlap n)) (inT : ∀ a ∈ w, a ∈ T) :
      ((w.flatMap (σ.trapSub β ℓ)).map (unmatchedWeight ℓ)).sum =
        β * (w.map (unmatchedWeight ℓ)).sum := by
    induction w with
    | nil => simp
    | cons a w ih =>
      have ha := inT a (by simp)
      have child : ((σ.trapSub β ℓ a).map (unmatchedWeight ℓ)) =
          (σ.trapSub β ℓ a).map (ovLen ℓ) := by
        refine List.map_congr_left fun c hc => ?_
        exact if_neg (tr.noncoin c (tr.closed _ ha _ (σ.trapSub_mem len hb (tr.overlap _ ha) hc)))
      have weight : unmatchedWeight ℓ a = ovLen ℓ a := if_neg (tr.noncoin _ ha)
      rw [List.flatMap_cons,List.map_append,List.sum_append,child,σ.trapSub_len len hb (tr.overlap _ ha),
        ih (fun b u => inT b (List.mem_cons_of_mem _ u)),List.map_cons,List.sum_cons,weight,mul_add]
  have all (k : ℕ) : ∀ a ∈ wordIter (σ.trapSub β ℓ) k o, a ∈ T := by
    induction k with
    | zero => simpa [wordIter] using ho
    | succ k ih =>
      intro a ha
      obtain ⟨b,hb',e⟩ := List.mem_flatMap.mp ha
      exact tr.closed _ (ih _ hb') _ (σ.trapSub_mem len hb (tr.overlap _ (ih _ hb')) e)
  unfold unmatchedWidth
  induction m with
  | zero => simp [wordIter,unmatchedWeight,tr.noncoin _ ho]
  | succ m ih => rw [wordIter,step _ (all m),ih,pow_succ',mul_assoc]

theorem saturated_iff (len : σ.LengthVec β ℓ) (hb : 0 < β)
    (fin : {o : Overlap n | σ.RealOverlap β ℓ o}.Finite) :
    Saturated σ β ℓ ↔ ¬ TrapFree σ β ℓ := by
  constructor
  · rintro ⟨o,real,full⟩ free
    obtain ⟨K,θ,_,_,small,loss⟩ := unmatched_decay hb len fin free
    have lt := mul_lt_of_lt_one_left (mul_pos (pow_pos hb K)
      (ovLen_pos len.1 (real_overlap real))) small
    have bad := loss o real 1
    rw [one_mul,pow_one,full] at bad
    exact lt.not_ge bad
  · intro no
    unfold TrapFree at no
    push Not at no
    obtain ⟨T,h,o,ho,real⟩ := no
    exact ⟨o,real,full_width len hb h ho⟩

theorem saturation_outputs (len : σ.LengthVec β ℓ) (expands : 1 < β)
    (fin : {o : Overlap n | σ.RealOverlap β ℓ o}.Finite) (sat : Saturated σ β ℓ) :
    TiledReturn σ β ℓ ∧ (IsPisotPoly σ.mat.charpoly β →
      HasCarrier ℓ ∧ ∃ ψ G, Charged σ ℓ ψ G) := by
  have no := (saturated_iff len (zero_lt_one.trans expands) fin).mp sat
  unfold TrapFree at no
  push Not at no
  obtain ⟨T,tr,o,ho,real⟩ := no
  have tile := tiled_return_of_trap len expands tr o ho real
  exact ⟨tile,fun pisot => ⟨tile.carrier pisot len,tile.charged pisot len⟩⟩

/-- The nonzero factor of the original characteristic polynomial tests
the count transfer for any multiplicity of the zero root. -/
theorem counts_factor {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℤ) {q : ℤ[X]} (hq : IsPisotPoly q β) (nz : q.coeff 0 ≠ 0) :
    (M.map (Int.castRingHom ℝ)).charpoly.eval β = 0 ↔ q ∣ M.charpoly := by
  have cast (f : ℤ[X]) :
      aeval β (f.map (Int.castRingHom ℚ)) = (f.map (Int.castRingHom ℝ)).eval β := by
    rw [aeval_def,← eval_map,Polynomial.map_map,
      RingHom.ext_int ((algebraMap ℚ ℝ).comp (Int.castRingHom ℚ)) (Int.castRingHom ℝ)]
  have irr := (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast
    hq.1.isPrimitive).mp (irreducible_of_pisot hq nz)
  have root := (cast q).trans (pisot_real_root q β hq)
  have minimal := minpoly.eq_of_irreducible_of_monic irr root (hq.1.map _)
  have lift : q ∣ M.charpoly ↔ q.map (Int.castRingHom ℚ) ∣ M.charpoly.map (Int.castRingHom ℚ) := by
    rw [← algebraMap_int_eq]
    exact (M.charpoly_monic.dvd_iff_fraction_map_dvd_fraction_map hq.1).symm
  rw [lift,Matrix.charpoly_map,← cast,minimal]
  constructor
  · exact minpoly.dvd ℚ β
  · rintro ⟨f,h⟩
    rw [h,map_mul,minpoly.aeval,zero_mul]

theorem saturated_iff_factor (len : σ.LengthVec β ℓ)
    (fin : {o : Overlap n | σ.RealOverlap β ℓ o}.Finite) {q : ℤ[X]}
    (hq : IsPisotPoly q β) (nz : q.coeff 0 ≠ 0) :
    let _ := nodeFintype fin
    let _ := Classical.decEq (Node σ β ℓ)
    let C := packet hq.2.1.le fin len
    Saturated σ β ℓ ↔ q ∣ (countsZ C).charpoly := by
  let _ := nodeFintype fin
  let _ := Classical.decEq (Node σ β ℓ)
  let C := packet hq.2.1.le fin len
  have eq : (countsZ C).map (Int.castRingHom ℝ) = C.ncCountMatrix := by
    ext i j
    simp [countsZ,CompletePacket.ncCountMatrix]
  have accessTest : C.ncCountMatrix.charpoly.eval β ≠ 0 ↔ TrapFree σ β ℓ :=
    (packet_charpoly_test C).trans (packet_access_iff hq.2.1.le fin len)
  exact (saturated_iff len (zero_lt_one.trans hq.2.1) fin).trans (by
    rw [← accessTest,not_ne_iff,← eq]
    exact counts_factor _ hq nz)

/-- The zero of the native Hamiltonian identifies the saturated rows,
including in a mixed packet. This is independent of the velocity. -/
theorem zero_iff_saturated (len : σ.LengthVec β ℓ) (expands : 1 < β)
    (fin : {o : Overlap n | σ.RealOverlap β ℓ o}.Finite) :
    let _ := nodeFintype fin
    let _ := Classical.decEq (Node σ β ℓ)
    let C := packet expands.le fin len
    ∀ [Nonempty C.NC], C.neutralGroundEnergy = 0 ↔ Saturated σ β ℓ := by
  let _ := nodeFintype fin
  let _ := Classical.decEq (Node σ β ℓ)
  let C := packet expands.le fin len
  intro _ _ _ inst
  exact C.neutral_zero_iff_closed.trans (C.closed_nc_iff_not_all_reach.trans
    ((not_congr (packet_access_iff expands.le fin len)).trans
    (saturated_iff len (zero_lt_one.trans expands) fin).symm))

theorem full_mass_criterion (len : σ.LengthVec β ℓ) (expands : 1 < β)
    (fin : {o : Overlap n | σ.RealOverlap β ℓ o}.Finite) :
    let _ := nodeFintype fin
    let _ := Classical.decEq (Node σ β ℓ)
    let C := packet expands.le fin len
    ∀ [Nonempty C.NC], (massGap C = 0 ↔ Saturated σ β ℓ ∨ velocity C = 0) ∧
      (0 < massGap C ↔ ¬ Saturated σ β ℓ ∧ velocity C ≠ 0) := by
  let _ := nodeFintype fin
  let _ := Classical.decEq (Node σ β ℓ)
  let C := packet expands.le fin len
  intro _ _ _ inst
  have cl : C.HasClosedNCClass ↔ Saturated σ β ℓ :=
    C.neutral_zero_iff_closed.symm.trans (zero_iff_saturated len expands fin)
  have z := C.native_mass_zero_iff.trans (or_congr cl Iff.rfl)
  refine ⟨z,fun h => not_or.mp (mt z.mpr h.ne'),?_⟩
  rintro ⟨escape,moving⟩
  have all := not_not.mp (mt C.closed_nc_iff_not_all_reach.mpr (mt cl.mp escape))
  exact (massGap_pos_iff C all).mpr moving

/-- Exact integral test. The factor and prime test work for any number
of zero roots, including none, with the empty unmatched packet allowed. -/
theorem all_orders_test (pisot : IsPisotPoly σ.mat.charpoly β) (len : σ.LengthVec β ℓ) :
    let fin := realized_finite pisot len
    let _ := nodeFintype fin
    let _ := Classical.decEq (Node σ β ℓ)
    let C := packet pisot.2.1.le fin len
    ∃ (k : ℕ) (q : ℤ[X]), σ.mat.charpoly = X^k * q ∧ q.coeff 0 ≠ 0 ∧ IsPisotPoly q β ∧
      (Saturated σ β ℓ ↔ q ∣ (countsZ C).charpoly) ∧
      (TrapFree σ β ℓ ↔ ∃ p : ℕ, p.Prime ∧
        ¬ q.map (Int.castRingHom (ZMod p)) ∣ (countsZ C).charpoly.map (Int.castRingHom (ZMod p))) := by
  intro fin
  let _ := nodeFintype fin
  let _ := Classical.decEq (Node σ β ℓ)
  let C := packet pisot.2.1.le fin len
  obtain ⟨k,q,fac,nz,hq⟩ := pisot_split pisot
  have hit : Saturated σ β ℓ ↔ q ∣ (countsZ C).charpoly := saturated_iff_factor len fin hq nz
  refine ⟨k,q,fac,nz,hq,hit,?_⟩
  rw [← detects_mod_prime _ _ hq.1,← hit,saturated_iff len (zero_lt_one.trans pisot.2.1) fin,not_not]

/-- The automaton conclusion through the lifted carrier. -/
theorem certificate_nonhalting : NeverHalts := LCP_neverHalts CriticalCarrier.linearCarrierPrinciple

/-- At strictly positive fixed separation only the first minus child
can participate. Any earlier minus child immediately beside a later
one would also overlap the same plus child, with a different separation. -/
private theorem positive_fixed_slot (len : σ.LengthVec β ℓ)
    (a : Overlap n) (pos : 0 < a.2.2)
    (fixed : ∀ j k, j < (σ.img a.1).length → k < (σ.img a.2.1).length →
      IsOverlap ℓ (σ.childAt β ℓ a j k) → (σ.childAt β ℓ a j k).2.2 = a.2.2)
    {j k : ℕ} (hj : j < (σ.img a.1).length) (hk : k < (σ.img a.2.1).length)
    (ov : IsOverlap ℓ (σ.childAt β ℓ a j k)) : k = 0 := by
  cases k with
  | zero => rfl
  | succ k =>
    have hk' : k < (σ.img a.2.1).length := by omega
    have eq := fixed j (k+1) hj hk ov
    have upper := ov.1
    simp only [Subst.childAt,List.getD_eq_getElem _ _ hj,Subst.pos_succ ℓ _ k hk'] at eq upper
    have earlier : IsOverlap ℓ (σ.childAt β ℓ a j k) := by
      simp only [IsOverlap,Subst.childAt,List.getD_eq_getElem _ _ hj,List.getD_eq_getElem _ _ hk']
      constructor <;> linarith only [eq,upper,pos,len.1 ((σ.img a.2.1)[k])]
    have other := fixed j k hj hk' earlier
    simp only [Subst.childAt] at other
    exfalso
    linarith only [eq,other,len.1 ((σ.img a.2.1)[k])]

private theorem positive_fixed_unique (len : σ.LengthVec β ℓ)
    (a : Overlap n) (pos : 0 < a.2.2)
    (fixed : ∀ j k, j < (σ.img a.1).length → k < (σ.img a.2.1).length →
      IsOverlap ℓ (σ.childAt β ℓ a j k) → (σ.childAt β ℓ a j k).2.2 = a.2.2)
    {j k j' k' : ℕ} (hj : j < (σ.img a.1).length) (hk : k < (σ.img a.2.1).length)
    (hj' : j' < (σ.img a.1).length) (hk' : k' < (σ.img a.2.1).length)
    (ov : IsOverlap ℓ (σ.childAt β ℓ a j k)) (ov' : IsOverlap ℓ (σ.childAt β ℓ a j' k')) :
    (j,k) = (j',k') := by
  have same : k = k' := (positive_fixed_slot len a pos fixed hj hk ov).trans
    (positive_fixed_slot len a pos fixed hj' hk' ov').symm
  subst k'
  have f := fixed j k hj hk ov
  have g := fixed j' k hj' hk' ov'
  simp only [Subst.childAt] at f g
  have eq : Subst.pos ℓ (σ.img a.1) j = Subst.pos ℓ (σ.img a.1) j' := by linarith
  by_cases h : j = j'
  · rw [h]
  rcases lt_or_gt_of_ne h with lt | gt
  · exact ((Subst.pos_strictMono ℓ len.1 _ lt hj'.le).ne eq).elim
  · exact ((Subst.pos_strictMono ℓ len.1 _ gt hj.le).ne eq.symm).elim

theorem constant_trap_aligned (len : σ.LengthVec β ℓ) (expands : 1 < β)
    {T : Finset (Overlap n)} (tr : σ.IsTrapSet β ℓ T)
    (constant : ∀ a ∈ T, ∀ b, σ.IsChild β ℓ a b → b.2.2 = a.2.2) :
    ∀ a ∈ T, a.2.2 = 0 := by
  intro a ha
  have reach {o} (w : Relation.ReflTransGen (σ.IsChild β ℓ) a o) : o ∈ T ∧ o.2.2 = a.2.2 := by
    induction w with
    | refl => exact ⟨ha,rfl⟩
    | tail _ c ih => exact ⟨tr.closed _ ih.1 _ c,(constant _ ih.1 _ c).trans ih.2⟩
  obtain ⟨o,ho,path,_,j,k,j',k',diff,hj,hk,hj',hk',ov,ov',_,_⟩ :=
    σ.exists_returning_branch_in_trap expands len tr ha
  have fixed : ∀ j k, j < (σ.img o.1).length → k < (σ.img o.2.1).length →
      IsOverlap ℓ (σ.childAt β ℓ o j k) → (σ.childAt β ℓ o j k).2.2 = o.2.2 :=
    fun _ _ u v w => constant o ho _ (σ.isChild_childAt _ _ _ _ _ u v w)
  rw [← (reach path).2]
  rcases lt_trichotomy 0 o.2.2 with pos | eq | neg
  · exact (diff (positive_fixed_unique len o pos fixed hj hk hj' hk' ov ov')).elim
  · exact eq.symm
  · have rev : ∀ i l, i < (σ.img (swapO o).1).length → l < (σ.img (swapO o).2.1).length →
        IsOverlap ℓ (σ.childAt β ℓ (swapO o) i l) →
          (σ.childAt β ℓ (swapO o) i l).2.2 = (swapO o).2.2 := by
      intro i l hi hl legal
      rw [σ.childAt_swapO,isOverlap_swapO] at legal
      rw [σ.childAt_swapO]
      exact congrArg Neg.neg (fixed l i hl hi legal)
    have e := positive_fixed_unique len (swapO o) (neg_pos.mpr neg) rev hk hj hk' hj'
      (by rwa [σ.childAt_swapO,isOverlap_swapO]) (by rwa [σ.childAt_swapO,isOverlap_swapO])
    exact (diff (congrArg Prod.swap e)).elim

/-- Velocity zero would keep every edge of the realized trap at a single
offset along its path. Hence a displaced realized class forces motion. -/
theorem displaced_motion (len : σ.LengthVec β ℓ) (expands : 1 < β)
    (fin : {o : Overlap n | σ.RealOverlap β ℓ o}.Finite)
    {T : Finset (Overlap n)} (tr : σ.IsTrapSet β ℓ T)
    (real : ∀ o ∈ T, σ.RealOverlap β ℓ o)
    (off : ∃ o ∈ T, o.2.2 ≠ 0) :
    let _ := nodeFintype fin
    let _ := Classical.decEq (Node σ β ℓ)
    velocity (packet expands.le fin len) ≠ 0 := by
  let _ := nodeFintype fin
  let _ := Classical.decEq (Node σ β ℓ)
  let C := packet expands.le fin len
  intro _ _ zero
  have node (u : Overlap n) (hu : u ∈ T) : C.coincidence ⟨u,real u hu⟩ = false := by
    rw [Bool.eq_false_iff]
    exact fun h => tr.noncoin _ hu ((coincidence_iff expands.le fin len _).mp h)
  obtain ⟨o,ho,ne⟩ := off
  apply ne
  refine constant_trap_aligned len expands tr ?_ o ho
  intro u hu v edge
  have hv := tr.closed _ hu _ edge
  let i : C.NC := ⟨⟨u,real u hu⟩,node u hu⟩
  let j : C.NC := ⟨⟨v,real v hv⟩,node v hv⟩
  obtain ⟨e,he,eq⟩ := mem_of_child edge
  have target : C.target i.val e.1 = j.val :=
    C.state_injective ((C.child_normalises i.val e he).symm.trans eq)
  have pos : 0 < C.neutralSurvival i j :=
    C.full_entry_positive_of_child i.val j.val ⟨e,he,target⟩
  by_contra diff
  apply pos.ne'
  apply NativeMass.edge_of_velocity_zero C zero i j
  change v.2.2 - 0 ≠ u.2.2 - 0
  rwa [sub_zero,sub_zero]

/-- At a one-zero-root singularity of degree at least two the zero mass
comes from the ground state, and the first excitation has positive mass. -/
theorem singular_excitation {p : ℕ} {σ : Subst (p+1)} {ℓ : Fin (p+1) → ℝ}
    (hp : 2 ≤ p) (pisot : IsPisotPoly σ.mat.charpoly β)
    (len : σ.LengthVec β ℓ) {q : ℤ[X]} (fac : σ.mat.charpoly = X*q) (nz : q.coeff 0 ≠ 0)
    (sat : Saturated σ β ℓ) :
    let fin := realized_finite pisot len
    let _ := nodeFintype fin
    let _ := Classical.decEq (Node σ β ℓ)
    let C := packet pisot.2.1.le fin len
    ∃ _ : Nonempty C.NC, 0 < speedSquared C ∧ massGap C = 0 ∧
      ∃ m : ℝ, 0 < m ∧ m * speedSquared C ∈ spectrum ℝ C.neutralH ∧
        ∀ x : ℝ, x * speedSquared C ∈ spectrum ℝ C.neutralH → 0 < x → m ≤ x := by
  classical
  intro fin
  let _ := nodeFintype fin
  let _ := Classical.decEq (Node σ β ℓ)
  let C := packet pisot.2.1.le fin len
  have hb := zero_lt_one.trans pisot.2.1
  have no := (saturated_iff len hb fin).mp sat
  unfold TrapFree at no
  push Not at no
  obtain ⟨T,tr,o,ho,real⟩ := no
  let R := T.filter (σ.RealOverlap β ℓ)
  have sub (u : Overlap (p+1)) (hu : u ∈ R) := (Finset.mem_filter.mp hu).1
  have actual (u : Overlap (p+1)) (hu : u ∈ R) := (Finset.mem_filter.mp hu).2
  have hR : σ.IsTrapSet β ℓ R :=
    ⟨fun u hu => tr.overlap _ (sub u hu),fun u hu => tr.noncoin _ (sub u hu),
      fun u hu v edge => Finset.mem_filter.mpr ⟨tr.closed _ (sub u hu) _ edge,
        realOverlap_child_realized σ β hb ℓ len (actual u hu) edge⟩⟩
  have displaced := missed_offset hp pisot len fac nz
    (show R.Nonempty from ⟨o,Finset.mem_filter.mpr ⟨ho,real⟩⟩) hR
  have moving : velocity C ≠ 0 := displaced_motion len pisot.2.1 fin hR actual displaced
  have ne : Nonempty C.NC := nc_nonempty pisot.2.1.le fin len ⟨o,real,tr.noncoin o ho⟩
  obtain ⟨m,pos,mem,least,_⟩ := C.first_positive_mass moving
  exact ⟨ne,(speedSquared_pos_iff C).mpr moving,
    (full_mass_criterion len pisot.2.1 fin).1.mpr (Or.inl sat),m,pos,mem,least⟩

/-- A single unmatched overlap cannot reproduce only itself. Its first
children would have equal lengths, then the two depth-n image words
would have equal counts while using disjoint single letters. -/
theorem no_singleton (len : σ.LengthVec β ℓ) (expands : 1 < β)
    (nil : GhostsDie σ ℓ) (o : Overlap n) (ov : IsOverlap ℓ o) (nc : ¬ coincident o)
    (only : ∀ c, σ.IsChild β ℓ o c → c = o) : False := by
  classical
  let T : Finset (Overlap n) := {o}
  have mem (u : Overlap n) : u ∈ T ↔ u = o := Finset.mem_singleton
  have ho := (mem _).mpr rfl
  have tr : σ.IsTrapSet β ℓ T := by
    constructor
    · exact fun u h => (mem u).mp h ▸ ov
    · exact fun u h => (mem u).mp h ▸ nc
    · intro u h c child
      rw [(mem _).mp h] at child
      exact (mem _).mpr (only c child)
  have zero : o.2.2 = 0 := by
    apply constant_trap_aligned len expands tr _ o ho
    intro u hu v edge
    rw [(mem u).mp hu] at edge ⊢
    rw [only _ edge]
  have ne : o.1 ≠ o.2.1 := fun eq => nc ⟨eq,zero⟩
  have hb := zero_lt_one.trans expands
  have longer (a : Fin n) : ℓ a < Subst.pos ℓ (σ.img a) (σ.img a).length := by
    rw [Subst.pos_length,σ.len_img len]
    exact lt_mul_of_one_lt_left (len.1 a) expands
  have pos (a : Fin n) : 0 < (σ.img a).length := by
    by_contra! h
    have g := longer a
    rw [Nat.eq_zero_of_le_zero h,Subst.pos_zero] at g
    exact g.not_ge (len.1 a).le
  have first : ((σ.img o.1)[0]'(pos _),(σ.img o.2.1)[0]'(pos _),(0:ℝ)) = o :=
    only _ ⟨0,0,pos _,pos _,by simp [zero,Subst.pos_zero],len.1 _,neg_lt_zero.mpr (len.1 _)⟩
  have l₁ : (σ.img o.1)[0]'(pos _) = o.1 := congrArg Prod.fst first
  have l₂ : (σ.img o.2.1)[0]'(pos _) = o.2.1 := congrArg (fun z : Overlap n => z.2.1) first
  have atOne (a : Fin n) (h : (σ.img a)[0]'(pos _) = a) :
      Subst.pos ℓ (σ.img a) 1 = ℓ a := by
    rw [Subst.pos_succ ℓ _ 0 (pos a),Subst.pos_zero,h,zero_add]
  have second (a : Fin n) (h : (σ.img a)[0]'(pos _) = a) : 1 < (σ.img a).length := by
    by_contra! small
    exact (longer a).not_ge ((Subst.pos_mono ℓ len.1 _ small).trans_eq (atOne a h))
  have size : ℓ o.1 = ℓ o.2.1 := by
    rcases lt_trichotomy (ℓ o.1) (ℓ o.2.1) with lt|eq|gt
    · have pair : ((σ.img o.1)[1]'(second _ l₁),(σ.img o.2.1)[0]'(pos _),-ℓ o.1) = o := by
        apply only
        refine ⟨1,0,second _ l₁,pos _,by simp [zero,atOne _ l₁,Subst.pos_zero],?_,?_⟩
        · exact lt_trans (neg_lt_zero.mpr (len.1 _)) (len.1 _)
        · change -ℓ ((σ.img o.2.1)[0]'(pos _)) < -ℓ o.1
          rw [l₂]; exact neg_lt_neg lt
      have wrong : -ℓ o.1 = 0 := (congrArg (fun z : Overlap n => z.2.2) pair).trans zero
      exact ((neg_lt_zero.mpr (len.1 _)).ne wrong).elim
    · exact eq
    · have pair : ((σ.img o.1)[0]'(pos _),(σ.img o.2.1)[1]'(second _ l₂),ℓ o.2.1) = o := by
        apply only
        refine ⟨0,1,pos _,second _ l₂,by simp [zero,atOne _ l₂,Subst.pos_zero],?_,?_⟩
        · change ℓ o.2.1 < ℓ ((σ.img o.1)[0]'(pos _))
          rw [l₁]; exact gt
        · exact lt_trans (neg_lt_zero.mpr (len.1 _)) (len.1 _)
      have wrong : ℓ o.2.1 = 0 := (congrArg (fun z : Overlap n => z.2.2) pair).trans zero
      exact ((len.1 _).ne' wrong).elim
  let x := σ.iter n o.1
  let y := σ.iter n o.2.1
  have bal : ab x = ab y := by
    have kill := nil (Pi.single o.1 1 - Pi.single o.2.1 1) (by
      rw [ExposedPairExclusion.length_sub,ResetBranching.length_single,
        ResetBranching.length_single,size,sub_self])
    rw [mulVec_sub,sub_eq_zero] at kill
    unfold x y
    rw [WedgeRigidity.ab_iter_single,WedgeRigidity.ab_iter_single,kill]
  have same : (x.map ℓ).sum = (y.map ℓ).sum := by
    change Subst.len ℓ x = Subst.len ℓ y
    unfold x y; rw [σ.len_iter len,σ.len_iter len,size]
  have hit {i j : ℕ} (hi : i < x.length) (hj : j < y.length)
      (u : Subst.pos ℓ y j < Subst.pos ℓ x i + ℓ x[i])
      (v : Subst.pos ℓ x i < Subst.pos ℓ y j + ℓ y[j]) :
      x[i] = o.1 ∧ y[j] = o.2.1 := by
    have meet : IsOverlap ℓ (x[i],y[j],β^n * o.2.2 + Subst.pos ℓ y j - Subst.pos ℓ x i) := by
      simp only [IsOverlap,zero,mul_zero,zero_add]
      constructor <;> linarith
    have pair := (mem _).mp (σ.descendant len hb (↑T) tr.closed (fun _ => 0) 0
      (by simp) o ho n i j hi hj meet).1
    exact ⟨congrArg Prod.fst pair,congrArg (fun z : Overlap n => z.2.1) pair⟩
  have xpos : 0 < (x.map ℓ).sum := by
    change 0 < Subst.len ℓ (σ.iter n o.1)
    rw [σ.len_iter len]
    exact mul_pos (pow_pos hb n) (len.1 _)
  obtain ⟨i,hi,ix,ix'⟩ := TileStates.exists_cover x le_rfl xpos
  obtain ⟨j,hj,jy,jy'⟩ := TileStates.exists_cover y le_rfl (xpos.trans_eq same)
  have hy : o.2.1 ∈ y := (hit hi hj (jy.trans_lt ix') (ix.trans_lt jy')).2 ▸ List.getElem_mem hj
  have cnt := congrFun bal o.2.1
  simp only [ab] at cnt
  have hx : o.2.1 ∈ x := List.count_pos_iff.mp (by
    have h := List.count_pos_iff.mpr hy
    exact_mod_cast (show (0:ℤ) < (x.count o.2.1 : ℤ) by rw [cnt];exact_mod_cast h))
  obtain ⟨k,hk,letter⟩ := List.getElem_of_mem hx
  have inside := (lt_add_of_pos_right (Subst.pos ℓ x k) (len.1 x[k])).trans_le
    (TileStates.pos_lt_sum len.1 x hk)
  obtain ⟨u,hu,firstU,lastU⟩ := TileStates.exists_cover y
    (Subst.pos_nonneg ℓ len.1 x k) (inside.trans_eq same)
  exact ne ((hit hk hu (firstU.trans_lt (lt_add_of_pos_right _ (len.1 _))) lastU).1.symm.trans letter)

/-- With dying ghosts, no diagonal entry of the survival matrix can
retain an entire row at a single unmatched vertex. -/
theorem no_full_diagonal (len : σ.LengthVec β ℓ) (expands : 1 < β)
    (nil : GhostsDie σ ℓ) (fin : {o : Overlap n | σ.RealOverlap β ℓ o}.Finite) :
    let _ := nodeFintype fin
    let _ := Classical.decEq (Node σ β ℓ)
    let C := packet expands.le fin len
    ∀ i : C.NC, C.neutralSurvival i i < 1 := by
  let _ := nodeFintype fin
  let _ := Classical.decEq (Node σ β ℓ)
  let C := packet expands.le fin len
  intro _ _ _ i
  let row := survivalMatrix C.system.beta C.mass (fun x y => (C.countMatrix x y : ℝ)) i.val
  have full : ∑ j, row j = 1 := C.full_normalized_row i.val
  by_contra! bound
  have unit : 1 ≤ row i.val := bound
  have noOther (j : Node σ β ℓ) (pos : 0 < row j) : j = i.val := by
    by_contra diff
    have small := Finset.single_le_sum (f := row)
      (fun k _ => C.full_entry_nonnegative i.val k)
      (Finset.mem_erase.mpr ⟨diff,Finset.mem_univ j⟩)
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i.val)] at full
    exact (lt_add_of_pos_left _ (pos.trans_le small)).not_ge (full.le.trans unit)
  have nc : ¬ coincident i.val.val := by
    intro coin
    have hit := (coincidence_iff expands.le fin len i.val).mpr coin
    exact Bool.false_ne_true (i.property.symm.trans hit)
  refine no_singleton len expands nil i.val.val (real_overlap i.val.property) nc ?_
  intro c step
  obtain ⟨e,he,eq⟩ := mem_of_child step
  have same := noOther (C.target i.val e.1)
    (C.full_entry_positive_of_child _ _ ⟨e,he,rfl⟩)
  apply place_injective
  exact eq.symm.trans ((C.child_normalises i.val e he).trans (congrArg C.state same))

/-- A nonempty native packet cannot have the zero Hamiltonian. The
first positive eigenvalue exists even when its ground energy is zero. -/
theorem native_excitation (len : σ.LengthVec β ℓ) (expands : 1 < β)
    (nil : GhostsDie σ ℓ) (fin : {o : Overlap n | σ.RealOverlap β ℓ o}.Finite) :
    let _ := nodeFintype fin
    let _ := Classical.decEq (Node σ β ℓ)
    let C := packet expands.le fin len
    ∀ [Nonempty C.NC], ∃ E : ℝ, 0 < E ∧ E ∈ spectrum ℝ C.neutralH ∧
      ∀ x : ℝ, x ∈ spectrum ℝ C.neutralH → 0 < x → E ≤ x := by
  let _ := nodeFintype fin
  let _ := Classical.decEq (Node σ β ℓ)
  let C := packet expands.le fin len
  intro _ _ _ inst
  apply C.first_excitation
  intro zero
  have gram : (1-C.neutralSurvival)ᴴ * (1-C.neutralSurvival) = 0 := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    exact zero
  have same := sub_eq_zero.mp (Matrix.conjTranspose_mul_self_eq_zero.mp gram)
  obtain ⟨i⟩ := inst
  have lt := no_full_diagonal len expands nil fin i
  change C.neutralSurvival i i < 1 at lt
  rw [← same,Matrix.one_apply_eq] at lt
  exact (lt_irrefl _ lt)

/-- One packet for both outcomes. Non-emptiness is needed only by the
ground eigenvalue and velocity normalization. -/
theorem packet_alternative (len : σ.LengthVec β ℓ) (expands : 1 < β)
    (fin : {o : Overlap n | σ.RealOverlap β ℓ o}.Finite) :
    let _ := nodeFintype fin
    let _ := Classical.decEq (Node σ β ℓ)
    let C := packet expands.le fin len
    (TrapFree σ β ℓ ∧ (∀ i : C.NC, C.ReachesCoincidence i) ∧
      (∃ K : ℕ, 0 < K ∧ ∀ o, σ.RealOverlap β ℓ o →
        ∃ c ∈ wordIter (σ.trapSub β ℓ) K o, coincident c) ∧
      C.neutralH.PosDef ∧ C.ncCountMatrix.charpoly.eval β ≠ 0 ∧
      SourceMassBudget.verdict C.ncKernel = 0 ∧
      Tendsto (SourceMassBudget.surviving C.ncKernel) atTop (𝓝 0) ∧
      (∀ [Nonempty C.NC], 0 < C.neutralGroundEnergy ∧ (0 < massGap C ↔ velocity C ≠ 0)) ∧
      (σ.mat.IsPrimitive → ∀ (μ : Measure (PhysicalTiling σ.img ℓ)) [IsProbabilityMeasure μ]
        (preserving : ∀ t, MeasurePreserving ((physicalFlow σ.img ℓ).act t) μ μ),
        PureDiscreteSpectra (flowProfile (physicalFlow σ.img ℓ) μ preserving))) ∨
    (Saturated σ β ℓ ∧ TiledReturn σ β ℓ ∧
      (IsPisotPoly σ.mat.charpoly β → HasCarrier ℓ ∧ ∃ ψ G, Charged σ ℓ ψ G) ∧
      C.HasClosedNCClass ∧ C.ncCountMatrix.charpoly.eval β = 0 ∧
      SourceMassBudget.verdict C.ncKernel = 1 ∧ (∀ m, SourceMassBudget.surviving C.ncKernel m = 1) ∧
      ∃ _ : Nonempty C.NC, C.neutralGroundEnergy = 0 ∧ massGap C = 0 ∧
        ∃ v : C.NC → ℝ, v ≠ 0 ∧ C.neutralSurvival *ᵥ v = v ∧ C.neutralH *ᵥ v = 0) := by
  let _ := nodeFintype fin
  let _ := Classical.decEq (Node σ β ℓ)
  let C := packet expands.le fin len
  by_cases free : TrapFree σ β ℓ
  · have paths : ∀ i : C.NC, C.ReachesCoincidence i := access expands.le fin len free
    have char := (packet_charpoly_test C).mpr paths
    exact Or.inl ⟨free,paths,uniform_coincidence (zero_lt_one.trans expands) len fin free,
      C.neutral_posDef_iff_charpoly_nonzero.mpr char,char,PisotAbsorption.verdict_zero C paths,
      PisotAbsorption.surviving_tendsto_zero C paths,fun {_} =>
        ⟨C.neutral_ground_positive_iff_access.mpr paths,massGap_pos_iff C paths⟩,
      fun prim => (Resolution.tiling_pure_point prim len fin free).2⟩
  · have full := (saturated_iff len (zero_lt_one.trans expands) fin).mpr free
    obtain ⟨tile,carrier⟩ := saturation_outputs len expands fin full
    have cl : C.HasClosedNCClass := C.closed_nc_iff_not_all_reach.mpr
      (fun paths => free ((packet_access_iff expands.le fin len).mp paths))
    obtain ⟨_,verdict,survive⟩ := C.closed_budget cl
    have live : Nonempty C.NC := by
      obtain ⟨_,⟨i,_⟩,_⟩ := cl
      exact ⟨i⟩
    have zero := C.neutral_zero_iff_closed.mpr cl
    exact Or.inr ⟨full,tile,carrier,cl,C.neutral_zero_iff_root.mp zero,verdict,survive,live,
      zero,C.native_mass_zero_iff.mpr (Or.inl cl),C.neutral_zero_iff_mode.mp zero⟩

/-- The packet test in native units, from the original incidence polynomial.
Zero speed is accounted for separately from a vanishing ground energy.
The positive excitation is computed on the full matrix. -/
theorem pisot_mass_test (pisot : IsPisotPoly σ.mat.charpoly β) (len : σ.LengthVec β ℓ) :
    let fin := realized_finite pisot len
    let _ := nodeFintype fin
    let _ := Classical.decEq (Node σ β ℓ)
    let C := packet pisot.2.1.le fin len
    ∃ (k : ℕ) (q : ℤ[X]), σ.mat.charpoly = X^k * q ∧ q.coeff 0 ≠ 0 ∧ IsPisotPoly q β ∧
      (Saturated σ β ℓ ↔ q ∣ (countsZ C).charpoly) ∧
      (q ∣ (countsZ C).charpoly → TiledReturn σ β ℓ ∧ HasCarrier ℓ ∧ ∃ ψ G, Charged σ ℓ ψ G) ∧
      (∀ [Nonempty (↥C.escaping)], 0 < C.escapingEnergy) ∧
      ∀ [Nonempty C.NC],
        (C.neutralGroundEnergy = 0 ↔ q ∣ (countsZ C).charpoly) ∧
        (0 < massGap C ↔ velocity C ≠ 0 ∧ ∃ p : ℕ, p.Prime ∧
          ¬ q.map (Int.castRingHom (ZMod p)) ∣ (countsZ C).charpoly.map (Int.castRingHom (ZMod p))) ∧
        ∃ E : ℝ, 0 < E ∧ E ∈ spectrum ℝ C.neutralH ∧
          ∀ x : ℝ, x ∈ spectrum ℝ C.neutralH → 0 < x → E ≤ x := by
  intro fin
  let _ := nodeFintype fin
  let _ := Classical.decEq (Node σ β ℓ)
  let C := packet pisot.2.1.le fin len
  obtain ⟨k,q,fac,nz,hq,div,prime⟩ := all_orders_test pisot len
  refine ⟨k,q,fac,nz,hq,div,?_,fun {_} => C.escapingEnergy_pos,fun {_} => ?_⟩
  · intro h
    obtain ⟨tile,carrier⟩ := saturation_outputs len pisot.2.1 fin (div.mpr h)
    exact ⟨tile,carrier pisot⟩
  · refine ⟨(zero_iff_saturated len pisot.2.1 fin).trans div,?_,
      native_excitation len pisot.2.1 (ghostsDie_of_pisot pisot len) fin⟩
    refine (full_mass_criterion len pisot.2.1 fin).2.trans ?_
    rw [← prime,saturated_iff len (zero_lt_one.trans pisot.2.1) fin,not_not,and_comm]

open SupportGeometry WedgeRigidity TileChains

/-- The ATG detector reads the actual closed chain. Its nonzero output
is equivalent to full critical tilings somewhere on that chain. -/
theorem detector_and_tilings {d : ℕ} {σ : Subst (d+1+1)} {ℓ : Fin (d+1+1) → ℝ}
    (pisot : IsPisotPoly σ.mat.charpoly β) (len : σ.LengthVec β ℓ)
    (P : SplitData σ) {q : ℤ[X]} (fac : σ.mat.charpoly = X*q) (nz : q.coeff 0 ≠ 0)
    (sat : Saturated σ β ℓ) :
    ∃ D : AllPTrapData σ β ℓ P q,
      (∃ k Q, Tiled σ β ℓ D.Z_trap k Q) ∧
      ∀ Z, bd Z = 0 → (trapRow D Z ≠ 0 ↔ ∃ k Q, Tiled σ β ℓ Z k Q) := by
  have no := (saturated_iff len (zero_lt_one.trans pisot.2.1) (realized_finite pisot len)).mp sat
  unfold TrapFree at no
  push Not at no
  obtain ⟨T,tr,o,ho,real⟩ := no
  obtain ⟨D⟩ := exists_all_p_trap_data (by omega : 1 ≤ d+1) pisot len P fac nz tr o ho real
  refine ⟨D,(non_slow_iff_tiled len pisot.2.1 D.Z_trap_bd).mp D.Z_trap_notSlow,?_⟩
  intro Z closed
  exact (not_congr (slow_iff_trapRow_eq_zero pisot len P fac nz D Z closed)).symm.trans
    (non_slow_iff_tiled len pisot.2.1 closed)

end PisotSpec.ATGConclusions
