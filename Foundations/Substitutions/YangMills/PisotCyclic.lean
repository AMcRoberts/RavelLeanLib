import Foundations.Substitutions.YangMills.PisotOperators

/-! Dense realizations of the ordered responses on the native mass shells.
The centered subspace is identified with a dense linear subspace of the
vacuum complement. Physical scalar products are taken in the original law. -/

namespace Foundations.Substitutions.YangMills.Spectral
open MeasureTheory Set Evolution Evolution.LorentzChart Evolution.CausalSectors
open Model Model.PisotMassGap
open scoped InnerProductSpace ENNReal Classical Cardinal
noncomputable section

variable {L V : Type} [DecidableEq L] [Fintype V] [DecidableEq V]
    (C : CompletePacket L V ℝ) [Nonempty C.NC] (hp : 0 < massGap C)

include hp in
theorem shell_sigmaFinite : SigmaFinite (law C) := by
  have inj : Function.Injective (shell C) := by
    intro a b h
    apply Prod.ext
    · apply Subtype.ext
      have eq := congrArg square h
      rw [shell_square,shell_square] at eq
      exact (pow_left_inj₀ (hp.le.trans (phase_lower C a.1))
        (hp.le.trans (phase_lower C b.1)) (by decide : (2:ℕ) ≠ 0)).mp eq
    · exact (shell_space C a).symm.trans ((congrArg space h).trans (shell_space C b))
  have := ((shell_cont C).measurable.measurableEmbedding inj).sigmaFinite_map
    (μ := (phaseMeasure C).prod (volume : Measure Spatial))
  unfold law
  infer_instance

variable {n : ℕ} {ι : Type} (P : ι → Probe n) (F : FaceOracle.Field n)

def reading : cyclic P →ₗ[ℂ] ℂ := (LinearMap.proj F).comp (cyclic P).subtype

def removeReading : cyclic P →ₗ[ℂ] LinearMap.ker (reading P F) :=
  (LinearMap.id - (reading P F).smulRight (unitResponse P)).codRestrict _ (by
    intro v
    apply LinearMap.mem_ker.mpr
    change reading P F (v - reading P F v • unitResponse P) = 0
    rw [map_sub,map_smul,show reading P F (unitResponse P) = 1 from rfl,
      smul_eq_mul,mul_one,sub_self])

/-- A countably generated response space with infinitely many independent
centered readings admits a dense realization in this very shell law. -/
theorem dense_realization [Countable ι]
    (large : ℵ₀ ≤ Module.rank ℂ (LinearMap.ker (reading P F))) :
    ∃ R : Realization C P hp F, DenseRange R.encode := by
  let := shell_sigmaFinite C hp
  let _ : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by simp⟩
  obtain ⟨u,du⟩ := TopologicalSpace.exists_dense_seq (Physical C)
  let Ω := vacuum C hp
  have norm : ⟪Ω,Ω⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K,show ‖Ω‖ = 1 from vacuum_unit C hp,RCLike.ofReal_one,one_pow]
  let K := (ℂ ∙ Ω)ᗮ
  let z : ℕ → K := fun j => ⟨u j - ⟪Ω,u j⟫_ℂ • Ω,by
    apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
    rw [inner_sub_right,inner_smul_right,norm,mul_one,sub_self]⟩
  obtain ⟨w,hw⟩ := independent_packets C hp
  let T := Submodule.span ℂ (range z ∪ range w)
  have small : Module.rank ℂ (cyclic P) ≤ ℵ₀ :=
    (rank_span_le _).trans (countable_range _).le_aleph0
  have eq : Module.rank ℂ (LinearMap.ker (reading P F)) = Module.rank ℂ T := by
    apply le_antisymm
    · have h : LinearIndependent ℂ (fun j => (⟨w j,Submodule.subset_span
          (Or.inr (Set.mem_range_self j))⟩ : T)) := LinearIndependent.of_comp T.subtype hw
      exact ((reading P F).ker.rank_le.trans small).trans (Cardinal.mk_nat ▸ h.cardinal_le_rank)
    · exact ((rank_span_le _).trans ((countable_range z).union (countable_range w)).le_aleph0).trans large
  let _ : AddCommGroup ↥(reading P F).ker := Module.addCommMonoidToAddCommGroup ℂ
  let _ : AddCommGroup ↥T := Module.addCommMonoidToAddCommGroup ℂ
  let J := LinearEquiv.ofRankEq _ _ eq
  let e := reading P F
  let E := e.smulRight Ω + K.subtype.comp (T.subtype.comp (J.toLinearMap.comp (removeReading P F)))
  have eval (v : cyclic P) : ⟪Ω,E v⟫_ℂ = e v := by
    change ⟪Ω, e v • Ω + (J (removeReading P F v)).val.val⟫_ℂ = _
    rw [inner_add_right,inner_smul_right,norm,mul_one,
      Submodule.mem_orthogonal_singleton_iff_inner_right.mp (J (removeReading P F v)).val.property,add_zero]
  have inj : Function.Injective E := by
    intro a b h
    have val : e a = e b := by rw [← eval,← eval b,h]
    change e a • Ω + (J (removeReading P F a)).val.val =
      e b • Ω + (J (removeReading P F b)).val.val at h
    rw [val] at h
    have eq' := J.injective (Subtype.ext (Subtype.ext (add_left_cancel h)))
    have eq'' : a - e a • unitResponse P = b - e b • unitResponse P := congrArg Subtype.val eq'
    rw [val] at eq''
    exact sub_left_inj.mp eq''
  have init : E (unitResponse P) = Ω := by
    have z0 : removeReading P F (unitResponse P) = 0 := by
      apply Subtype.ext
      change unitResponse P - (1:ℂ) • unitResponse P = 0
      rw [one_smul,sub_self]
    change (1:ℂ) • Ω + K.subtype (T.subtype (J (removeReading P F (unitResponse P)))) = _
    rw [z0,map_zero,map_zero,map_zero,one_smul,add_zero]
  obtain ⟨D,hD⟩ := E.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj)
  refine ⟨⟨E,D,fun v => DFunLike.congr_fun hD v,init,eval⟩,?_⟩
  change Dense (range E)
  apply Dense.mono _ du
  rintro _ ⟨j,rfl⟩
  let t : T := ⟨z j,Submodule.subset_span (Or.inl (Set.mem_range_self j))⟩
  let v := J.symm t
  have ev : e v.val = 0 := v.property
  have same : removeReading P F v.val = v := by
    apply Subtype.ext
    change v.val - e v.val • unitResponse P = v.val
    rw [ev,zero_smul,sub_zero]
  refine ⟨v.val + ⟪Ω,u j⟫_ℂ • unitResponse P,?_⟩
  rw [map_add,map_smul,init]
  change e v.val • Ω + (J (removeReading P F v.val)).val.val + _ = _
  rw [ev,zero_smul,zero_add,same,show J v = t from J.apply_symm_apply t]
  exact sub_add_cancel _ _

end
end Foundations.Substitutions.YangMills.Spectral
#print axioms Foundations.Substitutions.YangMills.Spectral.dense_realization

namespace Foundations.Substitutions.YangMills.Spectral
open MeasureTheory Set Evolution Evolution.LorentzChart Evolution.CausalSectors
open Model Model.PisotMassGap
open scoped InnerProductSpace ENNReal Classical Cardinal
noncomputable section
variable {n : ℕ} {ι : Type} (P : ι → Probe n) (F : FaceOracle.Field n)

/-- The read of a single native face at the current cut, before any write. -/
def faceRead (C : FaceOracle.Cut n) (b : Fin n) : Probe n :=
  ⟨⟨fun _ => false, [], fun hits => if (hits b).isSome then 1 else 0⟩,C⟩

/-- Differences of actual one-insertion responses separate addresses.
The two preparations can depend on the address. -/
theorem response_rank (i : ι) (x : ℕ → Addr n) (A B : ℕ → FaceOracle.Field n)
    (sep : ∀ j k, (P i).weight ((P i).out (B j) (x k)) -
        (P i).weight ((P i).out (A j) (x k)) = if k = j then 1 else 0) :
    ℵ₀ ≤ Module.rank ℂ (LinearMap.ker (reading P F)) := by
  let w := fun j => removeReading P F (localAction P i (x j) (unitResponse P))
  have diff (j k : ℕ) : (w k).val.val (B j) - (w k).val.val (A j) =
      if k = j then 1 else 0 := by
    let f := response P [(i,x k)]
    change (f (B j) - f F * 1) - (f (A j) - f F * 1) = _
    rw [sub_sub_sub_cancel_right]
    change (P i).weight ((P i).out (B j) (x k)) * 1 - (P i).weight ((P i).out (A j) (x k)) * 1 = _
    rw [mul_one,mul_one,sep]
  let _ : AddCommGroup ↥(reading P F).ker := Module.addCommMonoidToAddCommGroup ℂ
  have li : LinearIndependent ℂ w := by
    apply linearIndependent_iff'.mpr
    intro s a h j hj
    let D := ((reading P (B j)) - (reading P (A j))).comp (reading P F).ker.subtype
    have eq := congrArg D h
    rw [map_sum,map_zero] at eq
    have d (k : ℕ) : D (w k) = if k = j then 1 else 0 := diff j k
    simpa only [map_smul,d,smul_eq_mul,mul_ite,mul_one,mul_zero,
      Finset.sum_ite_eq',if_pos hj] using eq
  exact Cardinal.mk_nat ▸ li.cardinal_le_rank

/-- At mutually spacelike addresses only the diagonal differences have
to be computed. Off-diagonal cancellation follows from oracle locality. -/
theorem independent_writes (i : ι) (x : ℕ → Addr n)
    (sp : ∀ j k, j ≠ k → ¬ FaceOracle.prior (x j) (x k))
    (sensitive : ∀ j, ∃ A B : FaceOracle.Field n,
      (∀ z, z ≠ x j → A z = B z) ∧
      (P i).weight ((P i).out B (x j)) - (P i).weight ((P i).out A (x j)) = 1) :
    ℵ₀ ≤ Module.rank ℂ (LinearMap.ker (reading P F)) := by
  choose A B agree active using sensitive
  apply response_rank P F i x A B
  intro j k
  by_cases eq : k = j
  · subst k; rw [if_pos rfl,active]
  have e : (P i).out (B j) (x k) = (P i).out (A j) (x k) := by
    apply FaceOracle.Cut.read_local
    exact fun z hz => (agree j z (fun same => sp j k (Ne.symm eq) (same ▸ hz))).symm
  rw [e,sub_self,if_neg eq]

theorem face_rank (C : FaceOracle.Cut n) (b : Fin n) (i : ι) (hi : P i = faceRead C b) :
    ℵ₀ ≤ Module.rank ℂ (LinearMap.ker (reading P F)) := by
  let x : ℕ → Addr n := fun j _ => (j : ℤ)
  have ix : Function.Injective x := fun j k h => Int.ofNat_inj.mp (congrFun h b)
  let A : FaceOracle.Field n := fun _ _ => none
  let B : ℕ → FaceOracle.Field n := fun j y _ =>
    if y = x j then some ⟨y,b,[]⟩ else none
  apply response_rank P F i x (fun _ => A) B
  intro j k
  rw [hi]
  change (if ((B j) (x k) b).isSome then (1:ℂ) else 0) -
    (if (none : Option (FaceOracle.Hit n)).isSome then (1:ℂ) else 0) = _
  by_cases e : k = j
  · subst k; simp [B]
  · simp [B,ix.ne e,e]

/-- Read the path length after actually entering the first child of the
given directive. Its weight changes upon revisiting an updated tile. -/
def pathInsertion (s : FaceOracle.Rule n) (b : Fin n) : Insertion n :=
  ⟨fun _ => true,[s],fun hits => ((hits b).map (fun h => (h.path.length : ℂ))).getD 0⟩

theorem path_rank (cut : FaceOracle.Cut n) (s : FaceOracle.Rule n) (b a : Fin n)
    (w : List (Fin n)) (hs : s b = a :: w)
    (i : ι) (hi : P i = (pathInsertion s b).atCut cut) :
    ℵ₀ ≤ Module.rank ℂ (LinearMap.ker (reading P F)) := by
  let x : ℕ → Addr n := fun j _ => (j : ℤ)
  have ix : Function.Injective x := fun j k h => Int.ofNat_inj.mp (congrFun h b)
  let A : FaceOracle.Field n := fun _ _ => none
  let B : ℕ → FaceOracle.Field n := fun j y _ =>
    if y = x j then some ⟨y,a,[]⟩ else none
  refine response_rank P F i x (fun _ => A) B ?_
  intro j k
  have read (G : FaceOracle.Field n) :
      (P i).out G (x k) b = (G (x k) a).map (FaceOracle.Hit.enter 0) := by
    rw [hi]
    change FaceOracle.seek ⟨cut.col, fun _ => G⟩ (fun _ => true) (x k) 0 (s b) = _
    rw [hs,FaceOracle.seek]
    rfl
  have weight (G : FaceOracle.Field n) : (P i).weight ((P i).out G (x k)) =
      (((G (x k) a).map (FaceOracle.Hit.enter 0)).map (fun h => (h.path.length : ℂ))).getD 0 := by
    rw [← read,hi]
    rfl
  rw [weight,weight]
  by_cases e : k = j
  · subst k; simp [A,B,FaceOracle.Hit.enter]
  · simp [A,B,ix.ne e,e]

end
end Foundations.Substitutions.YangMills.Spectral
#print axioms Foundations.Substitutions.YangMills.Spectral.face_rank

#print axioms Foundations.Substitutions.YangMills.Spectral.path_rank
