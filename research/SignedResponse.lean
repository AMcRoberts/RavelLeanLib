import research.RealResponse

namespace Foundations.NumberTheory.AbelianSurfaces.ATG.Phase
open Scalar Scalar.Places NumberField Matrix RamanujanBound.Statement MeasureTheory
open PointCounts.GlobalGLn PointCounts.GlobalGLn.Challenge LocalHecke
open scoped Classical NumberField.AdeleRing Matrix.Norms.Elementwise
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 180000
variable {n : ℕ}

def inf : 𝔸[ℚ] →+* ℝ :=
  Cusp.ratInfRingEquiv.toRingHom.comp (RingHom.fst _ _)
def arch (n : ℕ) : GL (Fin n) 𝔸[ℚ] →* GL (Fin n) ℝ := GeneralLinearGroup.map inf
def response (g : GL (Fin n) 𝔸[ℚ]) :=
  realWave (arch n g).val * finiteWave (finite n g)

theorem response_one : response (1 : GL (Fin n) 𝔸[ℚ]) = 1 := by
  rw [response,map_one,map_one,Units.val_one,real_one,finite_one,one_mul]

theorem response_cont : Continuous (response (n := n)) := by
  have m : Continuous (fun g : GL (Fin n) 𝔸[ℚ] => (arch n g).val) := by
    apply continuous_matrix
    intro i j
    have e : Continuous (fun g : GL (Fin n) 𝔸[ℚ] => g.val i j) :=
      Units.continuous_val.matrix_elem i j
    have r : Continuous (fun z : 𝔸[ℚ] => inf z) :=
      Cusp.ratInfRingEquiv_continuous.comp continuous_fst
    exact r.comp e
  exact (real_cont.comp m).mul finite_cont

theorem response_bound (g : GL (Fin n) 𝔸[ℚ]) : ‖response g‖ ≤ 1 := by
  rw [response,norm_mul,norm_wave,finiteWave]
  split
  · rename_i hit
    have e : ‖phase (0,traceU hit.choose.val.val)‖ = 1 := wave_norm _
    rw [e,mul_one]
    exact min_le_left _ _
  rw [norm_zero,mul_zero]
  exact zero_le_one

theorem unip_map {R S : Type} [CommRing R] [CommRing S] (r : R →+* S) (k : ℕ)
    (x : Fin n → Fin n → R) :
    GeneralLinearGroup.map r (unipotent k x) = unipotent k (fun i j => r (x i j)) := by
  apply Units.ext
  apply Matrix.ext; intro i j
  change r ((unipotent k x).val i j) = _
  simp only [unipotent,Matrix.add_apply,map_add,Matrix.one_apply,Matrix.of_apply,apply_ite r,
    map_one,map_zero]

theorem response_shift (g : GL (Fin n) 𝔸[ℚ]) (k : ℕ) (lo : 0 < k) (hi : k < n)
    (x : Fin n → Fin n → 𝔸[ℚ]) :
    let j : Edge n := ⟨⟨k,hi⟩,lo⟩
    response (unipotent k x * g) = phase (x (prev j) j.val) * response g := by
  intro j
  let r := RingHom.snd (InfiniteAdeleRing ℚ) 𝔸ᶠ[ℚ]
  let u := unipotent k (fun i l => inf (x i l))
  let v := unipotent k (fun i l => r (x i l))
  have ea : arch n (unipotent k x) = u := unip_map inf k x
  have ef : finite n (unipotent k x) = v := unip_map r k x
  rw [response,response,map_mul,map_mul,ea,ef,Units.val_mul,real_left _ _ (unip_mem k _).1,
      finite_left (⟨v,unip_mem k _⟩ : U n 𝔸ᶠ[ℚ])]
  have split (z : 𝔸[ℚ]) : phase z = wave (inf z) * phase (0,z.2) := by
    apply Eq.trans _ (phase_add (z.1,0) (0,z.2) |>.trans ?_)
    · exact congrArg phase (Prod.ext (add_zero _).symm (zero_add _).symm)
    · rw [at_offset (z.1,0) 0 (by rw [map_zero,sub_zero]; exact zero_mem _),Rat.cast_zero,sub_zero]
      rfl
  rw [split, mul_mul_mul_comm]
  dsimp only [u,v]
  rw [trace_unip k lo hi,trace_unip k lo hi]
  rfl

theorem response_cuspidal : IsCuspidal (response (n := n)) := by
  intro meas borel μ haar k lo hi g
  let j : Edge n := ⟨⟨k,hi⟩,lo⟩
  let Y := Fin n → Fin n → AdeleClass ℚ
  let F (x : Y) := response (unipotent k (fun i l => (x i l).out) * g)
  let step : Y := fun _ _ => QuotientAddGroup.mk half
  have eval (x : Y) : F x = χ (x (prev j) j.val) * response g :=
    response_shift g k lo hi (fun i l => (x i l).out)
  have sign (x : Y) : F (step+x) = -F x := by
    rw [eval,eval,Pi.add_apply,Pi.add_apply]
    exact (congrArg (fun c => c * response g) (shift (x (prev j) j.val))).trans (neg_mul _ _)
  have eq := integral_add_left_eq_self F step (μ := μ)
  simp_rw [sign] at eq
  rw [integral_neg] at eq
  have h := congrArg (fun y : ℂ => y + ∫ x, F x ∂μ) eq
  rw [neg_add_cancel,← two_mul] at h
  exact (mul_eq_zero.mp h.symm).resolve_left two_ne_zero

theorem unramified (w : LocalHecke.Prime) :
    IsUnramified w (response (n := n)) := by
  intro k hk g
  rw [compact_eq] at hk
  have realId : arch n (matrixAt w k) = 1 := by
    apply Units.ext
    apply Matrix.ext; intro i j
    change inf ((1 : Mat n 𝔸[ℚ]) i j + adeleAt w ((k.val-1) i j)) = _
    have zero (z : LocalField w) : inf (adeleAt w z) = 0 :=
      Cusp.ratInfRingEquiv.map_zero
    rw [map_add,zero,add_zero,Units.val_one,Matrix.one_apply,Matrix.one_apply]
    split <;> simp
  rw [response,response,map_mul,realId,mul_one,map_mul,matrix_at,
    finite_right _ _ ((embedGLAt_mem_integralLevelGL _ _ _).mpr hk)]

#print axioms response_cuspidal
#print axioms response_cont
#print axioms unramified
end
end Foundations.NumberTheory.AbelianSurfaces.ATG.Phase
