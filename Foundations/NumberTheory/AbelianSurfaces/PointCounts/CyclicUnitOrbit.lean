import Foundations.NumberTheory.AbelianSurfaces.PointCounts.CyclicCoordinates

namespace Foundations.NumberTheory.AbelianSurfaces.CyclicCut
open LocalHecke Matrix PointCounts.GlobalGLn PointCounts.GLOrbitTransport
open PointCounts.GlobalGLn.Challenge ATG ATG.Phase Scalar.Places
open NumberField RamanujanBound.Statement
open scoped Classical NumberField.AdeleRing
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
variable (w : LocalHecke.Prime) {n : ℕ} [NeZero n]
local notation "O" => LocalInt w
local notation "K" => LocalField w
local notation "π" => localPiInt w
local notation "G" => GL (Fin n) 𝔸[ℚ]

def unitAt (n : ℕ) : Oˣ →* LocalGL w n :=
  (GeneralLinearGroup.map (algebraMap O K)).comp (GeneralLinearGroup.scalar (Fin n))

def placeUnit (n : ℕ) : Oˣ →* GL (Fin n) 𝔸[ℚ] :=
  (matrixAt w).comp (unitAt w n)

omit [NeZero n] in
theorem unitAt_mem (u : Oˣ) : unitAt w n u ∈ glK w n := by
  rw [← compact_eq]
  exact ⟨GeneralLinearGroup.scalar (Fin n) u,rfl⟩

theorem scalar_sign (hn : 1 < n) (d : O) :
    sign w (Matrix.scalar (Fin n) d) = 1 := by
  have h : pairing w (Matrix.scalar (Fin n) d) = 0 := by
    unfold pairing
    rw [Matrix.trace]
    apply Finset.sum_eq_zero
    intro i _
    change (shift (n:=n) π * Matrix.diagonal (fun _ : Fin n => d)) i i = 0
    rw [Matrix.mul_diagonal,shift,Matrix.of_apply]
    split
    · rename_i h
      rw [if_neg (show i ≠ last n from by unfold last; intro e; have := congrArg Fin.val e; dsimp at this; omega),zero_mul]
    · rename_i h
      rw [if_neg (show i ≠ previous i from by unfold previous; intro e; have := congrArg Fin.val e; dsimp at this; omega),zero_mul]
  rw [sign,h,map_zero,zero_div,PointCounts.CuspidalSurvival.localPhase,map_zero]
  exact ATG.Phase.integral_phase _ (zero_mem _)

omit [NeZero n] in
theorem scalar_entry (u : Oˣ) (d : O) (h : u.val = 1 + π^2 * d) :
    (unitAt w n u).val = liftMat w (1 + π^2 • Matrix.scalar (Fin n) d) := by
  change liftMat w (Matrix.scalar (Fin n) u.val) = _
  rw [h,map_add,map_one]
  congr 1
  apply congrArg
  ext i j
  simp only [Matrix.scalar_apply,Matrix.diagonal_apply,Matrix.smul_apply,smul_eq_mul]
  split <;> simp

theorem scalar_fixed (hn : 1 < n) (u : Oˣ) (d : O) (h : u.val = 1 + π^2 * d) (g : G) :
    form w (g * placeUnit w n u) = form w g := by
  have law := form_right w g ⟨_,unitAt_mem w u⟩ _ (scalar_entry w u d h)
  rw [scalar_sign w hn,mul_one] at law
  exact law

def translated (n : ℕ) [NeZero n] (u : Oˣ) : space n :=
  transport (placeUnit w n u) (seed w)

theorem same_coset (hn : 1 < n) (u v : Oˣ) (h : π^2 ∣ u.val - v.val) :
    translated w n u = translated w n v := by
  obtain ⟨c,hc⟩ := h
  have rel : (v⁻¹*u).val = 1 + π^2 * (v.inv*c) := by
    change v.inv * u.val = _
    rw [show u.val = v.val + π^2 * c by rw [← hc,add_comm,sub_add_cancel],
      mul_add,v.inv_val,mul_left_comm]
  apply Subtype.ext
  funext g
  have e := scalar_fixed w hn _ _ rel (g * placeUnit w n v)
  rw [map_mul,map_inv,mul_assoc g,← mul_assoc (placeUnit w n v),
    mul_inv_cancel,one_mul] at e
  exact e

theorem unit_code (u : Oˣ) : ∃ b : ResField w × ResField w,
    π^2 ∣ u.val - (resLift w b.1 + resLift w b.2 * π) := by
  obtain ⟨s,t,h⟩ := exists_resLift2_mod w u.val
  refine ⟨(s,t),⟨_,h⟩,?_⟩
  apply Subtype.ext
  change (u.val.val - ((resLift w s).val + (resLift w t).val * (localPi w).val)) =
    (localPi w).val ^ 2 * ((_ - _) * (localPi w)⁻¹.val ^ 2)
  rw [Units.val_inv_eq_inv_val,inv_pow,mul_left_comm,mul_inv_cancel₀
    (pow_ne_zero 2 (localPi w).ne_zero),mul_one]

theorem finite_orbit (hn : 1 < n) : (Set.range (translated w n)).Finite := by
  choose code h using unit_code w
  let f : Set.range (translated w n) → ResField w × ResField w :=
    fun x => code x.property.choose
  apply Set.finite_coe_iff.mp
  apply Finite.of_injective f
  intro x y eq
  let u := x.property.choose
  let v := y.property.choose
  have he : code u = code v := eq
  have hu := h u
  rw [he] at hu
  have hd := dvd_sub hu (h v)
  rw [sub_sub_sub_cancel_right] at hd
  exact Subtype.ext (x.property.choose_spec.symm.trans ((same_coset w hn u v hd).trans y.property.choose_spec))


theorem unit_detect (hn : 1 < n) (u : Oˣ) (nz : (translated w n u).val 1 ≠ 0) :
    translated w n u = seed w := by
  have h : fits (1 : GL (Fin n) ℝ) 1 := by
    unfold fits
    rw [map_one,map_one,one_mul]
    exact ⟨(integralLevelGL n).one_mem,(patch n).one_large⟩
  have clear : ratFinite n 1 * finite n (matrixAt w (unitAt w n u)) ∈ integralLevelGL n := by
    rw [map_one,one_mul,matrix_at]
    exact (embedIntegralGL n w ⟨_,unitAt_mem w u⟩).property
  have nearU : near w (unitAt w n u) := by
    by_contra miss
    apply nz
    change form w (1 * matrixAt w (unitAt w n u)) = 0
    rw [one_mul,form,glAdelicExtend_eq_of_clear (chart_left w) clear,
      arch_one,map_one,one_mul,chart_at w _ _ h,localValue]
    dsimp only
    rw [map_one (ratFinite n),one_mul,one_mul,matrix_at,projGLAt_embedGLAt_same,
        coeff,dif_neg miss,mul_zero]
  obtain ⟨Y,eq⟩ := nearU
  have mat : Matrix.scalar (Fin n) u.val = 1 + π^2 • Y := lift_inj w eq
  have entry := congrFun (congrFun mat 0) 0
  simp only [Matrix.scalar_apply,Matrix.diagonal_apply_eq,Matrix.add_apply,
    Matrix.one_apply_eq,Matrix.smul_apply,smul_eq_mul] at entry
  exact Subtype.ext (funext (scalar_fixed w hn u _ entry))

abbrev UnitOrbit (n : ℕ) [NeZero n] := Set.range (translated w n)

def actUnit (u : Oˣ) (x : ↥(UnitOrbit w n)) : ↥(UnitOrbit w n) := by
  refine ⟨transport (placeUnit w n u) x.val,?_⟩
  obtain ⟨v,hv⟩ := x.property
  refine ⟨u*v,?_⟩
  rw [← hv]
  apply Subtype.ext
  funext g
  change form w (g * placeUnit w n (u*v)) = form w (g * placeUnit w n u * placeUnit w n v)
  rw [map_mul,mul_assoc]

def permuteUnit (n : ℕ) [NeZero n] (u : Oˣ) : Equiv.Perm ↥(UnitOrbit w n) where
  toFun := actUnit w u
  invFun := actUnit w u⁻¹
  left_inv x := by
    apply Subtype.ext
    apply Subtype.ext
    funext g
    change x.val.val (g * placeUnit w n u⁻¹ * placeUnit w n u) = x.val.val g
    rw [map_inv,inv_mul_cancel_right]
  right_inv x := by
    apply Subtype.ext
    apply Subtype.ext
    funext g
    change x.val.val (g * placeUnit w n u * placeUnit w n u⁻¹) = x.val.val g
    rw [map_inv,mul_inv_cancel_right]

def packet (hn : 1 < n) : space n :=
  let _ := (finite_orbit w hn).fintype
  ∑ x : ↥(UnitOrbit w n), x.val

theorem packet_fixed (hn : 1 < n) (u : Oˣ) (g : G) :
    (packet w hn).val (g * placeUnit w n u) = (packet w hn).val g := by
  let _ := (finite_orbit w hn).fintype
  have h : transport (placeUnit w n u) (packet w hn) = packet w hn := by
    unfold packet
    rw [map_sum]
    exact Equiv.sum_comp (permuteUnit w n u) (fun x => x.val)
  exact congrFun (congrArg Subtype.val h) g

theorem packet_one (hn : 1 < n) : (packet w hn).val 1 = 1 := by
  let _ := (finite_orbit w hn).fintype
  have start : seed (n:=n) w ∈ UnitOrbit w n := by
    refine ⟨1,?_⟩
    apply Subtype.ext
    funext g
    change form w (g * placeUnit w n 1) = form w g
    rw [map_one,mul_one]
  let a : ↥(UnitOrbit w n) := ⟨_,start⟩
  unfold packet
  simp only [Submodule.coe_sum,Finset.sum_apply]
  rw [Finset.sum_eq_single a]
  · exact form_one w
  · intro x _ ne
    by_contra live
    obtain ⟨u,hu⟩ := x.property
    exact ne (Subtype.ext (hu.symm.trans (unit_detect w hn u (hu.symm ▸ live))))
  simp

theorem packet_quiet (hn : 1 < n) (k : G) (hk : Quiet w k) (g : G) :
    (packet w hn).val (g*k) = (packet w hn).val g := by
  let _ := (finite_orbit w hn).fintype
  unfold packet
  simp only [Submodule.coe_sum,Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro x _
  obtain ⟨u,hu⟩ := x.property
  rw [← hu]
  change form w (g*k*matrixAt w (unitAt w n u)) = form w (g*matrixAt w (unitAt w n u))
  rw [mul_assoc,← commute_at w k hk.2.2,← mul_assoc,seed_fixed w k hk]

theorem packet_integral (hn : 1 < n) (k : G) (ha : arch n k = 1)
    (hf : finite n k ∈ integralLevelGL n) (u : Oˣ) (hu : pr w k = unitAt w n u) (g : G) :
    (packet w hn).val (g*k) = (packet w hn).val g := by
  let b := placeUnit w n u
  have good : Quiet w (k*b⁻¹) := by
    refine ⟨?_,?_,?_⟩
    · change arch n (k * (matrixAt w (unitAt w n u))⁻¹) = 1
      rw [map_mul,map_inv,arch_one,ha,inv_one,one_mul]
    · change finite n (k * (matrixAt w (unitAt w n u))⁻¹) ∈ _
      rw [map_mul,map_inv,matrix_at]
      exact (integralLevelGL n).mul_mem hf ((integralLevelGL n).inv_mem
        (embedIntegralGL n w ⟨_,unitAt_mem w u⟩).property)
    · change projGLAt n w (finite n (k * (matrixAt w (unitAt w n u))⁻¹)) = 1
      rw [map_mul (finite n),map_inv,matrix_at,map_mul,map_inv,projGLAt_embedGLAt_same]
      exact mul_inv_eq_one.mpr hu
  have eq := packet_fixed w hn u (g*(k*b⁻¹))
  change (packet w hn).val (g*(k*b⁻¹)*b) = _ at eq
  rw [mul_assoc g,inv_mul_cancel_right,packet_quiet w hn _ good] at eq
  exact eq

theorem packet_away (hn : 1 < n) (p : LocalHecke.Prime) (ne : p ≠ w) :
    IsUnramified p (packet w hn).val := by
  intro k hk g
  rw [compact_eq] at hk
  apply packet_quiet
  refine ⟨arch_one _ _,?_,?_⟩
  · rw [matrix_at]
    exact (embedIntegralGL n p ⟨_,hk⟩).property
  · rw [pr,matrix_at,projGLAt_embedGLAt_ne n ne.symm]

#print axioms packet_integral
#print axioms packet_one
end
end Foundations.NumberTheory.AbelianSurfaces.CyclicCut
