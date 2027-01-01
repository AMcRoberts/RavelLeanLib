import Foundations.NumberTheory.AbelianSurfaces.PointCounts.CyclicFrameContinuity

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
open Filter Scalar.Betti.Central
local notation "P" => LocalHecke.Prime
local notation "O" => LocalInt w
local notation "K" => LocalField w
local notation "Mat" => Matrix (Fin n) (Fin n) O

theorem rational_unit (x : ℚ) (hx : x ≠ 0) :
    ∀ᶠ p : P in cofinite, Valued.v (algebraMap ℚ (LocalField p) x) = 1 := by
  let a := Units.mk0 x hx
  let u := Units.map (algebraMap ℚ 𝔸ᶠ[ℚ]).toMonoidHom a
  have h : ∀ᶠ p : P in cofinite, u.val p ∈ LocalInt p := u.val.2
  have i : ∀ᶠ p : P in cofinite, u.inv p ∈ LocalInt p := u.inv.2
  filter_upwards [h,i] with p hp hi
  let v := Units.map (algebraMap ℚ (LocalField p)).toMonoidHom a
  exact (val_eq_one_iff_ord_zero p v.ne_zero).mpr
    ((unit_mem_int_iff p (u:=v)).mp ⟨hp,hi⟩)

omit [NeZero n] in
theorem detect_pair (x y : ℚ) :
    ∀ᶠ p : P in cofinite, ∀ u : (LocalInt p)ˣ,
      ∀ a b : LocalInt p,
      algebraMap ℚ (LocalField p) (x-y) * (u.val.val) =
        (localPi p).val ^ 2 * (a.val - b.val) → x = y := by
  by_cases he : x = y
  · exact Eventually.of_forall fun _ _ _ _ _ => he
  filter_upwards [rational_unit (x-y) (sub_ne_zero.mpr he)] with p hp
  intro u a b eq
  have v : Valued.v u.val.val = 1 := by
    let t := Units.map (algebraMap (LocalInt p) (LocalField p)).toMonoidHom u
    exact (val_eq_one_iff_ord_zero p t.ne_zero).mpr
      ((unit_mem_int_iff p (u:=t)).mp ⟨u.val.property,u.inv.property⟩)
  have lt : Valued.v (localPi p).val < 1 := by
    rw [val_localPi,← WithZero.exp_zero,WithZero.exp_lt_exp]
    decide
  have bound : Valued.v ((localPi p).val * (a.val - b.val)) ≤ 1 :=
    mul_mem (localPi_mem_int p) (sub_mem a.property b.property)
  rw [pow_two,mul_assoc] at eq
  have e := congrArg Valued.v eq
  rw [map_mul,hp,v,one_mul,map_mul] at e
  exact (lt_irrefl _ (e.trans_lt ((mul_le_of_le_one_right zero_le bound).trans_lt lt))).elim

theorem scalar_detection (γ : GL (Fin n) ℚ) :
    ∀ᶠ p : P in cofinite, ∀ u : (LocalInt p)ˣ,
      near p (projGLAt n p (ratFinite n γ) * unitAt p n u) →
      ∃ a : ℚˣ, γ = GeneralLinearGroup.scalar (Fin n) a := by
  let d := γ.val 0 0
  have simultaneous : ∀ᶠ p : P in cofinite, ∀ i j : Fin n,
      ∀ u : (LocalInt p)ˣ, ∀ a b : LocalInt p,
      algebraMap ℚ (LocalField p) (γ.val i j - (if i = j then d else 0)) * u.val.val =
        (localPi p).val ^ 2 * (a.val-b.val) → γ.val i j = (if i = j then d else 0) :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => detect_pair _ _
  filter_upwards [simultaneous] with p ok
  intro u h
  obtain ⟨X,hX⟩ := h
  have entry (i j : Fin n) :
      algebraMap ℚ (LocalField p) (γ.val i j) * u.val.val =
        (if i = j then 1 else 0) + (localPi p).val ^ 2 * (X i j).val := by
    have eq := congrFun (congrFun hX i) j
    rw [Units.val_mul,map_add,map_one,lift_smul,Matrix.add_apply,Matrix.one_apply,
      Matrix.smul_apply,smul_eq_mul,map_pow] at eq
    have sc : (unitAt p n u).val = Matrix.diagonal (fun _ : Fin n => u.val.val) := by
      change (GeneralLinearGroup.map (algebraMap (LocalInt p) (LocalField p))
        (GeneralLinearGroup.scalar (Fin n) u)).val = _
      rw [GeneralLinearGroup.map_scalar]
      rfl
    rw [sc] at eq
    change ((projGLAt n p (ratFinite n γ)).val *
      Matrix.diagonal (fun _ : Fin n => u.val.val)) i j = _ at eq
    rw [Matrix.mul_diagonal] at eq
    exact eq
  have mat : γ.val = Matrix.diagonal (fun _ => d) := by
    apply Matrix.ext
    intro i j
    rw [diagonal_apply]
    by_cases e : i = j
    · subst j
      apply ok i i u (X i i) (X 0 0)
      rw [if_pos rfl,map_sub,sub_mul,entry,if_pos rfl,show d = γ.val 0 0 from rfl,
        entry,if_pos rfl,add_sub_add_left_eq_sub,mul_sub]
    apply ok i j u (X i j) 0
    rw [if_neg e,sub_zero,entry,if_neg e,zero_add,show (0:LocalInt p).val = 0 from rfl,sub_zero]
  have nz : d ≠ 0 := by
    intro ez
    have det := γ.det_ne_zero
    rw [mat,det_diagonal,ez] at det
    exact det (Finset.prod_eq_zero (Finset.mem_univ (0:Fin n)) rfl)
  exact ⟨Units.mk0 d nz,Units.ext mat⟩


theorem scalar_coeff (hn : 1 < n) (u : Kˣ) :
    coeff w (GeneralLinearGroup.scalar (Fin n) u) = 0 ∨
    coeff w (GeneralLinearGroup.scalar (Fin n) u) = 1 := by
  by_cases h : near w (GeneralLinearGroup.scalar (Fin n) u)
  · obtain ⟨X,e⟩ := h
    right
    rw [coeff_at w e]
    let d := X 0 0
    have eq : X = Matrix.scalar (Fin n) d := by
      rw [map_add,map_one,lift_smul] at e
      have entry (i j : Fin n) :
          (if i = j then u.val else 0) = (if i = j then 1 else 0) +
            (localPi w).val ^ 2 * (X i j).val := by
        have a := congrFun (congrFun e i) j
        rw [GeneralLinearGroup.coe_scalar,Matrix.scalar_apply,diagonal_apply,
          Matrix.add_apply,Matrix.one_apply,Matrix.smul_apply,smul_eq_mul] at a
        exact a
      apply Matrix.ext
      intro i j
      rw [Matrix.scalar_apply,diagonal_apply]
      apply Subtype.ext
      apply mul_left_cancel₀ (pow_ne_zero 2 (localPi w).ne_zero)
      by_cases ne : i = j
      · subst j
        rw [if_pos rfl]
        have a := entry i i
        have b := entry 0 0
        rw [if_pos rfl,if_pos rfl] at a b
        exact add_left_cancel (a.symm.trans b)
      have a := entry i j
      rw [if_neg ne,if_neg ne,zero_add] at a
      rw [if_neg ne,show (0:O).val = 0 from rfl,mul_zero]
      exact a.symm
    rw [eq,scalar_sign w hn]
  exact Or.inl (by rw [coeff,dif_neg h])

theorem scalar_test (hn : 1 < n) (g : G) (hg : ∀ᶠ p : P in cofinite, pr p g = 1) :
    ∀ᶠ p : P in cofinite, ∀ u : (LocalInt p)ˣ,
      let a := form p (g * placeUnit p n u)
      0 ≤ a.re ∧
        (a ≠ 0 → ∃ d : ℚˣ, ratFinite n (GeneralLinearGroup.scalar (Fin n) d) *
          finite n g ∈ integralLevelGL n) := by
  let γ := intFactor (finite n g)
  let b := ratArch n γ * arch n g
  have value (p : P) (u : (LocalInt p)ˣ) :
      form p (g * placeUnit p n u) =
        chart p b (⟨_,intFactor_spec (finite n g)⟩ * embedIntegralGL n p ⟨_,unitAt_mem p u⟩) := by
    let k : integralLevelGL n := ⟨_,intFactor_spec (finite n g)⟩
    let l := embedIntegralGL n p (⟨_,unitAt_mem p u⟩ : glK p n)
    have e : ratFinite n γ * finite n (g * placeUnit p n u) = (k*l).val := by
      change ratFinite n γ * finite n (g * matrixAt p (unitAt p n u)) = _
      rw [map_mul (finite n),matrix_at,← mul_assoc]
      rfl
    have mem : ratFinite n γ * finite n (g * placeUnit p n u) ∈ integralLevelGL n :=
      e.symm ▸ (k*l).property
    have ha : arch n (g * placeUnit p n u) = arch n g := by
      change arch n (g * matrixAt p (unitAt p n u)) = _
      rw [map_mul,arch_one,mul_one]
    rw [form,glAdelicExtend_eq_of_clear (chart_left p) mem,ha,
      show (⟨_,mem⟩ : integralLevelGL n) = k*l from Subtype.ext e]
  by_cases hit : ∃ δ, fits b δ
  · obtain ⟨δ,hd⟩ := hit
    filter_upwards [hg,scalar_detection (δ*γ)] with p hp detect
    intro u
    have e : form p (g * placeUnit p n u) =
        ((patch n).support (ratArch n δ * b) : ℂ) *
          coeff p (projGLAt n p (ratFinite n (δ*γ)) * unitAt p n u) := by
      rw [value,chart_at p _ _ hd,localValue]
      congr 2
      change projGLAt n p (ratFinite n δ *
        ((ratFinite n γ * finite n g) * embedGLAt n p (unitAt p n u))) = _
      unfold pr at hp
      rw [map_mul (ratFinite n),← mul_assoc,← mul_assoc,map_mul (projGLAt n p),
        map_mul (projGLAt n p) _ (finite n g),hp,mul_one,projGLAt_embedGLAt_same]
    dsimp only
    rw [e]
    by_cases close : near p (projGLAt n p (ratFinite n (δ*γ)) * unitAt p n u)
    · obtain ⟨d,eq⟩ := detect u close
      have lev : ratFinite n (GeneralLinearGroup.scalar (Fin n) d) * finite n g ∈
          integralLevelGL n := by
        rw [← eq,map_mul,mul_assoc]
        exact (integralLevelGL n).mul_mem hd.1 (intFactor_spec _)
      refine ⟨?_,fun _ => ⟨d,lev⟩⟩
      have sc : ∃ z : (LocalField p)ˣ, projGLAt n p (ratFinite n (δ*γ)) * unitAt p n u =
          GeneralLinearGroup.scalar (Fin n) z := by
        have m : projGLAt n p (ratFinite n (δ*γ)) =
            GeneralLinearGroup.map (algebraMap ℚ (LocalField p)) (δ*γ) := by
          apply Units.ext
          apply Matrix.ext
          intro i j
          rfl
        change ∃ z, projGLAt n p (ratFinite n (δ*γ)) *
          GeneralLinearGroup.map (algebraMap (LocalInt p) (LocalField p))
            (GeneralLinearGroup.scalar (Fin n) u) = _
        rw [m,eq,GeneralLinearGroup.map_scalar,GeneralLinearGroup.map_scalar,← map_mul]
        exact ⟨_,rfl⟩
      obtain ⟨z,ez⟩ := sc
      rw [ez]
      rcases scalar_coeff p hn z with hz|hz
      · rw [hz,mul_zero,Complex.zero_re]
      rw [hz,mul_one,Complex.ofReal_re]
      exact ((patch n).range _).1
    rw [coeff,dif_neg close,mul_zero]
    exact ⟨le_refl _,fun h => (h rfl).elim⟩
  refine Eventually.of_forall fun p u => ?_
  dsimp only
  rw [value,chart,dif_neg hit]
  exact ⟨le_refl _,fun h => (h rfl).elim⟩


open private archEmbed finite_archEmbed from Foundations.NumberTheory.AbelianSurfaces.PointCounts.GLOrbitTransport

theorem source_test (hn : 1 < n) (p : P) (x : LocalGL p n) :
    ∀ᶠ u : P in cofinite,
      0 ≤ ((source u n).val (matrixAt p x)).re ∧
      ((source u n).val (matrixAt p x) ≠ 0 →
        ∃ d : ℚˣ, ratFinite n (GeneralLinearGroup.scalar (Fin n) d) *
          embedGLAt n p x ∈ integralLevelGL n) := by
  let g := matrixAt p x * dilation n (radius (matrixAt p x))⁻¹
  have e : finite n g = embedGLAt n p x := by
    unfold g
    rw [map_mul,dilation,finite_archEmbed,mul_one,matrix_at]
  have away : ∀ᶠ u : P in cofinite, pr u g = 1 := by
    filter_upwards [show ∀ᶠ u : P in cofinite, u ≠ p from
      eventually_cofinite.mpr (by simp)] with u h
    rw [pr,e,projGLAt_embedGLAt_ne n h]
  filter_upwards [scalar_test hn g away] with u h
  let _ := (finite_orbit u hn).fintype
  have val : (source u n).val (matrixAt p x) = ∑ a : ↥(UnitOrbit u n), a.val.val g := by
    rw [source,dif_pos hn]
    change (packet u hn).val g = _
    simp only [packet,Submodule.coe_sum,Finset.sum_apply]
  rw [val]
  constructor
  · rw [Complex.re_sum]
    apply Finset.sum_nonneg
    intro a _
    obtain ⟨t,ht⟩ := a.property
    rw [← ht]
    exact (h t).1
  intro nz
  obtain ⟨a,_,ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero nz
  obtain ⟨t,ht⟩ := a.property
  rw [← ht] at ha
  rw [← e]
  exact (h t).2 ha

open private val_det_glK val_det_glHecke from Foundations.NumberTheory.AbelianSurfaces.PointCounts.CuspidalSurvival

theorem not_scalar_clear (hn : 1 < n) (p : P) (k : glK p n) (d : ℚˣ) :
    ratFinite n (GeneralLinearGroup.scalar (Fin n) d) *
      embedGLAt n p (k.val * glHecke p n 1) ∉ integralLevelGL n := by
  intro h
  have e := h p
  let a := Units.map (algebraMap ℚ (LocalField p)).toMonoidHom d
  have eq : projGLAt n p (ratFinite n (GeneralLinearGroup.scalar (Fin n) d)) =
      GeneralLinearGroup.scalar (Fin n) a := by
    have t := pr_rat p (GeneralLinearGroup.scalar (Fin n) d)
    rw [pr,finite_ratAdele,GeneralLinearGroup.map_scalar] at t
    exact t
  rw [map_mul,eq,projGLAt_embedGLAt_same] at e
  have v := val_det_glK (w:=p) ⟨_,e⟩
  have he : (GeneralLinearGroup.scalar (Fin n) a).val.det = a.val^n := by
    change (GeneralLinearGroup.det _).val = _
    rw [GeneralLinearGroup.det_scalar,Fintype.card_fin,Units.val_pow_eq_pow_val]
  change Valued.v (GeneralLinearGroup.scalar (Fin n) a * (k.val * glHecke p n 1)).val.det = 1 at v
  rw [Units.val_mul,Matrix.det_mul,he,Units.val_mul,Matrix.det_mul,map_mul,map_mul,
      val_det_glK k,one_mul,val_det_glHecke 1 (NeZero.pos n),map_pow,
      val_eq_exp_neg_ord p a.ne_zero,← WithZero.exp_nsmul,← WithZero.exp_add,
      ← WithZero.exp_zero,WithZero.exp_inj,nsmul_eq_mul] at v
  have div : (n : ℤ) ∣ 1 := ⟨-ord p a.val,by omega⟩
  exact hn.not_ge (Int.ofNat_dvd.mp (show (n:ℤ) ∣ (↑(1:ℕ) : ℤ) by simpa using div) |>
    fun d => Nat.le_of_dvd Nat.one_pos d)

#print axioms source_test
#print axioms not_scalar_clear
end
end Foundations.NumberTheory.AbelianSurfaces.CyclicCut
