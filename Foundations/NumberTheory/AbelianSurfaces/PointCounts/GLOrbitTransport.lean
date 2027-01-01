import Foundations.NumberTheory.AbelianSurfaces.PointCounts.CuspidalSurvival
import Foundations.NumberTheory.AbelianSurfaces.Scalar.SiegelLocalUnits
import Foundations.Substitutions.Dynamics.LevelCarrier

/-! # ATG Rational Orbit Transport for `GL_n(𝔸[ℚ])`

Adapts `ATG.FrameTransport` to `GL (Fin n) 𝔸[ℚ]`: lifts any finite-adelic `FiniteGL n → ℂ`
profile to a `GL (Fin n) ℚ`-left-invariant adelic function preserving normalization at `1`,
unramified right-invariance, boundedness, and all `HasSatake` Hecke eigen-equations over
`HeckeCoincidence.exits`. -/

namespace Foundations.NumberTheory.AbelianSurfaces.PointCounts.GLOrbitTransport

open Foundations.NumberTheory.AbelianSurfaces.ATG.Phase
open Foundations.NumberTheory.AbelianSurfaces.PointCounts.CuspidalSurvival
open Foundations.Logic.Survival
open Scalar Scalar.Places Scalar.Betti Scalar.ArithmeticDiagram Scalar.Cusp ATG LocalHecke
open NumberField IsDedekindDomain Matrix RamanujanBound.Statement
open PointCounts.GlobalGLn PointCounts.GlobalGLn.Challenge
open scoped Classical NumberField.AdeleRing

noncomputable section
set_option autoImplicit false

section RationalOrbit

variable (n : ℕ)

def ratArch : GL (Fin n) ℚ →* GL (Fin n) ℝ :=
  GeneralLinearGroup.map (algebraMap ℚ ℝ)

def ratFinite : GL (Fin n) ℚ →* FiniteGL n :=
  GeneralLinearGroup.map (algebraMap ℚ 𝔸ᶠ[ℚ])

def ratAdele : GL (Fin n) ℚ →* GL (Fin n) 𝔸[ℚ] :=
  GeneralLinearGroup.map (algebraMap ℚ 𝔸[ℚ])

lemma ratArch_inj : Function.Injective (ratArch n) := by
  intro a b hab
  apply Units.ext
  apply Matrix.ext
  intro i j
  have h : (ratArch n a).val i j = (ratArch n b).val i j := by rw [hab]
  exact Rat.cast_injective h

lemma arch_ratAdele (γ : GL (Fin n) ℚ) : arch n (ratAdele n γ) = ratArch n γ := by
  apply Units.ext
  apply Matrix.ext
  intro i j
  change ratInfRingEquiv (algebraMap ℚ (InfiniteAdeleRing ℚ) (γ.val i j)) = algebraMap ℚ ℝ (γ.val i j)
  exact ratInfRingEquiv_algebraMap (γ.val i j)

lemma finite_ratAdele (γ : GL (Fin n) ℚ) : finite n (ratAdele n γ) = ratFinite n γ := by
  apply Units.ext
  apply Matrix.ext
  intro i j
  rfl

private def orbitSetoid : Setoid (GL (Fin n) ℝ) where
  r a b := ∃ γ : GL (Fin n) ℚ, ratArch n γ * a = b
  iseqv :=
    { refl := fun a => ⟨1, by simp⟩
      symm := fun ⟨γ, h⟩ => ⟨γ⁻¹, by rw [map_inv, ← h, ← mul_assoc, inv_mul_cancel, one_mul]⟩
      trans := fun ⟨γ₁, h₁⟩ ⟨γ₂, h₂⟩ =>
        ⟨γ₂ * γ₁, by rw [map_mul, mul_assoc, h₁, h₂]⟩ }

def orbRep (a : GL (Fin n) ℝ) : GL (Fin n) ℝ :=
  if _h : ∃ γ : GL (Fin n) ℚ, ratArch n γ = a then 1
  else Quotient.out (Quotient.mk (orbitSetoid n) a)

lemma orbRep_one : orbRep n 1 = 1 :=
  dif_pos ⟨1, map_one _⟩

lemma orbRep_rat_mul (η : GL (Fin n) ℚ) (a : GL (Fin n) ℝ) :
    orbRep n (ratArch n η * a) = orbRep n a := by
  have hiff : (∃ γ : GL (Fin n) ℚ, ratArch n γ = ratArch n η * a) ↔
      (∃ γ : GL (Fin n) ℚ, ratArch n γ = a) := by
    constructor
    · rintro ⟨γ, hγ⟩
      refine ⟨η⁻¹ * γ, ?_⟩
      rw [map_mul, map_inv, hγ, ← mul_assoc, inv_mul_cancel, one_mul]
    · rintro ⟨γ, hγ⟩
      exact ⟨η * γ, by rw [map_mul, hγ]⟩
  by_cases ha : ∃ γ : GL (Fin n) ℚ, ratArch n γ = a
  · rw [orbRep, dif_pos (hiff.mpr ha), orbRep, dif_pos ha]
  · have ha' : ¬ ∃ γ : GL (Fin n) ℚ, ratArch n γ = ratArch n η * a := fun h => ha (hiff.mp h)
    rw [orbRep, dif_neg ha', orbRep, dif_neg ha]
    congr 1
    exact Quotient.sound ⟨η⁻¹, by rw [map_inv, ← mul_assoc, inv_mul_cancel, one_mul]⟩

lemma exists_rat_mul_orbRep (a : GL (Fin n) ℝ) :
    ∃ γ : GL (Fin n) ℚ, ratArch n γ * orbRep n a = a := by
  by_cases ha : ∃ γ : GL (Fin n) ℚ, ratArch n γ = a
  · obtain ⟨γ, hγ⟩ := ha
    refine ⟨γ, ?_⟩
    rw [orbRep, dif_pos ⟨γ, hγ⟩, mul_one, hγ]
  · rw [orbRep, dif_neg ha]
    have hq : (Quotient.mk (orbitSetoid n) (Quotient.out (Quotient.mk (orbitSetoid n) a))) =
        Quotient.mk (orbitSetoid n) a := Quotient.out_eq' _
    exact Quotient.exact hq

def ratFactor (a : GL (Fin n) ℝ) : GL (Fin n) ℚ :=
  (exists_rat_mul_orbRep n a).choose

lemma ratFactor_spec (a : GL (Fin n) ℝ) :
    ratArch n (ratFactor n a) * orbRep n a = a :=
  (exists_rat_mul_orbRep n a).choose_spec

lemma ratFactor_one : ratFactor n 1 = 1 := by
  apply ratArch_inj n
  have h := ratFactor_spec n 1
  rw [orbRep_one, mul_one] at h
  rw [map_one]
  exact h

lemma ratFactor_rat_mul (η : GL (Fin n) ℚ) (a : GL (Fin n) ℝ) :
    ratFactor n (ratArch n η * a) = η * ratFactor n a := by
  apply ratArch_inj n
  have h1 := ratFactor_spec n (ratArch n η * a)
  have h2 := ratFactor_spec n a
  rw [orbRep_rat_mul] at h1
  have h3 : ratArch n (η * ratFactor n a) * orbRep n a = ratArch n η * a := by
    rw [map_mul, mul_assoc, h2]
  exact mul_right_cancel (h1.trans h3.symm)

end RationalOrbit

section Lift

variable {n : ℕ}

/-- ATG rational-orbit extension of a finite-adelic profile `h : FiniteGL n → ℂ` to
`GL (Fin n) 𝔸[ℚ]`. -/
def glLeftExtend (h : FiniteGL n → ℂ) (g : GL (Fin n) 𝔸[ℚ]) : ℂ :=
  h ((ratFinite n (ratFactor n (arch n g)))⁻¹ * finite n g)

theorem glLeftExtend_one {h : FiniteGL n → ℂ} (h1 : h 1 = 1) :
    glLeftExtend h (1 : GL (Fin n) 𝔸[ℚ]) = 1 := by
  rw [glLeftExtend, map_one, map_one, ratFactor_one, map_one, inv_one, one_mul, h1]

theorem glLeftExtend_left (h : FiniteGL n → ℂ) (γ : GL (Fin n) ℚ) (g : GL (Fin n) 𝔸[ℚ]) :
    glLeftExtend h (ratAdele n γ * g) = glLeftExtend h g := by
  rw [glLeftExtend, glLeftExtend, map_mul, arch_ratAdele, ratFactor_rat_mul,
    map_mul (ratFinite n), map_mul (finite n), finite_ratAdele,
    _root_.mul_inv_rev, mul_assoc, inv_mul_cancel_left]

theorem glLeftExtend_unramified {h : FiniteGL n → ℂ}
    (hK : ∀ g, ∀ k ∈ integralLevelGL n, h (g * k) = h g)
    (w : LocalHecke.Prime) : IsUnramified w (glLeftExtend h) := by
  intro k hk g
  rw [compact_eq] at hk
  have harch : arch n (matrixAt w k) = 1 := by
    apply Units.ext; apply Matrix.ext; intro i j
    change inf ((1 : Mat n 𝔸[ℚ]) i j + adeleAt w ((k.val - 1) i j)) = _
    have zero (z : LocalField w) : inf (adeleAt w z) = 0 := Cusp.ratInfRingEquiv.map_zero
    rw [map_add, zero, add_zero, Units.val_one, Matrix.one_apply, Matrix.one_apply]
    split <;> simp
  rw [glLeftExtend, glLeftExtend, map_mul, harch, mul_one, map_mul, matrix_at, ← mul_assoc]
  exact hK _ _ ((embedGLAt_mem_integralLevelGL n w k).mpr hk)

theorem glLeftExtend_hasSatake {bad : Finset Place} (P : LocalPolyFamily n bad) (v : Site bad) :
    HasSatake (placeSpectrum ℚ v.val) (glLeftExtend (glGlobalProfile P))
      (param P (placeSpectrum ℚ v.val)) := by
  let w := placeSpectrum ℚ v.val
  constructor
  · exact glLeftExtend_unramified (glGlobalProfile_right_K P) w
  intro ϖ hϖ j lo hj g
  let g_base : GL (Fin n) 𝔸[ℚ] := (ratAdele n (ratFactor n (arch n g)))⁻¹ * g
  have harch (x : LocalGL w n) : arch n (g * matrixAt w x) = arch n g := by
    have harch_x : arch n (matrixAt w x) = 1 := by
      apply Units.ext; apply Matrix.ext; intro a b
      change inf ((1 : Mat n 𝔸[ℚ]) a b + adeleAt w ((x.val - 1) a b)) = _
      have zero (z : LocalField w) : inf (adeleAt w z) = 0 := Cusp.ratInfRingEquiv.map_zero
      rw [map_add, zero, add_zero, Units.val_one, Matrix.one_apply, Matrix.one_apply]
      split <;> simp
    rw [map_mul, harch_x, mul_one]
  have hg_base : finite n g_base = (ratFinite n (ratFactor n (arch n g)))⁻¹ * finite n g := by
    dsimp [g_base]
    rw [map_mul, map_inv, finite_ratAdele]
  have hval (x : LocalGL w n) :
      glLeftExtend (glGlobalProfile P) (g * matrixAt w x) = full P (g_base * matrixAt w x) := by
    rw [glLeftExtend, harch, full, map_mul (finite n), map_mul (finite n), hg_base, mul_assoc]
  have hbase : glLeftExtend (glGlobalProfile P) g = full P g_base := by
    rw [glLeftExtend, full, hg_base]
  have hsum :
      (∑ᶠ x ∈ MulAction.orbit (maximalCompact n w)
          (QuotientGroup.mk (heckeMatrix (n := n) ϖ j) : LocalGL w n ⧸ maximalCompact n w),
        glLeftExtend (glGlobalProfile P) (g * matrixAt w x.out)) =
      ∑ᶠ x ∈ MulAction.orbit (maximalCompact n w)
          (QuotientGroup.mk (heckeMatrix (n := n) ϖ j) : LocalGL w n ⧸ maximalCompact n w),
        full P (g_base * matrixAt w x.out) := by
    simp_rw [hval]
  rw [hsum, (hasSatake P v).hecke ϖ hϖ j lo hj g_base, ← hbase]

theorem glLeftExtend_finiteWave_bounded (g : GL (Fin n) 𝔸[ℚ]) :
    ‖glLeftExtend (finiteWave (n := n)) g‖ ≤ 1 := by
  rw [glLeftExtend, finiteWave]
  split_ifs
  · exact (wave_norm _).le
  · simp

theorem glLeftExtend_surface_left_satake {A : Surface.Variety} [CategoryTheory.GrpObj A]
    [AlgebraicGeometry.IsProper A.hom] [AlgebraicGeometry.GeometricallyIntegral A.hom] :
    ∃ (M : Model A) (bad : Finset Place) (φ : GL (Fin 4) 𝔸[ℚ] → ℂ)
      (α : LocalHecke.Prime → Fin 4 → ℂ),
      φ 1 = 1 ∧
      (∀ (γ : GL (Fin 4) ℚ) (g : GL (Fin 4) 𝔸[ℚ]), φ (ratAdele 4 γ * g) = φ g) ∧
      (∀ u ∉ excluded bad, HasSatake u φ (α u)) ∧
      ∀ v : Site bad,
        let u := placeSpectrum ℚ v.val
        let R := decoded u (α u)
        R = surfaceEulerPoly M v ∧
        R.eval 1 = ((fibre M v.val).one : ℂ) ∧
        R.eval 1 * R.eval (-1) = ((fibre M v.val).two : ℂ) := by
  obtain ⟨M, _⟩ := PointCounts.pointed_model A
  obtain ⟨bad, _⟩ := PointCounts.smooth_places M
  let Q := twist (surfacePolyFamily M bad)
  refine ⟨M, bad, glLeftExtend (glGlobalProfile Q), param Q,
    glLeftExtend_one (glGlobalProfile_one Q), glLeftExtend_left (glGlobalProfile Q),
    fun u hu => ?_, fun v => ?_⟩
  · let x : Place := ⟨u.asIdeal, u.isMaximal⟩
    have hx : x ∉ bad := fun h => hu (Finset.mem_image.mpr ⟨x, h, rfl⟩)
    exact glLeftExtend_hasSatake Q (site x hx)
  · have hrec : decoded (placeSpectrum ℚ v.val) (param Q (placeSpectrum ℚ v.val)) =
        surfaceEulerPoly M v := recover_quartic M v
    obtain ⟨c1, c2⟩ := surfaceEulerPoly_pointCounts M v
    exact ⟨hrec, hrec ▸ c1, hrec ▸ c2⟩

end Lift

section MarkedShear

variable {n : ℕ}

private theorem marked_place_exists : ∃ w : LocalHecke.Prime,
    (algebraMap ℚ 𝔸ᶠ[ℚ] (1 / 2)) w ∉ LocalInt w := by
  by_contra none
  have h : algebraMap ℚ 𝔸ᶠ[ℚ] (1 / 2) ∈ Places.intSubring ℚ :=
    fun w => Classical.byContradiction fun no => none ⟨w, no⟩
  obtain ⟨m, eq⟩ := rational_integer h
  have two : m * 2 = (1 : ℤ) := by
    exact_mod_cast (eq_div_iff (by norm_num : (2 : ℚ) ≠ 0)).mp eq
  exact (by decide : ¬ (2 : ℤ) ∣ 1) ⟨m, by rw [mul_comm, two]⟩

def markedPrime : LocalHecke.Prime := marked_place_exists.choose

def markedPlace : Place := ⟨markedPrime.asIdeal, markedPrime.isMaximal⟩

def away (bad : Finset Place) : Finset Place := insert markedPlace bad

theorem half_not_localInt :
    (algebraMap ℚ 𝔸ᶠ[ℚ] (1 / 2)) markedPrime ∉ LocalInt markedPrime :=
  marked_place_exists.choose_spec

/-- Marked-prime integrality gate on `FiniteGL n` (the `GL_n` analogue of
`SurfaceMarkedProfile.keep`). -/
def keepGL (n : ℕ) (b : FiniteGL n) : ℂ :=
  if projGLAt n markedPrime b ∈ glK markedPrime n then 1 else 0

theorem keepGL_one : keepGL n (1 : FiniteGL n) = 1 := by
  unfold keepGL
  rw [map_one]
  exact if_pos (glK markedPrime n).one_mem

theorem keepGL_right_integral (b k : FiniteGL n) (hk : k ∈ integralLevelGL n) :
    keepGL n (b * k) = keepGL n b := by
  unfold keepGL
  rw [map_mul, (glK markedPrime n).mul_mem_cancel_right (hk markedPrime)]

theorem keepGL_right_away {bad : Finset Place} (v : Site (away bad)) (b : FiniteGL n)
    (x : LocalGL (placeSpectrum ℚ v.val) n) :
    keepGL n (b * finite n (matrixAt (placeSpectrum ℚ v.val) x)) = keepGL n b := by
  have hne : placeSpectrum ℚ v.val ≠ markedPrime := by
    intro eq
    have same : v.val = markedPlace :=
      Subtype.ext (congrArg HeightOneSpectrum.asIdeal eq)
    exact v.property.2 (Finset.mem_insert.mpr (Or.inl same))
  unfold keepGL
  rw [matrix_at, map_mul, projGLAt_embedGLAt_ne n hne.symm x, mul_one]

/-- Finite-part profile gated at `markedPrime` (`MarkedProfile` for `GL_n`). -/
def markedGLProfile {bad : Finset Place} (P : LocalPolyFamily n bad) (b : FiniteGL n) : ℂ :=
  keepGL n b * glGlobalProfile P b

theorem markedGLProfile_one {bad : Finset Place} (P : LocalPolyFamily n bad) :
    markedGLProfile P (1 : FiniteGL n) = 1 := by
  rw [markedGLProfile, keepGL_one, glGlobalProfile_one, one_mul]

theorem markedGLProfile_right_K {bad : Finset Place} (P : LocalPolyFamily n bad)
    (b k : FiniteGL n) (hk : k ∈ integralLevelGL n) :
    markedGLProfile P (b * k) = markedGLProfile P b := by
  rw [markedGLProfile, markedGLProfile, keepGL_right_integral b k hk,
    glGlobalProfile_right_K P b hk]

/-- Embed a finite-adelic `FiniteGL n` element into `GL (Fin n) 𝔸[ℚ]` with archimedean component `1`. -/
def finiteAdeleGL (b : FiniteGL n) : GL (Fin n) 𝔸[ℚ] :=
  let M : Matrix (Fin n) (Fin n) 𝔸[ℚ] :=
    Matrix.of fun i j => ((1 : Matrix (Fin n) (Fin n) (InfiniteAdeleRing ℚ)) i j, b.val i j)
  let N : Matrix (Fin n) (Fin n) 𝔸[ℚ] :=
    Matrix.of fun i j => ((1 : Matrix (Fin n) (Fin n) (InfiniteAdeleRing ℚ)) i j, b.inv i j)
  { val := M
    inv := N
    val_inv := by
      ext i j
      refine Prod.ext ?_ ?_
      · have hm := ((RingHom.fst (InfiniteAdeleRing ℚ) 𝔸ᶠ[ℚ]).mapMatrix (m := Fin n)).map_mul M N
        have h1 : (RingHom.fst (InfiniteAdeleRing ℚ) 𝔸ᶠ[ℚ]).mapMatrix M = 1 := rfl
        have h2 : (RingHom.fst (InfiniteAdeleRing ℚ) 𝔸ᶠ[ℚ]).mapMatrix N = 1 := rfl
        rw [h1, h2, mul_one] at hm
        have hl : ((M * N) i j).1 =
            ((RingHom.fst (InfiniteAdeleRing ℚ) 𝔸ᶠ[ℚ]).mapMatrix (M * N)) i j := rfl
        refine hl.trans ((congrFun (congrFun hm i) j).trans ?_)
        rw [Matrix.one_apply, Matrix.one_apply]
        split_ifs <;> rfl
      · have hm := ((RingHom.snd (InfiniteAdeleRing ℚ) 𝔸ᶠ[ℚ]).mapMatrix (m := Fin n)).map_mul M N
        have h1 : (RingHom.snd (InfiniteAdeleRing ℚ) 𝔸ᶠ[ℚ]).mapMatrix M = b.val := rfl
        have h2 : (RingHom.snd (InfiniteAdeleRing ℚ) 𝔸ᶠ[ℚ]).mapMatrix N = b.inv := rfl
        rw [h1, h2, b.val_inv] at hm
        have hl : ((M * N) i j).2 =
            ((RingHom.snd (InfiniteAdeleRing ℚ) 𝔸ᶠ[ℚ]).mapMatrix (M * N)) i j := rfl
        refine hl.trans ((congrFun (congrFun hm i) j).trans ?_)
        rw [Matrix.one_apply, Matrix.one_apply]
        split_ifs <;> rfl
    inv_val := by
      ext i j
      refine Prod.ext ?_ ?_
      · have hm := ((RingHom.fst (InfiniteAdeleRing ℚ) 𝔸ᶠ[ℚ]).mapMatrix (m := Fin n)).map_mul N M
        have h1 : (RingHom.fst (InfiniteAdeleRing ℚ) 𝔸ᶠ[ℚ]).mapMatrix N = 1 := rfl
        have h2 : (RingHom.fst (InfiniteAdeleRing ℚ) 𝔸ᶠ[ℚ]).mapMatrix M = 1 := rfl
        rw [h1, h2, mul_one] at hm
        have hl : ((N * M) i j).1 =
            ((RingHom.fst (InfiniteAdeleRing ℚ) 𝔸ᶠ[ℚ]).mapMatrix (N * M)) i j := rfl
        refine hl.trans ((congrFun (congrFun hm i) j).trans ?_)
        rw [Matrix.one_apply, Matrix.one_apply]
        split_ifs <;> rfl
      · have hm := ((RingHom.snd (InfiniteAdeleRing ℚ) 𝔸ᶠ[ℚ]).mapMatrix (m := Fin n)).map_mul N M
        have h1 : (RingHom.snd (InfiniteAdeleRing ℚ) 𝔸ᶠ[ℚ]).mapMatrix N = b.inv := rfl
        have h2 : (RingHom.snd (InfiniteAdeleRing ℚ) 𝔸ᶠ[ℚ]).mapMatrix M = b.val := rfl
        rw [h1, h2, b.inv_val] at hm
        have hl : ((N * M) i j).2 =
            ((RingHom.snd (InfiniteAdeleRing ℚ) 𝔸ᶠ[ℚ]).mapMatrix (N * M)) i j := rfl
        refine hl.trans ((congrFun (congrFun hm i) j).trans ?_)
        rw [Matrix.one_apply, Matrix.one_apply]
        split_ifs <;> rfl }

lemma arch_finiteAdeleGL (b : FiniteGL n) : arch n (finiteAdeleGL b) = 1 := by
  apply Units.ext
  apply Matrix.ext
  intro i j
  change inf (((1 : Matrix (Fin n) (Fin n) (InfiniteAdeleRing ℚ)) i j, b.val i j) : 𝔸[ℚ]) =
    (1 : Matrix (Fin n) (Fin n) ℝ) i j
  simp only [Matrix.one_apply]
  split_ifs
  · exact Cusp.ratInfRingEquiv.map_one
  · exact Cusp.ratInfRingEquiv.map_zero

lemma finite_finiteAdeleGL (b : FiniteGL n) : finite n (finiteAdeleGL b) = b := by
  apply Units.ext
  apply Matrix.ext
  intro i j
  rfl

/-- Unipotent shear element supported at finite places at entry `(0, k)`. -/
def unipFinite (k : ℕ) (r : ℚ) : GL (Fin n) 𝔸[ℚ] :=
  finiteAdeleGL (ratFinite n (unipotent k fun i j => if i.val = 0 ∧ j.val = k then r else 0))

theorem glLeftExtend_marked_one {bad : Finset Place} (P : LocalPolyFamily n bad) :
    glLeftExtend (markedGLProfile P) (1 : GL (Fin n) 𝔸[ℚ]) = 1 :=
  glLeftExtend_one (markedGLProfile_one P)

theorem glLeftExtend_marked_left {bad : Finset Place} (P : LocalPolyFamily n bad)
    (γ : GL (Fin n) ℚ) (g : GL (Fin n) 𝔸[ℚ]) :
    glLeftExtend (markedGLProfile P) (ratAdele n γ * g) =
      glLeftExtend (markedGLProfile P) g :=
  glLeftExtend_left (markedGLProfile P) γ g

theorem glLeftExtend_marked_unramified {bad : Finset Place} (P : LocalPolyFamily n bad)
    (w : LocalHecke.Prime) :
    IsUnramified w (glLeftExtend (markedGLProfile P)) :=
  glLeftExtend_unramified (markedGLProfile_right_K P) w

theorem glLeftExtend_marked_hasSatake {bad : Finset Place} (P : LocalPolyFamily n bad)
    (v : Site (away bad)) :
    HasSatake (placeSpectrum ℚ v.val) (glLeftExtend (markedGLProfile P))
      (param P (placeSpectrum ℚ v.val)) := by
  let w := placeSpectrum ℚ v.val
  have hvBad : v.val ∉ bad := fun h => v.property.2 (Finset.mem_insert_of_mem h)
  let vBad : Site bad := site v.val hvBad
  constructor
  · exact glLeftExtend_marked_unramified P w
  intro ϖ hϖ j lo hj g
  let g_base : GL (Fin n) 𝔸[ℚ] := (ratAdele n (ratFactor n (arch n g)))⁻¹ * g
  have harch (x : LocalGL w n) : arch n (g * matrixAt w x) = arch n g := by
    have harch_x : arch n (matrixAt w x) = 1 := by
      apply Units.ext; apply Matrix.ext; intro a b
      change inf ((1 : Mat n 𝔸[ℚ]) a b + adeleAt w ((x.val - 1) a b)) = _
      have zero (z : LocalField w) : inf (adeleAt w z) = 0 := Cusp.ratInfRingEquiv.map_zero
      rw [map_add, zero, add_zero, Units.val_one, Matrix.one_apply, Matrix.one_apply]
      split <;> simp
    rw [map_mul, harch_x, mul_one]
  have hg_base : finite n g_base = (ratFinite n (ratFactor n (arch n g)))⁻¹ * finite n g := by
    dsimp [g_base]
    rw [map_mul, map_inv, finite_ratAdele]
  have hkeep (x : LocalGL w n) :
      keepGL n (finite n (g_base * matrixAt w x)) = keepGL n (finite n g_base) := by
    rw [map_mul (finite n)]
    exact keepGL_right_away v (finite n g_base) x
  have hval (x : LocalGL w n) :
      glLeftExtend (markedGLProfile P) (g * matrixAt w x) =
        keepGL n (finite n g_base) * full P (g_base * matrixAt w x) := by
    rw [glLeftExtend, harch, markedGLProfile, map_mul (finite n), ← mul_assoc, ← hg_base,
      ← map_mul (finite n) g_base (matrixAt w x), hkeep x, full]
  have hbase : glLeftExtend (markedGLProfile P) g =
      keepGL n (finite n g_base) * full P g_base := by
    rw [glLeftExtend, markedGLProfile, ← hg_base, full]
  let _ : Fintype (Sheets (glK w n) (glHecke w n j)) := localSheetsGLFintype w n j hj
  let d := Fintype.card (Sheets (glK w n) (glHecke w n j))
  have hd : 0 < d := Fintype.card_pos
  let idx := Fintype.equivFin (Sheets (glK w n) (glHecke w n j))
  let r : Fin d × Fin d := (⟨0, hd⟩, ⟨0, hd⟩)
  have hleft_ex := (hecke_orbit_eq_exits (n := n) w j hj ϖ hϖ
    (fun y => glLeftExtend (markedGLProfile P) (g * matrixAt w y))
    (fun y k hk => by
      rw [_root_.map_mul (matrixAt w), ← mul_assoc]
      exact glLeftExtend_marked_unramified P w k ((SetLike.ext_iff.mp (compact_eq w n) k).mpr hk)
        (g * matrixAt w y))).1
  have hright_ex := (hecke_orbit_eq_exits (n := n) w j hj ϖ hϖ
    (fun y => full P (g_base * matrixAt w y))
    (fun y k hk => by
      rw [_root_.map_mul (matrixAt w), ← mul_assoc]
      have hunr := (hasSatake P vBad).unramified k
        ((SetLike.ext_iff.mp (compact_eq w n) k).mpr hk) (g_base * matrixAt w y)
      exact hunr)).1
  rw [hleft_ex]
  have hsum_ex :
      (∑ e ∈ HeckeCoincidence.exits hd r,
        glLeftExtend (markedGLProfile P) (g * matrixAt w ((idx.symm e.1).out.val * glHecke w n j))) =
      keepGL n (finite n g_base) *
        ∑ e ∈ HeckeCoincidence.exits hd r,
          full P (g_base * matrixAt w ((idx.symm e.1).out.val * glHecke w n j)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun e _ => hval _
  dsimp only [d, hd, idx, r] at hsum_ex
  have hsat :
      (∑ᶠ x ∈ MulAction.orbit (maximalCompact n w)
          (QuotientGroup.mk (heckeMatrix (n := n) ϖ j) : LocalGL w n ⧸ maximalCompact n w),
        full P (g_base * matrixAt w x.out)) =
      (√(w.asIdeal.absNorm : ℝ) : ℝ) ^ (j * (n - j)) *
        (∑ s ∈ Finset.univ.powersetCard j, ∏ i ∈ s, param P w i) *
        full P g_base :=
    (hasSatake P vBad).hecke ϖ hϖ j lo hj g_base
  rw [hsum_ex, ← hright_ex, hsat, hbase]
  ring

theorem glLeftExtend_marked_exits_satake {bad : Finset Place} (P : LocalPolyFamily n bad)
    (v : Site (away bad)) (ϖ : (LocalField (placeSpectrum ℚ v.val))ˣ)
    (hϖ : Valued.v ϖ.1 = WithZero.exp (-1 : ℤ)) (j : ℕ) (lo : 1 ≤ j) (hj : j ≤ n)
    (g : GL (Fin n) 𝔸[ℚ]) :
    let w := placeSpectrum ℚ v.val
    let _ : Fintype (Sheets (glK w n) (glHecke w n j)) := localSheetsGLFintype w n j hj
    let d := Fintype.card (Sheets (glK w n) (glHecke w n j))
    let hd : 0 < d := Fintype.card_pos
    let idx := Fintype.equivFin (Sheets (glK w n) (glHecke w n j))
    let r : Fin d × Fin d := (⟨0, hd⟩, ⟨0, hd⟩)
    (∑ e ∈ HeckeCoincidence.exits hd r,
        glLeftExtend (markedGLProfile P)
          (g * matrixAt w ((idx.symm e.1).out.val * glHecke w n j))) =
      (√(w.asIdeal.absNorm : ℝ) : ℝ) ^ (j * (n - j)) *
        (∑ s ∈ Finset.univ.powersetCard j, ∏ i ∈ s, param P w i) *
        glLeftExtend (markedGLProfile P) g := by
  intro w _ d hd idx r
  have hex := (hecke_orbit_eq_exits (n := n) w j hj ϖ hϖ
    (fun y => glLeftExtend (markedGLProfile P) (g * matrixAt w y))
    (fun y k hk => by
      rw [_root_.map_mul (matrixAt w), ← mul_assoc]
      exact glLeftExtend_marked_unramified P w k ((SetLike.ext_iff.mp (compact_eq w n) k).mpr hk)
        (g * matrixAt w y))).1
  exact hex.symm.trans ((glLeftExtend_marked_hasSatake P v).hecke ϖ hϖ j lo hj g)

theorem glLeftExtend_marked_shear_zero {bad : Finset Place} (P : LocalPolyFamily n bad)
    (k : ℕ) (lo : 0 < k) (hi : k < n) (r : ℚ)
    (hr : (algebraMap ℚ 𝔸ᶠ[ℚ] r) markedPrime ∉ LocalInt markedPrime) :
    glLeftExtend (markedGLProfile P) (unipFinite (n := n) k r) = 0 := by
  rw [glLeftExtend, unipFinite, arch_finiteAdeleGL, ratFactor_one, map_one, inv_one, one_mul,
    finite_finiteAdeleGL, markedGLProfile]
  have hnot : projGLAt n markedPrime
      (ratFinite n (unipotent k fun i j => if i.val = 0 ∧ j.val = k then r else 0)) ∉
      glK markedPrime n := by
    intro hmem
    have hent := hmem.1 ⟨0, lo.trans hi⟩ ⟨k, hi⟩
    rw [projGLAt_apply] at hent
    change (algebraMap ℚ 𝔸ᶠ[ℚ] ((unipotent k fun i j : Fin n =>
        if i.val = 0 ∧ j.val = k then r else 0).val ⟨0, lo.trans hi⟩ ⟨k, hi⟩)) markedPrime ∈
      LocalInt markedPrime at hent
    have h0k : ((unipotent k fun i j : Fin n =>
        if i.val = 0 ∧ j.val = k then r else 0).val ⟨0, lo.trans hi⟩ ⟨k, hi⟩) = r := by
      have hne : (⟨0, lo.trans hi⟩ : Fin n) ≠ ⟨k, hi⟩ := by
        intro h
        exact lo.ne (congrArg Fin.val h)
      unfold RamanujanBound.Statement.unipotent
      simp only [Matrix.add_apply, Matrix.one_apply_ne hne, Matrix.of_apply, zero_add]
      split_ifs <;> simp_all
    rw [h0k] at hent
    exact hr hent
  rw [keepGL, if_neg hnot, zero_mul]

theorem glLeftExtend_marked_shear_half {bad : Finset Place} (P : LocalPolyFamily n bad)
    (k : ℕ) (lo : 0 < k) (hi : k < n) :
    glLeftExtend (markedGLProfile P) (unipFinite (n := n) k (1 / 2)) = 0 ∧
      glLeftExtend (markedGLProfile P) (unipFinite (n := n) k (1 / 2)) ≠
        glLeftExtend (markedGLProfile P) (1 : GL (Fin n) 𝔸[ℚ]) := by
  have hz := glLeftExtend_marked_shear_zero P k lo hi (1 / 2) half_not_localInt
  refine ⟨hz, ?_⟩
  rw [hz, glLeftExtend_marked_one P]
  exact zero_ne_one

theorem glLeftExtend_marked_surface {A : Surface.Variety} [CategoryTheory.GrpObj A]
    [AlgebraicGeometry.IsProper A.hom] [AlgebraicGeometry.GeometricallyIntegral A.hom] :
    ∃ (M : Model A) (bad : Finset Place) (φ : GL (Fin 4) 𝔸[ℚ] → ℂ)
      (α : LocalHecke.Prime → Fin 4 → ℂ),
      φ 1 = 1 ∧
      (∀ (γ : GL (Fin 4) ℚ) (g : GL (Fin 4) 𝔸[ℚ]), φ (ratAdele 4 γ * g) = φ g) ∧
      (∀ k, 0 < k → k < 4 → ∀ r : ℚ,
        (algebraMap ℚ 𝔸ᶠ[ℚ] r) markedPrime ∉ LocalInt markedPrime →
        φ (unipFinite (n := 4) k r) = 0 ∧ φ (unipFinite (n := 4) k r) ≠ φ 1) ∧
      (∀ u ∉ excluded (away bad), HasSatake u φ (α u)) ∧
      (∀ (v : Site (away bad)) (ϖ : (LocalField (placeSpectrum ℚ v.val))ˣ)
          (_ : Valued.v ϖ.1 = WithZero.exp (-1 : ℤ)) (j : ℕ) (_ : 1 ≤ j) (hj : j ≤ 4)
          (g : GL (Fin 4) 𝔸[ℚ]),
        let w := placeSpectrum ℚ v.val
        let _ : Fintype (Sheets (glK w 4) (glHecke w 4 j)) := localSheetsGLFintype w 4 j hj
        let d := Fintype.card (Sheets (glK w 4) (glHecke w 4 j))
        let hd : 0 < d := Fintype.card_pos
        let idx := Fintype.equivFin (Sheets (glK w 4) (glHecke w 4 j))
        let r : Fin d × Fin d := (⟨0, hd⟩, ⟨0, hd⟩)
        (∑ e ∈ HeckeCoincidence.exits hd r,
            φ (g * matrixAt w ((idx.symm e.1).out.val * glHecke w 4 j))) =
          (√(w.asIdeal.absNorm : ℝ) : ℝ) ^ (j * (4 - j)) *
            (∑ s ∈ Finset.univ.powersetCard j, ∏ i ∈ s, α w i) * φ g) ∧
      ∀ v : Site bad,
        let u := placeSpectrum ℚ v.val
        let R := decoded u (α u)
        R = surfaceEulerPoly M v ∧
        R.eval 1 = ((fibre M v.val).one : ℂ) ∧
        R.eval 1 * R.eval (-1) = ((fibre M v.val).two : ℂ) := by
  obtain ⟨M, _⟩ := PointCounts.pointed_model A
  obtain ⟨bad, _⟩ := PointCounts.smooth_places M
  let Q := twist (surfacePolyFamily M bad)
  refine ⟨M, bad, glLeftExtend (markedGLProfile Q), param Q,
    glLeftExtend_marked_one Q, glLeftExtend_marked_left Q,
    fun k lo hi r hr => ?_, fun u hu => ?_, fun v ϖ hϖ j lo hj g => ?_, fun v => ?_⟩
  · have hz := glLeftExtend_marked_shear_zero Q k lo hi r hr
    refine ⟨hz, ?_⟩
    rw [hz, glLeftExtend_marked_one Q]
    exact zero_ne_one
  · let x : Place := ⟨u.asIdeal, u.isMaximal⟩
    have hx : x ∉ away bad := fun h => hu (Finset.mem_image.mpr ⟨x, h, rfl⟩)
    exact glLeftExtend_marked_hasSatake Q (site x hx)
  · exact glLeftExtend_marked_exits_satake Q v ϖ hϖ j lo hj g
  · have hrec : decoded (placeSpectrum ℚ v.val) (param Q (placeSpectrum ℚ v.val)) =
        surfaceEulerPoly M v := recover_quartic M v
    obtain ⟨c1, c2⟩ := surfaceEulerPoly_pointCounts M v
    exact ⟨hrec, hrec ▸ c1, hrec ▸ c2⟩

end MarkedShear

section SimpleQuotient

/-- A simple algebraic quotient of the right regular `ℂ[GL_n(𝔸[ℚ])]` translates generated
by `φ`: right-unramified at every prime and acting by the `HeckeCoincidence.exits`-filtered
Satake scalars outside `away bad` (the `GL_n` counterpart of `Scalar.Betti.realizes`). -/
def glRealizes {n : ℕ} (bad : Finset Place) (φ : GL (Fin n) 𝔸[ℚ] → ℂ)
    (α : LocalHecke.Prime → Fin n → ℂ) (J : Ideal (Operators ℂ (GL (Fin n) 𝔸[ℚ]))) : Prop :=
  relations (rightRegular (GL (Fin n) 𝔸[ℚ])) φ ≤ J ∧
  IsSimpleModule (Operators ℂ (GL (Fin n) 𝔸[ℚ])) (Constituent J) ∧
  J.mkQ 1 ≠ 0 ∧
  (∀ w : LocalHecke.Prime, ∀ k ∈ maximalCompact n w,
    atom ℂ (matrixAt w k) • J.mkQ 1 = J.mkQ 1) ∧
  ∀ (v : Site (away bad)) (ϖ : (LocalField (placeSpectrum ℚ v.val))ˣ),
    Valued.v ϖ.1 = WithZero.exp (-1 : ℤ) → ∀ j, 1 ≤ j → ∀ hj : j ≤ n,
      let w := placeSpectrum ℚ v.val
      let _ : Fintype (Sheets (glK w n) (glHecke w n j)) := localSheetsGLFintype w n j hj
      let d := Fintype.card (Sheets (glK w n) (glHecke w n j))
      let hd : 0 < d := Fintype.card_pos
      let idx := Fintype.equivFin (Sheets (glK w n) (glHecke w n j))
      let r : Fin d × Fin d := (⟨0, hd⟩, ⟨0, hd⟩)
      let lam : ℂ := (√(w.asIdeal.absNorm : ℝ) : ℝ) ^ (j * (n - j)) *
        (∑ s ∈ Finset.univ.powersetCard j, ∏ i ∈ s, α w i)
      (∑ e ∈ HeckeCoincidence.exits hd r,
          atom ℂ (matrixAt w ((idx.symm e.1).out.val * glHecke w n j))) • J.mkQ 1 =
        (algebraMap ℂ (Operators ℂ (GL (Fin n) 𝔸[ℚ])) lam) • J.mkQ 1

private lemma lift_atom_sum {G : Type} [Group G] {V : Type} [AddCommGroup V] [Module ℂ V]
    (π : G →* Module.End ℂ V) {ι : Type} (s : Finset ι) (f : ι → G) (v : V) :
    MonoidAlgebra.lift ℂ (Module.End ℂ V) G π (∑ i ∈ s, atom ℂ (f i)) v =
      ∑ i ∈ s, π (f i) v := by
  rw [map_sum, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun i _ => by rw [atom, MonoidAlgebra.lift_of]

theorem glLeftExtend_marked_realizes {n : ℕ} {bad : Finset Place} (P : LocalPolyFamily n bad) :
    ∃ J : Ideal (Operators ℂ (GL (Fin n) 𝔸[ℚ])),
      glRealizes bad (glLeftExtend (markedGLProfile P)) (param P) J := by
  let φ := glLeftExtend (markedGLProfile P)
  let π := rightRegular (GL (Fin n) 𝔸[ℚ])
  have hnz : φ ≠ 0 := fun hz =>
    one_ne_zero ((glLeftExtend_marked_one P).symm.trans (congrFun hz 1))
  obtain ⟨J, hle, hsimple, h1⟩ := simple_quotient π φ hnz
  refine ⟨J, hle, hsimple, h1, ?_, ?_⟩
  · intro w k hk
    have heq := operator_relation π φ hle (atom ℂ (matrixAt w k)) 1 (by
      rw [atom, MonoidAlgebra.lift_of, map_one, Module.End.one_apply]
      funext g
      exact glLeftExtend_marked_unramified P w k hk g)
    simpa only [one_smul] using heq
  · intro v ϖ hϖ j lo hj w _ d hd idx r lam
    have heq := operator_relation π φ hle
      (∑ e ∈ HeckeCoincidence.exits hd r,
        atom ℂ (matrixAt w ((idx.symm e.1).out.val * glHecke w n j)))
      (algebraMap ℂ (Operators ℂ (GL (Fin n) 𝔸[ℚ])) lam) (by
        rw [lift_atom_sum]
        funext g
        have hsat := glLeftExtend_marked_exits_satake P v ϖ hϖ j lo hj g
        have hrhs :
            MonoidAlgebra.lift ℂ (Module.End ℂ (GL (Fin n) 𝔸[ℚ] → ℂ)) (GL (Fin n) 𝔸[ℚ]) π
              (algebraMap ℂ (Operators ℂ (GL (Fin n) 𝔸[ℚ])) lam) φ g = lam * φ g := by
          rw [Algebra.algebraMap_eq_smul_one, map_smul, map_one, LinearMap.smul_apply,
            Module.End.one_apply, Pi.smul_apply, smul_eq_mul]
        rw [hrhs, Finset.sum_apply]
        exact hsat)
    exact heq

theorem glLeftExtend_marked_surface_realizes {A : Surface.Variety} [CategoryTheory.GrpObj A]
    [AlgebraicGeometry.IsProper A.hom] [AlgebraicGeometry.GeometricallyIntegral A.hom] :
    ∃ (M : Model A) (bad : Finset Place) (φ : GL (Fin 4) 𝔸[ℚ] → ℂ)
      (α : LocalHecke.Prime → Fin 4 → ℂ) (J : Ideal (Operators ℂ (GL (Fin 4) 𝔸[ℚ]))),
      CompleteSurvival.{0, 0} (allDownGL (twist (surfacePolyFamily M bad))) ∧
      φ 1 = 1 ∧
      LinearIndependent ℂ (fun _ : Unit => φ) ∧
      (∀ (γ : GL (Fin 4) ℚ) (g : GL (Fin 4) 𝔸[ℚ]), φ (ratAdele 4 γ * g) = φ g) ∧
      (∀ k, 0 < k → k < 4 → ∀ r : ℚ,
        (algebraMap ℚ 𝔸ᶠ[ℚ] r) markedPrime ∉ LocalInt markedPrime →
        φ (unipFinite (n := 4) k r) = 0 ∧ φ (unipFinite (n := 4) k r) ≠ φ 1) ∧
      (∀ u ∉ excluded (away bad), HasSatake u φ (α u)) ∧
      glRealizes bad φ α J ∧
      ∀ v : Site bad,
        let u := placeSpectrum ℚ v.val
        let R := decoded u (α u)
        R = surfaceEulerPoly M v ∧
        R.eval 1 = ((fibre M v.val).one : ℂ) ∧
        R.eval 1 * R.eval (-1) = ((fibre M v.val).two : ℂ) := by
  obtain ⟨M, _⟩ := PointCounts.pointed_model A
  obtain ⟨bad, _⟩ := PointCounts.smooth_places M
  let Q := twist (surfacePolyFamily M bad)
  obtain ⟨hsurv, _⟩ := allDownGL_survival Q
  obtain ⟨J, hreal⟩ := glLeftExtend_marked_realizes Q
  have hnz : glLeftExtend (markedGLProfile Q) ≠ 0 := fun hz =>
    one_ne_zero ((glLeftExtend_marked_one Q).symm.trans (congrFun hz 1))
  refine ⟨M, bad, glLeftExtend (markedGLProfile Q), param Q, J, hsurv,
    glLeftExtend_marked_one Q, (linearIndependent_subsingleton_index_iff _).mpr (fun _ => hnz),
    glLeftExtend_marked_left Q, fun k lo hi r hr => ?_, fun u hu => ?_, hreal, fun v => ?_⟩
  · have hz := glLeftExtend_marked_shear_zero Q k lo hi r hr
    refine ⟨hz, ?_⟩
    rw [hz, glLeftExtend_marked_one Q]
    exact zero_ne_one
  · let x : Place := ⟨u.asIdeal, u.isMaximal⟩
    have hx : x ∉ away bad := fun h => hu (Finset.mem_image.mpr ⟨x, h, rfl⟩)
    exact glLeftExtend_marked_hasSatake Q (site x hx)
  · have hrec : decoded (placeSpectrum ℚ v.val) (param Q (placeSpectrum ℚ v.val)) =
        surfaceEulerPoly M v := recover_quartic M v
    obtain ⟨c1, c2⟩ := surfaceEulerPoly_pointCounts M v
    exact ⟨hrec, hrec ▸ c1, hrec ▸ c2⟩

end SimpleQuotient

section ExactFiniteClearing

variable {n : ℕ}

private def ratAt (w : LocalHecke.Prime) : GL (Fin n) ℚ →* LocalGL w n :=
  GeneralLinearGroup.map (algebraMap ℚ (LocalField w))

private lemma projGLAt_ratFinite (w : LocalHecke.Prime) (γ : GL (Fin n) ℚ) :
    projGLAt n w (ratFinite n γ) = ratAt w γ := by
  apply Units.ext; apply Matrix.ext; intro i j; rfl

private lemma det_upper_unit_inv_mem {R : Type*} [CommRing R] {M : Matrix (Fin n) (Fin n) R}
    (hup : ∀ i j : Fin n, j < i → M i j = 0) :
    M.det = ∏ i : Fin n, M i i := by
  have hu : M.IsUpperTriangular := fun i j hij => hup i j hij
  exact Matrix.det_of_isUpperTriangular hu

private lemma glK_mem_of_upper_unit (w : LocalHecke.Prime) {M : LocalGL w n}
    (hup : ∀ i j : Fin n, j < i → M.val i j = 0)
    (hdiag : ∀ i : Fin n, M.val i i ∈ LocalInt w ∧ (M.val i i)⁻¹ ∈ LocalInt w)
    (hent : ∀ i j : Fin n, M.val i j ∈ LocalInt w) :
    M ∈ glK w n := by
  refine ⟨hent, ?_⟩
  have hdet : M.val.det = ∏ i : Fin n, M.val i i := det_upper_unit_inv_mem hup
  have hdet_ne : M.val.det ≠ 0 :=
    left_ne_zero_of_mul (by rw [← Matrix.det_mul, M.val_inv, Matrix.det_one]; exact one_ne_zero)
  have hdet_inv : (M.val.det)⁻¹ ∈ LocalInt w := by
    rw [hdet, ← Finset.prod_inv_distrib]
    exact prod_mem fun i _ => (hdiag i).2
  have hinv_eq : M.inv = (M.val.det)⁻¹ • M.val.adjugate := by
    have hmul : M.val * ((M.val.det)⁻¹ • M.val.adjugate) = 1 := by
      rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, inv_mul_cancel₀ hdet_ne, one_smul]
    have h1 := congrArg (M.inv * ·) hmul
    rw [← Matrix.mul_assoc, M.inv_val, one_mul, Matrix.mul_one] at h1
    exact h1.symm
  have hadj (i j : Fin n) : M.val.adjugate i j ∈ LocalInt w := by
    rw [Matrix.adjugate_apply, Matrix.det_apply]
    refine sum_mem fun σ _ => ?_
    rw [Units.smul_def]
    refine zsmul_mem (prod_mem fun k _ => ?_) _
    rw [Matrix.updateRow_apply]
    split_ifs with hkj
    · rw [Pi.single_apply]
      split_ifs <;> [exact one_mem _; exact zero_mem _]
    · exact hent (σ k) k
  intro i j
  rw [hinv_eq, Matrix.smul_apply, smul_eq_mul]
  exact mul_mem hdet_inv (hadj i j)

private lemma upper_unit_inv {F : Type*} [Field F] {M : GL (Fin n) F}
    (hup : ∀ i j : Fin n, j < i → M.val i j = 0)
    (hdiag : ∀ i : Fin n, M.val i i = 1) :
    (∀ i j : Fin n, j < i → M.inv i j = 0) ∧ (∀ i : Fin n, M.inv i i = 1) := by
  have hbelow : ∀ r : ℕ, ∀ i j : Fin n, n - r ≤ i.val → j < i → M.inv i j = 0 := by
    intro r
    induction r with
    | zero =>
      intro i _ hi _
      omega
    | @succ r ih =>
      intro i j hi hji
      have hne : i ≠ j := hji.ne'
      have hmn : (M.val * M.inv) i j = 0 := by
        rw [M.val_inv, Matrix.one_apply_ne hne]
      rw [Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hmn
      have hsum0 : ∑ l ∈ Finset.univ.erase i, M.val i l * M.inv l j = 0 := by
        refine Finset.sum_eq_zero fun l hl => ?_
        have hli : l ≠ i := (Finset.mem_erase.mp hl).1
        rcases hli.lt_or_gt with hlt | hgt
        · rw [hup i l hlt, zero_mul]
        · have hl_ge : n - r ≤ l.val := by
            have : i.val < l.val := hgt
            omega
          rw [ih l j hl_ge (hji.trans hgt), mul_zero]
      rw [hdiag i, one_mul, hsum0, add_zero] at hmn
      exact hmn
  have hup_inv : ∀ i j : Fin n, j < i → M.inv i j = 0 :=
    fun i j hij => hbelow n i j (by omega) hij
  refine ⟨hup_inv, fun i => ?_⟩
  have hmn : (M.val * M.inv) i i = 1 := by
    rw [M.val_inv, Matrix.one_apply_eq]
  rw [Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hmn
  have hsum0 : ∑ l ∈ Finset.univ.erase i, M.val i l * M.inv l i = 0 := by
    refine Finset.sum_eq_zero fun l hl => ?_
    have hli : l ≠ i := (Finset.mem_erase.mp hl).1
    rcases hli.lt_or_gt with hlt | hgt
    · rw [hup i l hlt, zero_mul]
    · rw [hup_inv l i hgt, mul_zero]
  rw [hdiag i, one_mul, hsum0, add_zero] at hmn
  exact hmn

private lemma single_approx_int (w : LocalHecke.Prime) (y : LocalField w) :
    ∃ r : ℚ, (y - algebraMap ℚ (LocalField w) r ∈ LocalInt w) ∧
      (∀ v : LocalHecke.Prime, v ≠ w → algebraMap ℚ (LocalField v) r ∈ LocalInt v) := by
  let x : 𝔸ᶠ[ℚ] := (adeleAt (E := ℚ) w y).2
  have hx (u : LocalHecke.Prime) :
      x u = (RestrictedProduct.single (fun z : LocalHecke.Prime => LocalInt z) w y) u := rfl
  obtain ⟨r, hr⟩ := exists_rat_sub_mem_intSubring x
  refine ⟨r, ?_, ?_⟩
  · have hw := hr w
    change x w - algebraMap ℚ (LocalField w) r ∈ LocalInt w at hw
    rwa [hx w, RestrictedProduct.single_eq_same] at hw
  · intro v hvw
    have hv := hr v
    change x v - algebraMap ℚ (LocalField v) r ∈ LocalInt v at hv
    rw [hx v, RestrictedProduct.single_eq_of_ne _ _ hvw, zero_sub] at hv
    simpa using neg_mem hv

private lemma single_prime_clear_unip (w : LocalHecke.Prime) (V : LocalGL w n)
    (hup : ∀ i j : Fin n, j < i → V.val i j = 0)
    (hdiag : ∀ i : Fin n, V.val i i = 1) :
    ∃ γ : GL (Fin n) ℚ, ratAt w γ * V ∈ glK w n ∧ ∀ v ≠ w, ratAt v γ ∈ glK v n := by
  let pw : ℕ := Rat.HeightOneSpectrum.natGenerator w
  have hpw_val : Valued.v (pw : LocalField w) = WithZero.exp (-1 : ℤ) :=
    Betti.Central.gen_val w
  have hpw_loc_ne : (pw : LocalField w) ≠ 0 := by
    have hv : Valued.v (pw : LocalField w) ≠ 0 := by rw [hpw_val]; exact WithZero.exp_ne_zero
    exact fun h => hv (by rw [h, map_zero])
  have hpw_ord : ord w (pw : LocalField w) = 1 := by
    simp [ord, hpw_val]
  let expNeed : Fin n × Fin n → ℕ := fun p =>
    if V.val p.1 p.2 = 0 then 0 else Int.toNat (-ord w (V.val p.1 p.2))
  let m : ℕ := Finset.univ.sup expNeed
  have hmulV (i j : Fin n) : (pw : LocalField w) ^ m * V.val i j ∈ LocalInt w := by
    by_cases hv : V.val i j = 0
    · rw [hv, mul_zero]; exact zero_mem _
    · have hne : (pw : LocalField w) ^ m * V.val i j ≠ 0 :=
        mul_ne_zero (pow_ne_zero m hpw_loc_ne) hv
      rw [mem_int_iff_ord_nonneg w hne, ord_mul w (pow_ne_zero m hpw_loc_ne) hv]
      have hpow_ord : ord w ((pw : LocalField w) ^ m) = (m : ℤ) := by
        induction m with
        | zero => simp [ord_one]
        | succ k ih =>
          rw [pow_succ, ord_mul w (pow_ne_zero k hpw_loc_ne) hpw_loc_ne, ih, hpw_ord]
          push_cast; ring
      rw [hpow_ord]
      have hle : expNeed (i, j) ≤ m := Finset.le_sup (Finset.mem_univ (i, j))
      dsimp [expNeed] at hle
      rw [if_neg hv] at hle
      omega
  obtain ⟨hinv_up, hinv_diag⟩ := upper_unit_inv hup hdiag
  let approx (i j : Fin n) : ℚ :=
    (single_approx_int w ((pw : LocalField w) ^ (-(m : ℤ)) * V.inv i j)).choose
  have happrox_w (i j : Fin n) :
      (pw : LocalField w) ^ (-(m : ℤ)) * V.inv i j -
        algebraMap ℚ (LocalField w) (approx i j) ∈ LocalInt w :=
    (single_approx_int w ((pw : LocalField w) ^ (-(m : ℤ)) * V.inv i j)).choose_spec.1
  have happrox_else (i j : Fin n) (v : LocalHecke.Prime) (hvw : v ≠ w) :
      algebraMap ℚ (LocalField v) (approx i j) ∈ LocalInt v :=
    (single_approx_int w ((pw : LocalField w) ^ (-(m : ℤ)) * V.inv i j)).choose_spec.2 v hvw
  let q : Fin n → Fin n → ℚ := fun i j =>
    if i = j then 1 else if i < j then (pw : ℚ) ^ m * approx i j else 0
  let Qmat : Matrix (Fin n) (Fin n) ℚ := Matrix.of q
  have hQ_up : ∀ i j : Fin n, j < i → Qmat i j = 0 := by
    intro i j hij
    change q i j = 0
    simp [q, hij.ne', hij.not_gt]
  have hQ_diag : ∀ i : Fin n, Qmat i i = 1 := fun i => by simp [Qmat, q]
  have hQ_det : Qmat.det = 1 := by
    rw [det_upper_unit_inv_mem hQ_up]
    exact Finset.prod_eq_one fun i _ => hQ_diag i
  let γ : GL (Fin n) ℚ :=
    ⟨Qmat, Qmat.adjugate, by rw [Matrix.mul_adjugate, hQ_det, one_smul],
      by rw [Matrix.adjugate_mul, hQ_det, one_smul]⟩
  refine ⟨γ, ?_, ?_⟩
  · have hE_fac (i j : Fin n) : ∃ e : LocalField w, e ∈ LocalInt w ∧
        (ratAt w γ).val i j - V.inv i j = (pw : LocalField w) ^ m * e := by
      rcases lt_trichotomy i j with hij | rfl | hji
      · refine ⟨algebraMap ℚ (LocalField w) (approx i j) -
            (pw : LocalField w) ^ (-(m : ℤ)) * V.inv i j, ?_, ?_⟩
        · simpa only [neg_sub] using neg_mem (happrox_w i j)
        · change algebraMap ℚ (LocalField w) (q i j) - V.inv i j = _
          simp only [q, hij.ne, ↓reduceIte, hij, map_mul, map_pow, map_natCast, mul_sub]
          rw [← mul_assoc, ← zpow_natCast, ← zpow_add₀ hpw_loc_ne]
          simp
      · refine ⟨0, zero_mem _, ?_⟩
        change algebraMap ℚ (LocalField w) (q i i) - V.inv i i = _
        simp only [q, ↓reduceIte, map_one, hinv_diag, sub_self, mul_zero]
      · refine ⟨0, zero_mem _, ?_⟩
        change algebraMap ℚ (LocalField w) (q i j) - V.inv i j = _
        simp only [q, hji.ne', hji.not_gt, ↓reduceIte, map_zero, hinv_up i j hji, sub_self,
          mul_zero]
    choose e he_mem he_eq using hE_fac
    have hprod_up : ∀ i j : Fin n, j < i → (ratAt w γ * V).val i j = 0 := by
      intro i j hij
      rw [Units.val_mul, Matrix.mul_apply]
      refine Finset.sum_eq_zero fun l _ => ?_
      rcases lt_or_ge l i with hlt | hge
      · have h0 : (ratAt w γ).val i l = algebraMap ℚ (LocalField w) (Qmat i l) := rfl
        rw [h0, hQ_up i l hlt, map_zero, zero_mul]
      · rw [hup l j (hij.trans_le hge), mul_zero]
    have hprod_diag : ∀ i : Fin n, (ratAt w γ * V).val i i = 1 := by
      intro i
      rw [Units.val_mul, Matrix.mul_apply, Finset.sum_eq_single i]
      · have h0 : (ratAt w γ).val i i = algebraMap ℚ (LocalField w) (Qmat i i) := rfl
        rw [h0, hQ_diag i, map_one, hdiag i, mul_one]
      · intro l _ hli
        rcases hli.lt_or_gt with hlt | hgt
        · have h0 : (ratAt w γ).val i l = algebraMap ℚ (LocalField w) (Qmat i l) := rfl
          rw [h0, hQ_up i l hlt, map_zero, zero_mul]
        · rw [hup l i hgt, mul_zero]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    have hprod_ent (i j : Fin n) : (ratAt w γ * V).val i j ∈ LocalInt w := by
      rw [Units.val_mul, Matrix.mul_apply]
      have hsub : (∑ l, (ratAt w γ).val i l * V.val l j) =
          (∑ l, V.inv i l * V.val l j) + ∑ l, (pw : LocalField w) ^ m * e i l * V.val l j := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun l _ => ?_
        have hl : (ratAt w γ).val i l = V.inv i l + (pw : LocalField w) ^ m * e i l :=
          eq_add_of_sub_eq' (he_eq i l)
        rw [hl, add_mul]
      rw [hsub]
      have h1 : (∑ l, V.inv i l * V.val l j) ∈ LocalInt w := by
        change (V.inv * V.val) i j ∈ LocalInt w
        rw [V.inv_val, Matrix.one_apply]
        split_ifs <;> [exact one_mem _; exact zero_mem _]
      refine add_mem h1 (sum_mem fun l _ => ?_)
      rw [show (pw : LocalField w) ^ m * e i l * V.val l j =
        e i l * ((pw : LocalField w) ^ m * V.val l j) by ring]
      exact mul_mem (he_mem i l) (hmulV l j)
    exact glK_mem_of_upper_unit w hprod_up
      (fun i => by rw [hprod_diag]; exact ⟨one_mem _, by rw [inv_one]; exact one_mem _⟩)
      hprod_ent
  · intro v hvw
    have hpw_v : (pw : LocalField v) ∈ LocalInt v := by
      rw [HeightOneSpectrum.mem_adicCompletionIntegers, Betti.Central.gen_else w v hvw]
    have hQ_v (i j : Fin n) : (ratAt v γ).val i j ∈ LocalInt v := by
      change algebraMap ℚ (LocalField v) (q i j) ∈ LocalInt v
      dsimp [q]
      split_ifs
      · rw [map_one]; exact one_mem _
      · rw [map_mul, map_pow, map_natCast]
        exact mul_mem (pow_mem hpw_v m) (happrox_else i j v hvw)
      · rw [map_zero]; exact zero_mem _
    exact glK_mem_of_upper_unit v
      (fun i j hij => by
        change algebraMap ℚ (LocalField v) (Qmat i j) = 0
        rw [hQ_up i j hij, map_zero])
      (fun i => by
        have h1 : (ratAt v γ).val i i = 1 := by
          change algebraMap ℚ (LocalField v) (Qmat i i) = 1
          rw [hQ_diag i, map_one]
        rw [h1]; exact ⟨one_mem _, by rw [inv_one]; exact one_mem _⟩)
      hQ_v

private lemma single_prime_clear_b (w : LocalHecke.Prime) (u : glB w n) :
    ∃ γ : GL (Fin n) ℚ, ratAt w γ * u.val ∈ glK w n ∧ ∀ v ≠ w, ratAt v γ ∈ glK v n := by
  have hu_up : ∀ i j : Fin n, j < i → u.val.val i j = 0 := u.property
  have hu_det : u.val.val.det = ∏ i : Fin n, u.val.val i i := det_upper_unit_inv_mem hu_up
  have hu_det_ne : u.val.val.det ≠ 0 :=
    left_ne_zero_of_mul (by rw [← Matrix.det_mul, u.val.val_inv, Matrix.det_one]; exact one_ne_zero)
  have hu_diag_ne (i : Fin n) : u.val.val i i ≠ 0 := by
    intro hz
    exact hu_det_ne (by rw [hu_det]; exact Finset.prod_eq_zero (Finset.mem_univ i) hz)
  let pw : ℚˣ := Betti.Central.globalPrime w
  let e : Fin n → ℤ := fun i => ord w (u.val.val i i)
  let d : Fin n → ℚˣ := fun i => pw ^ (-e i)
  let γ₁ : GL (Fin n) ℚ :=
    Units.map (diagonalRingHom (Fin n) ℚ).toMonoidHom (MulEquiv.piUnits.symm d)
  let U₁ : LocalGL w n := ratAt w γ₁ * u.val
  have hγ₁_diag (v : LocalHecke.Prime) (i j : Fin n) :
      (ratAt v γ₁).val i j = if i = j then algebraMap ℚ (LocalField v) (d i).val else 0 := by
    change algebraMap ℚ (LocalField v) (((diagonalRingHom (Fin n) ℚ)
      (MulEquiv.piUnits.symm d) : Matrix (Fin n) (Fin n) ℚ) i j) = _
    simp only [diagonalRingHom_apply, Matrix.diagonal_apply]
    split_ifs with hij
    · subst hij; rfl
    · simp
  have hU₁_up : ∀ i j : Fin n, j < i → U₁.val i j = 0 := by
    intro i j hij
    change (ratAt w γ₁ * u.val).val i j = 0
    rw [Units.val_mul, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [hγ₁_diag w i l]
    split_ifs with hil
    · subst hil; rw [hu_up i j hij, mul_zero]
    · rw [zero_mul]
  have hpw_val : Valued.v (algebraMap ℚ (LocalField w) pw.val) = WithZero.exp (-1 : ℤ) := by
    change Valued.v (algebraMap ℚ (LocalField w) (Rat.HeightOneSpectrum.natGenerator w : ℚ)) = _
    rw [map_natCast]
    exact Betti.Central.gen_val w
  have hU₁_diag_val (i : Fin n) : Valued.v (U₁.val i i) = 1 := by
    change Valued.v ((ratAt w γ₁ * u.val).val i i) = 1
    rw [Units.val_mul, Matrix.mul_apply, Finset.sum_eq_single i]
    · rw [hγ₁_diag w i i, if_pos rfl, map_mul]
      have hdv : Valued.v (algebraMap ℚ (LocalField w) (d i).val) = WithZero.exp (e i) := by
        dsimp [d]
        rw [Units.val_zpow_eq_zpow_val, map_zpow₀, map_zpow₀, hpw_val, ← WithZero.exp_zsmul]
        congr 1; simp
      rw [hdv, val_eq_exp_neg_ord w (hu_diag_ne i), ← WithZero.exp_add]
      simp [e]
    · intro l _ hli
      rw [hγ₁_diag w i l, if_neg hli.symm, zero_mul]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  have hU₁_diag_ne (i : Fin n) : U₁.val i i ≠ 0 := by
    have hv : Valued.v (U₁.val i i) ≠ 0 := by rw [hU₁_diag_val i]; exact one_ne_zero
    exact fun hz => hv (by rw [hz, map_zero])
  let D_unit : LocalGL w n := glDiag w fun i => Units.mk0 (U₁.val i i) (hU₁_diag_ne i)
  have hD_unit_mem : D_unit ∈ glK w n := by
    refine glK_mem_of_upper_unit w (fun i j hij => ?_) (fun i => ?_) (fun i j => ?_)
    · change (Matrix.diagonal fun a => U₁.val a a) i j = 0
      rw [Matrix.diagonal_apply_ne _ hij.ne']
    · have hdd : D_unit.val i i = U₁.val i i := by
        change (Matrix.diagonal fun a => U₁.val a a) i i = _
        rw [Matrix.diagonal_apply_eq]
      rw [hdd, HeightOneSpectrum.mem_adicCompletionIntegers,
        HeightOneSpectrum.mem_adicCompletionIntegers, map_inv₀, hU₁_diag_val i, inv_one]
      exact ⟨le_rfl, le_rfl⟩
    · change (Matrix.diagonal fun a => U₁.val a a) i j ∈ LocalInt w
      by_cases hij : i = j
      · subst hij
        rw [Matrix.diagonal_apply_eq, HeightOneSpectrum.mem_adicCompletionIntegers, hU₁_diag_val i]
      · rw [Matrix.diagonal_apply_ne _ hij]; exact zero_mem _
  let V : LocalGL w n := U₁ * D_unit⁻¹
  have hV_up : ∀ i j : Fin n, j < i → V.val i j = 0 := by
    intro i j hij
    change (U₁ * D_unit⁻¹).val i j = 0
    rw [Units.val_mul, Matrix.mul_apply, Finset.sum_eq_single j]
    · rw [hU₁_up i j hij, zero_mul]
    · intro l _ hlj
      have h0 : D_unit⁻¹.val l j = 0 := by
        change (Matrix.diagonal fun a => (U₁.val a a)⁻¹) l j = 0
        exact Matrix.diagonal_apply_ne _ hlj
      rw [h0, mul_zero]
    · intro hj; exact (hj (Finset.mem_univ j)).elim
  have hV_diag : ∀ i : Fin n, V.val i i = 1 := by
    intro i
    change (U₁ * D_unit⁻¹).val i i = 1
    rw [Units.val_mul, Matrix.mul_apply, Finset.sum_eq_single i]
    · have h0 : D_unit⁻¹.val i i = (U₁.val i i)⁻¹ := by
        change (Matrix.diagonal fun a => (U₁.val a a)⁻¹) i i = _
        rw [Matrix.diagonal_apply_eq]
      rw [h0, mul_inv_cancel₀ (hU₁_diag_ne i)]
    · intro l _ hli
      have h0 : D_unit⁻¹.val l i = 0 := by
        change (Matrix.diagonal fun a => (U₁.val a a)⁻¹) l i = 0
        exact Matrix.diagonal_apply_ne _ hli
      rw [h0, mul_zero]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  obtain ⟨γ₂, hγ₂_w, hγ₂_else⟩ := single_prime_clear_unip w V hV_up hV_diag
  refine ⟨γ₂ * γ₁, ?_, ?_⟩
  · have heq : ratAt w (γ₂ * γ₁) * u.val = (ratAt w γ₂ * V) * D_unit := by
      rw [map_mul, mul_assoc]
      change ratAt w γ₂ * U₁ = (ratAt w γ₂ * (U₁ * D_unit⁻¹)) * D_unit
      rw [mul_assoc (ratAt w γ₂), mul_assoc, inv_mul_cancel, mul_one]
    rw [heq]
    exact (glK w n).mul_mem hγ₂_w hD_unit_mem
  · intro v hvw
    have hpw_else : Valued.v (algebraMap ℚ (LocalField v) pw.val) = 1 := by
      change Valued.v (algebraMap ℚ (LocalField v) (Rat.HeightOneSpectrum.natGenerator w : ℚ)) = _
      rw [map_natCast]
      exact Betti.Central.gen_else w v hvw
    have hγ₁_v : ratAt v γ₁ ∈ glK v n := by
      refine glK_mem_of_upper_unit v
        (fun i j hij => by rw [hγ₁_diag v i j, if_neg hij.ne'])
        (fun i => ?_)
        (fun i j => by
          rw [hγ₁_diag v i j]
          split_ifs with hij
          · subst hij
            have hdv : Valued.v (algebraMap ℚ (LocalField v) (d i).val) = 1 := by
              dsimp [d]
              rw [Units.val_zpow_eq_zpow_val, map_zpow₀, map_zpow₀, hpw_else, _root_.one_zpow]
            exact (by rw [HeightOneSpectrum.mem_adicCompletionIntegers, hdv])
          · exact zero_mem _)
      rw [hγ₁_diag v i i, if_pos rfl]
      have hdv : Valued.v (algebraMap ℚ (LocalField v) (d i).val) = 1 := by
        dsimp [d]
        rw [Units.val_zpow_eq_zpow_val, map_zpow₀, map_zpow₀, hpw_else, _root_.one_zpow]
      exact ⟨by rw [HeightOneSpectrum.mem_adicCompletionIntegers, hdv],
        by rw [HeightOneSpectrum.mem_adicCompletionIntegers, map_inv₀, hdv, inv_one]⟩
    rw [map_mul]
    exact (glK v n).mul_mem (hγ₂_else v hvw) hγ₁_v

theorem finite_clear_integral (b : FiniteGL n) :
    ∃ γ : GL (Fin n) ℚ, ratFinite n γ * b ∈ integralLevelGL n := by
  have hfin : {w : LocalHecke.Prime | projGLAt n w b ∉ glK w n}.Finite :=
    Filter.eventually_cofinite.mp (projGLAt_eventually_glK b)
  let S : Finset LocalHecke.Prime := hfin.toFinset
  have hclear : ∀ T : Finset LocalHecke.Prime, ∀ x : FiniteGL n,
      (∀ w ∉ T, projGLAt n w x ∈ glK w n) →
      ∃ γ : GL (Fin n) ℚ, ratFinite n γ * x ∈ integralLevelGL n := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro x hx
      refine ⟨1, ?_⟩
      rw [map_one, one_mul]
      exact fun w => hx w (Finset.notMem_empty w)
    | @insert w T hw ih =>
      intro x hx
      obtain ⟨u, k, hdec⟩ := iwasawaGL w n (projGLAt n w x)
      obtain ⟨γ₁, hγ₁_w, hγ₁_else⟩ := single_prime_clear_b w u
      let x' := ratFinite n γ₁ * x
      have hx' (v : LocalHecke.Prime) (hv : v ∉ T) : projGLAt n v x' ∈ glK v n := by
        by_cases hvw : v = w
        · subst hvw
          rw [map_mul, projGLAt_ratFinite, hdec, ← mul_assoc]
          exact (glK v n).mul_mem hγ₁_w k.property
        · rw [map_mul, projGLAt_ratFinite]
          have hvT : v ∉ insert w T := fun hm =>
            (Finset.mem_insert.mp hm).elim hvw hv
          exact (glK v n).mul_mem (hγ₁_else v hvw) (hx v hvT)
      obtain ⟨γ₂, hγ₂⟩ := ih x' hx'
      refine ⟨γ₂ * γ₁, ?_⟩
      rw [map_mul, mul_assoc]
      exact hγ₂
  exact hclear S b (fun w hw => by
    by_contra hnot
    exact hw (hfin.mem_toFinset.mpr hnot))

def intFactor (b : FiniteGL n) : GL (Fin n) ℚ :=
  (finite_clear_integral b).choose

lemma intFactor_spec (b : FiniteGL n) :
    ratFinite n (intFactor b) * b ∈ integralLevelGL n :=
  (finite_clear_integral b).choose_spec

/-- Embed a local `glK w n` integral matrix into the global integral level `integralLevelGL n`. -/
def embedIntegralGL (n : ℕ) (w : LocalHecke.Prime) (u : glK w n) : integralLevelGL n :=
  ⟨embedGLAt n w u.val, (embedGLAt_mem_integralLevelGL n w u.val).mpr u.property⟩

private lemma integralLevelGL_eq_intSubring (n : ℕ) :
    (integralLevelGL n : Set (FiniteGL n)) =
      (⋂ (p : Fin n × Fin n), (fun b : FiniteGL n => b.val p.1 p.2) ⁻¹'
        (intSubring ℚ : Set 𝔸ᶠ[ℚ])) ∩
      (⋂ (p : Fin n × Fin n), (fun b : FiniteGL n => b.inv p.1 p.2) ⁻¹'
        (intSubring ℚ : Set 𝔸ᶠ[ℚ])) := by
  ext b
  simp only [SetLike.mem_coe, mem_integralLevelGL_iff, glK, Subgroup.mem_mk,
    Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage]
  constructor
  · intro hb
    refine ⟨fun p w => (hb w).1 p.1 p.2, fun p w => (hb w).2 p.1 p.2⟩
  · rintro ⟨hv, hi⟩ w
    exact ⟨fun i j => hv (i, j) w, fun i j => hi (i, j) w⟩

theorem integralLevelGL_isOpen (n : ℕ) : IsOpen (integralLevelGL n : Set (FiniteGL n)) := by
  rw [integralLevelGL_eq_intSubring n]
  refine IsOpen.inter ?_ ?_
  · refine isOpen_iInter_of_finite fun p => (intSubring_isOpen ℚ).preimage ?_
    exact Units.continuous_val.matrix_elem p.1 p.2
  · refine isOpen_iInter_of_finite fun p => (intSubring_isOpen ℚ).preimage ?_
    exact (Units.continuous_iff.mp continuous_id).2.matrix_elem p.1 p.2

/-- **Unified Adelic + Archimedean `GL_n(ℤ)` Extension**: lifts any joint function
`F : GL (Fin n) ℝ → integralLevelGL n → ℂ` to `GL (Fin n) 𝔸[ℚ]` via `finite_clear_integral`.
Handles unit (`S = ∅`, constant in `integralLevelGL n`) and non-unit (`S ≠ ∅`, nontrivial
finite-integral congruence level) uniformly, with `glIntExtend` as its unit edge case. -/
def glAdelicExtend {n : ℕ} (F : GL (Fin n) ℝ → integralLevelGL n → ℂ)
    (g : GL (Fin n) 𝔸[ℚ]) : ℂ :=
  F (ratArch n (intFactor (finite n g)) * arch n g)
    ⟨ratFinite n (intFactor (finite n g)) * finite n g, intFactor_spec (finite n g)⟩

/-- Exact `GL_n(ℤ)` reduction lift of any `GL_n(ℤ)`-left-invariant function `F : GL (Fin n) ℝ → ℂ`
to `GL (Fin n) 𝔸[ℚ]`: the everywhere-unramified (`S = ∅`) unit edge case of `glAdelicExtend`. -/
def glIntExtend (F : GL (Fin n) ℝ → ℂ) (g : GL (Fin n) 𝔸[ℚ]) : ℂ :=
  glAdelicExtend (fun a _ => F a) g

lemma glAdelicExtend_eq_of_clear {F : GL (Fin n) ℝ → integralLevelGL n → ℂ}
    (hZ : ∀ (γ : GL (Fin n) ℚ) (hγ : ratFinite n γ ∈ integralLevelGL n)
      (a : GL (Fin n) ℝ) (k : integralLevelGL n),
      F (ratArch n γ * a) (⟨ratFinite n γ, hγ⟩ * k) = F a k)
    {γ : GL (Fin n) ℚ} {g : GL (Fin n) 𝔸[ℚ]}
    (hclear : ratFinite n γ * finite n g ∈ integralLevelGL n) :
    glAdelicExtend F g =
      F (ratArch n γ * arch n g) ⟨ratFinite n γ * finite n g, hclear⟩ := by
  let η : GL (Fin n) ℚ := intFactor (finite n g) * γ⁻¹
  have hη : ratFinite n η ∈ integralLevelGL n := by
    have hmul : ratFinite n η =
        (ratFinite n (intFactor (finite n g)) * finite n g) *
          (ratFinite n γ * finite n g)⁻¹ := by
      rw [map_mul, map_inv, _root_.mul_inv_rev, mul_assoc, mul_inv_cancel_left]
    rw [hmul]
    exact (integralLevelGL n).mul_mem (intFactor_spec (finite n g))
      ((integralLevelGL n).inv_mem hclear)
  have harch : ratArch n (intFactor (finite n g)) * arch n g =
      ratArch n η * (ratArch n γ * arch n g) := by
    dsimp [η]
    rw [map_mul, map_inv, mul_assoc, inv_mul_cancel_left]
  have hfin : (⟨ratFinite n (intFactor (finite n g)) * finite n g,
        intFactor_spec (finite n g)⟩ : integralLevelGL n) =
      ⟨ratFinite n η, hη⟩ * ⟨ratFinite n γ * finite n g, hclear⟩ := by
    apply Subtype.ext
    dsimp [η]
    rw [map_mul, map_inv, mul_assoc, inv_mul_cancel_left]
  rw [glAdelicExtend, harch, hfin]
  exact hZ η hη (ratArch n γ * arch n g) ⟨ratFinite n γ * finite n g, hclear⟩

lemma glIntExtend_eq_of_clear {F : GL (Fin n) ℝ → ℂ}
    (hZ : ∀ γ : GL (Fin n) ℚ, ratFinite n γ ∈ integralLevelGL n →
      ∀ a : GL (Fin n) ℝ, F (ratArch n γ * a) = F a)
    {γ : GL (Fin n) ℚ} {g : GL (Fin n) 𝔸[ℚ]}
    (hclear : ratFinite n γ * finite n g ∈ integralLevelGL n) :
    glIntExtend F g = F (ratArch n γ * arch n g) :=
  glAdelicExtend_eq_of_clear (F := fun a _ => F a) (fun γ hγ a _ => hZ γ hγ a) hclear

private noncomputable def fstAdeleR : 𝔸[ℚ] →+* InfiniteAdeleRing ℚ :=
  RingHom.fst (InfiniteAdeleRing ℚ) 𝔸ᶠ[ℚ]

private noncomputable def sndAdeleR : 𝔸[ℚ] →+* 𝔸ᶠ[ℚ] :=
  RingHom.snd (InfiniteAdeleRing ℚ) 𝔸ᶠ[ℚ]

private def evFin (w : LocalHecke.Prime) : 𝔸ᶠ[ℚ] →+* LocalField w where
  toFun z := z w
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

private def pairMat {n : ℕ}
    (M : Matrix (Fin n) (Fin n) (InfiniteAdeleRing ℚ))
    (N : Matrix (Fin n) (Fin n) 𝔸ᶠ[ℚ]) : Matrix (Fin n) (Fin n) 𝔸[ℚ] :=
  Matrix.of fun i j => (M i j, N i j)

private lemma fst_pairMat {n : ℕ}
    (M : Matrix (Fin n) (Fin n) (InfiniteAdeleRing ℚ))
    (N : Matrix (Fin n) (Fin n) 𝔸ᶠ[ℚ]) (i j : Fin n) :
    fstAdeleR (pairMat M N i j) = M i j := rfl

private lemma snd_pairMat {n : ℕ}
    (M : Matrix (Fin n) (Fin n) (InfiniteAdeleRing ℚ))
    (N : Matrix (Fin n) (Fin n) 𝔸ᶠ[ℚ]) (i j : Fin n) :
    sndAdeleR (pairMat M N i j) = N i j := rfl

private lemma pairMat_mul {n : ℕ}
    (M₁ M₂ : Matrix (Fin n) (Fin n) (InfiniteAdeleRing ℚ))
    (N₁ N₂ : Matrix (Fin n) (Fin n) 𝔸ᶠ[ℚ]) :
    pairMat M₁ N₁ * pairMat M₂ N₂ = pairMat (M₁ * M₂) (N₁ * N₂) := by
  apply Matrix.ext; intro i j; apply Prod.ext
  · have h : fstAdeleR ((pairMat M₁ N₁ * pairMat M₂ N₂) i j) = (M₁ * M₂) i j := by
      rw [Matrix.mul_apply, Matrix.mul_apply, map_sum]
      exact Finset.sum_congr rfl fun l _ => by rw [map_mul, fst_pairMat, fst_pairMat]
    exact h
  · have h : sndAdeleR ((pairMat M₁ N₁ * pairMat M₂ N₂) i j) = (N₁ * N₂) i j := by
      rw [Matrix.mul_apply, Matrix.mul_apply, map_sum]
      exact Finset.sum_congr rfl fun l _ => by rw [map_mul, snd_pairMat, snd_pairMat]
    exact h

private lemma pairMat_one {n : ℕ} :
    pairMat (1 : Matrix (Fin n) (Fin n) (InfiniteAdeleRing ℚ))
      (1 : Matrix (Fin n) (Fin n) 𝔸ᶠ[ℚ]) = 1 := by
  apply Matrix.ext; intro i j; apply Prod.ext
  · have h : fstAdeleR (pairMat (1 : Matrix (Fin n) (Fin n) (InfiniteAdeleRing ℚ))
        (1 : Matrix (Fin n) (Fin n) 𝔸ᶠ[ℚ]) i j) =
        fstAdeleR ((1 : Matrix (Fin n) (Fin n) 𝔸[ℚ]) i j) := by
      rw [fst_pairMat]
      by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
    exact h
  · have h : sndAdeleR (pairMat (1 : Matrix (Fin n) (Fin n) (InfiniteAdeleRing ℚ))
        (1 : Matrix (Fin n) (Fin n) 𝔸ᶠ[ℚ]) i j) =
        sndAdeleR ((1 : Matrix (Fin n) (Fin n) 𝔸[ℚ]) i j) := by
      rw [snd_pairMat]
      by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
    exact h

private noncomputable def adeleProdGL {n : ℕ}
    (x : GL (Fin n) (InfiniteAdeleRing ℚ)) (y : GL (Fin n) 𝔸ᶠ[ℚ]) :
    GL (Fin n) 𝔸[ℚ] where
  val := pairMat x.val y.val
  inv := pairMat x.inv y.inv
  val_inv := by rw [pairMat_mul, x.val_inv, y.val_inv, pairMat_one]
  inv_val := by rw [pairMat_mul, x.inv_val, y.inv_val, pairMat_one]

private def archEmbed {n : ℕ} (a : GL (Fin n) ℝ) : GL (Fin n) 𝔸[ℚ] :=
  adeleProdGL (GeneralLinearGroup.map Cusp.ratInfRingEquiv.symm.toRingHom a) 1

private lemma arch_archEmbed (a : GL (Fin n) ℝ) : arch n (archEmbed a) = a := by
  apply Units.ext; apply Matrix.ext; intro i j
  exact Cusp.ratInfRingEquiv.apply_symm_apply (a.val i j)

private lemma finite_archEmbed (a : GL (Fin n) ℝ) : finite n (archEmbed a) = 1 := by
  apply Units.ext; apply Matrix.ext; intro i j; rfl

private lemma continuous_archEmbed : Continuous (archEmbed (n := n)) := by
  rw [Units.continuous_iff]
  refine ⟨continuous_matrix fun i j => ?_, continuous_matrix fun i j => ?_⟩
  · exact (Cusp.ratInfRingEquiv_symm_continuous.comp (Units.continuous_val.matrix_elem i j)).prodMk
      continuous_const
  · exact (Cusp.ratInfRingEquiv_symm_continuous.comp
      ((Units.continuous_iff.mp continuous_id).2.matrix_elem i j)).prodMk continuous_const

private lemma adeleProdGL_mul {n : ℕ}
    (x₁ x₂ : GL (Fin n) (InfiniteAdeleRing ℚ)) (y₁ y₂ : GL (Fin n) 𝔸ᶠ[ℚ]) :
    adeleProdGL x₁ y₁ * adeleProdGL x₂ y₂ = adeleProdGL (x₁ * x₂) (y₁ * y₂) := by
  apply Units.ext; rw [Units.val_mul]
  exact pairMat_mul x₁.val x₂.val y₁.val y₂.val

private def finiteEmbed {n : ℕ} (b : FiniteGL n) : GL (Fin n) 𝔸[ℚ] :=
  adeleProdGL 1 b

private lemma archEmbed_mul_finiteEmbed {n : ℕ} (g : GL (Fin n) 𝔸[ℚ]) :
    archEmbed (arch n g) * finiteEmbed (finite n g) = g := by
  rw [archEmbed, finiteEmbed, adeleProdGL_mul, mul_one, one_mul]
  apply Units.ext; apply Matrix.ext; intro i j; apply Prod.ext
  · exact Cusp.ratInfRingEquiv.symm_apply_apply (g.val i j).1
  · rfl

private lemma continuous_finiteEmbed {n : ℕ} : Continuous (finiteEmbed (n := n)) := by
  rw [Units.continuous_iff]
  refine ⟨continuous_matrix fun i j => ?_, continuous_matrix fun i j => ?_⟩
  · exact continuous_const.prodMk (Units.continuous_val.matrix_elem i j)
  · exact continuous_const.prodMk ((Units.continuous_iff.mp continuous_id).2.matrix_elem i j)

private lemma finite_finiteEmbed {n : ℕ} (b : FiniteGL n) : finite n (finiteEmbed b) = b := by
  apply Units.ext; apply Matrix.ext; intro i j; rfl

private lemma arch_finiteEmbed {n : ℕ} (b : FiniteGL n) : arch n (finiteEmbed b) = 1 := by
  apply Units.ext; apply Matrix.ext; intro i j
  change Cusp.ratInfRingEquiv ((1 : Matrix (Fin n) (Fin n) (InfiniteAdeleRing ℚ)) i j) =
    (1 : Matrix (Fin n) (Fin n) ℝ) i j
  by_cases hij : i = j <;> simp [Matrix.one_apply, hij]

private lemma continuous_arch {n : ℕ} : Continuous (arch n) := by
  have hval_c : Continuous (fun x : GL (Fin n) 𝔸[ℚ] => x.val) := Units.continuous_val
  have hinv_c : Continuous (fun x : GL (Fin n) 𝔸[ℚ] => x.inv) :=
    (Units.continuous_iff.mp continuous_id).2
  rw [Units.continuous_iff]
  refine ⟨continuous_matrix fun i j => ?_, continuous_matrix fun i j => ?_⟩
  · exact Cusp.ratInfRingEquiv_continuous.comp (continuous_fst.comp (hval_c.matrix_elem i j))
  · exact Cusp.ratInfRingEquiv_continuous.comp (continuous_fst.comp (hinv_c.matrix_elem i j))

private lemma continuous_finite {n : ℕ} : Continuous (finite n) := by
  have hval_c : Continuous (fun x : GL (Fin n) 𝔸[ℚ] => x.val) := Units.continuous_val
  have hinv_c : Continuous (fun x : GL (Fin n) 𝔸[ℚ] => x.inv) :=
    (Units.continuous_iff.mp continuous_id).2
  rw [Units.continuous_iff]
  refine ⟨continuous_matrix fun i j => ?_, continuous_matrix fun i j => ?_⟩
  · exact continuous_snd.comp (hval_c.matrix_elem i j)
  · exact continuous_snd.comp (hinv_c.matrix_elem i j)

theorem glAdelicExtend_ne_zero {F : GL (Fin n) ℝ → integralLevelGL n → ℂ}
    (hZ : ∀ (γ : GL (Fin n) ℚ) (hγ : ratFinite n γ ∈ integralLevelGL n)
      (a : GL (Fin n) ℝ) (k : integralLevelGL n),
      F (ratArch n γ * a) (⟨ratFinite n γ, hγ⟩ * k) = F a k)
    (hF : F ≠ 0) :
    glAdelicExtend F ≠ 0 := by
  obtain ⟨a, hFa⟩ := Function.ne_iff.mp hF
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hFa
  let gA : GL (Fin n) 𝔸[ℚ] := archEmbed a * finiteEmbed k.val
  have hcl : ratFinite n 1 * finite n gA ∈ integralLevelGL n := by
    have hf : finite n gA = k.val := by
      dsimp [gA]
      rw [map_mul (finite n), finite_archEmbed, one_mul, finite_finiteEmbed]
    rw [map_one, one_mul, hf]
    exact k.property
  have ha : arch n gA = a := by
    dsimp [gA]
    rw [map_mul (arch n), arch_archEmbed, arch_finiteEmbed, mul_one]
  have hf_sub : (⟨ratFinite n 1 * finite n gA, hcl⟩ : integralLevelGL n) = k := by
    apply Subtype.ext
    dsimp [gA]
    rw [map_one, one_mul, map_mul (finite n), finite_archEmbed, one_mul, finite_finiteEmbed]
  have hval : glAdelicExtend F gA = F a k := by
    rw [glAdelicExtend_eq_of_clear hZ hcl, map_one, one_mul, ha, hf_sub]
  intro hz
  exact hk (hval.symm.trans (congrFun hz gA))

theorem glIntExtend_ne_zero {F : GL (Fin n) ℝ → ℂ}
    (hZ : ∀ γ : GL (Fin n) ℚ, ratFinite n γ ∈ integralLevelGL n →
      ∀ a : GL (Fin n) ℝ, F (ratArch n γ * a) = F a)
    (hF : F ≠ 0) :
    glIntExtend F ≠ 0 :=
  glAdelicExtend_ne_zero (F := fun a _ => F a) (fun γ hγ a _ => hZ γ hγ a)
    (fun hz => hF (funext fun a => congrFun (congrFun hz a) 1))

theorem glAdelicExtend_left {F : GL (Fin n) ℝ → integralLevelGL n → ℂ}
    (hZ : ∀ (γ : GL (Fin n) ℚ) (hγ : ratFinite n γ ∈ integralLevelGL n)
      (a : GL (Fin n) ℝ) (k : integralLevelGL n),
      F (ratArch n γ * a) (⟨ratFinite n γ, hγ⟩ * k) = F a k)
    (η : GL (Fin n) ℚ) (g : GL (Fin n) 𝔸[ℚ]) :
    glAdelicExtend F (ratAdele n η * g) = glAdelicExtend F g := by
  let γ := intFactor (finite n g) * η⁻¹
  have hcl : ratFinite n γ * finite n (ratAdele n η * g) ∈ integralLevelGL n := by
    dsimp [γ]
    rw [map_mul (ratFinite n), map_inv, map_mul (finite n), finite_ratAdele,
      mul_assoc, inv_mul_cancel_left]
    exact intFactor_spec (finite n g)
  rw [glAdelicExtend_eq_of_clear hZ hcl, glAdelicExtend]
  have harch : ratArch n γ * arch n (ratAdele n η * g) =
      ratArch n (intFactor (finite n g)) * arch n g := by
    dsimp [γ]
    rw [map_mul (ratArch n), map_inv, map_mul (arch n), arch_ratAdele,
      mul_assoc, inv_mul_cancel_left]
  have hfin : (⟨ratFinite n γ * finite n (ratAdele n η * g), hcl⟩ : integralLevelGL n) =
      ⟨ratFinite n (intFactor (finite n g)) * finite n g, intFactor_spec (finite n g)⟩ := by
    apply Subtype.ext
    dsimp [γ]
    rw [map_mul (ratFinite n), map_inv, map_mul (finite n), finite_ratAdele,
      mul_assoc, inv_mul_cancel_left]
  rw [harch, hfin]

theorem glIntExtend_left {F : GL (Fin n) ℝ → ℂ}
    (hZ : ∀ γ : GL (Fin n) ℚ, ratFinite n γ ∈ integralLevelGL n →
      ∀ a : GL (Fin n) ℝ, F (ratArch n γ * a) = F a)
    (η : GL (Fin n) ℚ) (g : GL (Fin n) 𝔸[ℚ]) :
    glIntExtend F (ratAdele n η * g) = glIntExtend F g :=
  glAdelicExtend_left (F := fun a _ => F a) (fun γ hγ a _ => hZ γ hγ a) η g

theorem glAdelicExtend_unramified_at {F : GL (Fin n) ℝ → integralLevelGL n → ℂ}
    (hZ : ∀ (γ : GL (Fin n) ℚ) (hγ : ratFinite n γ ∈ integralLevelGL n)
      (a : GL (Fin n) ℝ) (k : integralLevelGL n),
      F (ratArch n γ * a) (⟨ratFinite n γ, hγ⟩ * k) = F a k)
    (w : LocalHecke.Prime)
    (hw : ∀ (u : glK w n) (a : GL (Fin n) ℝ) (k : integralLevelGL n),
      F a (k * embedIntegralGL n w u) = F a k) :
    IsUnramified w (glAdelicExtend F) := by
  intro k hk g
  rw [compact_eq] at hk
  have harch : arch n (g * matrixAt w k) = arch n g := by
    have harch_x : arch n (matrixAt w k) = 1 := by
      apply Units.ext; apply Matrix.ext; intro i j
      change inf ((1 : Mat n 𝔸[ℚ]) i j + adeleAt w ((k.val - 1) i j)) = _
      have zero (z : LocalField w) : inf (adeleAt w z) = 0 := Cusp.ratInfRingEquiv.map_zero
      rw [map_add, zero, add_zero, Units.val_one, Matrix.one_apply, Matrix.one_apply]
      split <;> simp
    rw [map_mul, harch_x, mul_one]
  let u : glK w n := ⟨k, hk⟩
  have hcl : ratFinite n (intFactor (finite n g)) * finite n (g * matrixAt w k) ∈
      integralLevelGL n := by
    rw [map_mul (finite n), ← mul_assoc, matrix_at]
    exact (integralLevelGL n).mul_mem (intFactor_spec (finite n g)) (embedIntegralGL n w u).property
  rw [glAdelicExtend_eq_of_clear hZ hcl, harch, glAdelicExtend]
  have hmul_sub :
      (⟨ratFinite n (intFactor (finite n g)) * finite n (g * matrixAt w k), hcl⟩ :
        integralLevelGL n) =
      ⟨ratFinite n (intFactor (finite n g)) * finite n g, intFactor_spec (finite n g)⟩ *
        embedIntegralGL n w u := by
    apply Subtype.ext
    change ratFinite n (intFactor (finite n g)) * finite n (g * matrixAt w k) =
      (ratFinite n (intFactor (finite n g)) * finite n g) * embedGLAt n w k
    rw [map_mul (finite n), ← mul_assoc, matrix_at]
  rw [hmul_sub]
  exact hw u _ _

theorem glIntExtend_unramified {F : GL (Fin n) ℝ → ℂ}
    (hZ : ∀ γ : GL (Fin n) ℚ, ratFinite n γ ∈ integralLevelGL n →
      ∀ a : GL (Fin n) ℝ, F (ratArch n γ * a) = F a)
    (w : LocalHecke.Prime) :
    IsUnramified w (glIntExtend F) :=
  glAdelicExtend_unramified_at (F := fun a _ => F a) (fun γ hγ a _ => hZ γ hγ a) w
    (fun _ _ _ => rfl)

theorem glAdelicExtend_continuous {F : GL (Fin n) ℝ → integralLevelGL n → ℂ}
    (hZ : ∀ (γ : GL (Fin n) ℚ) (hγ : ratFinite n γ ∈ integralLevelGL n)
      (a : GL (Fin n) ℝ) (k : integralLevelGL n),
      F (ratArch n γ * a) (⟨ratFinite n γ, hγ⟩ * k) = F a k)
    (hcont : Continuous (fun p : GL (Fin n) ℝ × integralLevelGL n => F p.1 p.2)) :
    Continuous (glAdelicExtend F) := by
  apply continuous_iff_continuousAt.mpr
  intro g
  let γ := intFactor (finite n g)
  let U : Set (GL (Fin n) 𝔸[ℚ]) :=
    (fun x : GL (Fin n) 𝔸[ℚ] => ratFinite n γ * finite n x) ⁻¹'
      (integralLevelGL n : Set (FiniteGL n))
  have hU_open : IsOpen U :=
    (integralLevelGL_isOpen n).preimage (continuous_const.mul continuous_finite)
  have hgU : g ∈ U := intFactor_spec (finite n g)
  let gLocal : ↥U → GL (Fin n) ℝ × integralLevelGL n := fun x =>
    (ratArch n γ * arch n x.1, ⟨ratFinite n γ * finite n x.1, x.2⟩)
  have hgLocal_cont : Continuous gLocal :=
    Continuous.prodMk (continuous_const.mul (continuous_arch.comp continuous_subtype_val))
      (Continuous.subtype_mk (continuous_const.mul (continuous_finite.comp continuous_subtype_val)) _)
  have hcontOn : ContinuousOn (glAdelicExtend F) U := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hEq : U.domRestrict (glAdelicExtend F) =
        (fun p : GL (Fin n) ℝ × integralLevelGL n => F p.1 p.2) ∘ gLocal := by
      funext x
      exact glAdelicExtend_eq_of_clear hZ x.2
    rw [hEq]
    exact hcont.comp hgLocal_cont
  exact (hU_open.continuousOn_iff.mp hcontOn) hgU

theorem glIntExtend_continuous {F : GL (Fin n) ℝ → ℂ}
    (hZ : ∀ γ : GL (Fin n) ℚ, ratFinite n γ ∈ integralLevelGL n →
      ∀ a : GL (Fin n) ℝ, F (ratArch n γ * a) = F a)
    (hcont : Continuous F) :
    Continuous (glIntExtend F) :=
  glAdelicExtend_continuous (F := fun a _ => F a) (fun γ hγ a _ => hZ γ hγ a)
    (hcont.comp continuous_fst)

theorem glAdelicExtend_bounded {F : GL (Fin n) ℝ → integralLevelGL n → ℂ}
    (hbd : ∃ C, ∀ (a : GL (Fin n) ℝ) (k : integralLevelGL n), ‖F a k‖ ≤ C) :
    ∃ C, ∀ g : GL (Fin n) 𝔸[ℚ], ‖glAdelicExtend F g‖ ≤ C :=
  let ⟨C, hC⟩ := hbd
  ⟨C, fun _ => hC _ _⟩

theorem glIntExtend_bounded {F : GL (Fin n) ℝ → ℂ}
    (hbd : ∃ C, ∀ a : GL (Fin n) ℝ, ‖F a‖ ≤ C) :
    ∃ C, ∀ g : GL (Fin n) 𝔸[ℚ], ‖glIntExtend F g‖ ≤ C :=
  glAdelicExtend_bounded (let ⟨C, hC⟩ := hbd; ⟨C, fun a _ => hC a⟩)

/-- **Unified Adelic + Archimedean Automorphic Lift** (for BOTH unit `S = ∅` and non-unit `S ≠ ∅`
levels): any nonzero continuous bounded joint `GL_n(ℤ)`-invariant function on
`GL_n(ℝ) × integralLevelGL n` right-invariant under `glK w n` away from `S` lifts via
`glAdelicExtend` to a nonzero, continuous, bounded, `GL_n(ℚ)`-left-invariant function unramified
away from `S`. -/
theorem glAdelicExtend_automorphic {F : GL (Fin n) ℝ → integralLevelGL n → ℂ}
    (hZ : ∀ (γ : GL (Fin n) ℚ) (hγ : ratFinite n γ ∈ integralLevelGL n)
      (a : GL (Fin n) ℝ) (k : integralLevelGL n),
      F (ratArch n γ * a) (⟨ratFinite n γ, hγ⟩ * k) = F a k)
    (hF : F ≠ 0)
    (hcont : Continuous (fun p : GL (Fin n) ℝ × integralLevelGL n => F p.1 p.2))
    (hbd : ∃ C, ∀ (a : GL (Fin n) ℝ) (k : integralLevelGL n), ‖F a k‖ ≤ C)
    (S : Finset LocalHecke.Prime)
    (hunrS : ∀ w ∉ S, ∀ (u : glK w n) (a : GL (Fin n) ℝ) (k : integralLevelGL n),
      F a (k * embedIntegralGL n w u) = F a k) :
    glAdelicExtend F ≠ 0 ∧
      Continuous (glAdelicExtend F) ∧
      (∃ C, ∀ g : GL (Fin n) 𝔸[ℚ], ‖glAdelicExtend F g‖ ≤ C) ∧
      (∀ (γ : GL (Fin n) ℚ) (g : GL (Fin n) 𝔸[ℚ]),
        glAdelicExtend F (ratAdele n γ * g) = glAdelicExtend F g) ∧
      ∀ w ∉ S, IsUnramified w (glAdelicExtend F) :=
  ⟨glAdelicExtend_ne_zero hZ hF, glAdelicExtend_continuous hZ hcont, glAdelicExtend_bounded hbd,
    glAdelicExtend_left hZ, fun w hw => glAdelicExtend_unramified_at hZ w (hunrS w hw)⟩

/-- Unit/unramified edge case (`S = ∅`, constant on `integralLevelGL n`) of
`glAdelicExtend_automorphic`. -/
theorem glIntExtend_automorphic {F : GL (Fin n) ℝ → ℂ}
    (hZ : ∀ γ : GL (Fin n) ℚ, ratFinite n γ ∈ integralLevelGL n →
      ∀ a : GL (Fin n) ℝ, F (ratArch n γ * a) = F a)
    (hF : F ≠ 0) (hcont : Continuous F)
    (hbd : ∃ C, ∀ a : GL (Fin n) ℝ, ‖F a‖ ≤ C) :
    glIntExtend F ≠ 0 ∧
      Continuous (glIntExtend F) ∧
      (∃ C, ∀ g : GL (Fin n) 𝔸[ℚ], ‖glIntExtend F g‖ ≤ C) ∧
      (∀ (γ : GL (Fin n) ℚ) (g : GL (Fin n) 𝔸[ℚ]),
        glIntExtend F (ratAdele n γ * g) = glIntExtend F g) ∧
      ∀ w : LocalHecke.Prime, IsUnramified w (glIntExtend F) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := glAdelicExtend_automorphic (F := fun a _ => F a)
    (fun γ hγ a _ => hZ γ hγ a)
    (fun hz => hF (funext fun a => congrFun (congrFun hz a) 1))
    (hcont.comp continuous_fst)
    (let ⟨C, hC⟩ := hbd; ⟨C, fun a _ => hC a⟩)
    ∅ (fun _ _ _ _ _ => rfl)
  exact ⟨h1, h2, h3, h4, fun w => h5 w (Finset.notMem_empty w)⟩

end ExactFiniteClearing

section UnboundedRefinement

open MeasureTheory

/-- Finite-survival inverse tower of `k`-step coincident Hecke moves paired with their
exact cleared rational factors `intFactor` at every depth. -/
def UnboundedHeckeLevel (n : ℕ) (w : LocalHecke.Prime) (j : ℕ) (hj : j ≤ n) (k : ℕ) : Type :=
  let _ : Fintype (Sheets (glK w n) (glHecke w n j)) := localSheetsGLFintype w n j hj
  let d := Fintype.card (Sheets (glK w n) (glHecke w n j))
  let hd : 0 < d := Fintype.card_pos
  Fin k → ↥(HeckeCoincidence.exits hd (⟨0, hd⟩, ⟨0, hd⟩))

def unboundedHeckeDown (n : ℕ) (w : LocalHecke.Prime) (j : ℕ) (hj : j ≤ n) (k : ℕ) :
    UnboundedHeckeLevel n w j hj (k + 1) → UnboundedHeckeLevel n w j hj k :=
  fun f i => f i.castSucc

theorem unbounded_hecke_move_survival (n : ℕ) (w : LocalHecke.Prime) (j : ℕ) (hj : j ≤ n) :
    CompleteSurvival.{0, 0} (unboundedHeckeDown n w j hj) ∧
      ∃ th : Thread (unboundedHeckeDown n w j hj), ∀ k (i : Fin k),
        let _ : Fintype (Sheets (glK w n) (glHecke w n j)) := localSheetsGLFintype w n j hj
        let idx := Fintype.equivFin (Sheets (glK w n) (glHecke w n j))
        let rep := (idx.symm (th.val k i).val.1).out.val * glHecke w n j
        ratFinite n (intFactor (finite n (matrixAt w rep))) * finite n (matrixAt w rep) ∈
          integralLevelGL n := by
  let _ : Fintype (Sheets (glK w n) (glHecke w n j)) := localSheetsGLFintype w n j hj
  let d := Fintype.card (Sheets (glK w n) (glHecke w n j))
  have hd : 0 < d := Fintype.card_pos
  let r : Fin d × Fin d := (⟨0, hd⟩, ⟨0, hd⟩)
  have hne : Nonempty ↥(HeckeCoincidence.exits hd r) :=
    ⟨⟨(⟨0, hd⟩, ⟨0, hd⟩), (HeckeCoincidence.exits_iff hd r ⟨0, hd⟩ ⟨0, hd⟩).mpr rfl⟩⟩
  have hfin : ∀ k, Finite (UnboundedHeckeLevel n w j hj k) := fun k => by
    unfold UnboundedHeckeLevel; infer_instance
  have hnonempty : ∀ k, Nonempty (UnboundedHeckeLevel n w j hj k) := fun k =>
    ⟨fun _ => hne.some⟩
  obtain ⟨hsurv, _⟩ := complete_survival.{0, 0} (unboundedHeckeDown n w j hj)
  obtain ⟨th⟩ := hsurv.existence.mpr hnonempty
  refine ⟨hsurv, th, fun k i => intFactor_spec _⟩

/-- Finite constraint row index for the unbounded `Eigenform` rank criterion:
either a `HasSatake` Hecke difference at some `p ∉ S`, `(ϖ, j, g)`, or a Haar
constant-term integral at some `(k, g)` (`0 < k < n`). -/
inductive EigenConstraint (n : ℕ) (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ))) : Type 1 where
  | hecke (p : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)) (hp : p ∉ S)
      (ϖ : (LocalField p)ˣ) (hϖ : Valued.v ϖ.1 = WithZero.exp (-1 : ℤ))
      (j : ℕ) (lo : 1 ≤ j) (hj : j ≤ n) (g : GL (Fin n) 𝔸[ℚ]) : EigenConstraint n S
  | cusp (k : ℕ) (lo : 0 < k) (hi : k < n) (g : GL (Fin n) 𝔸[ℚ])
      (meas : MeasurableSpace (AdeleClass ℚ))
      (borel : @BorelSpace (AdeleClass ℚ) _ meas)
      (μ : @Measure (Fin n → Fin n → AdeleClass ℚ)
        (@MeasurableSpace.pi _ _ (fun _ => @MeasurableSpace.pi _ _ (fun _ => meas))))
      (haar : @Measure.IsAddHaarMeasure (Fin n → Fin n → AdeleClass ℚ) _ _
        (@MeasurableSpace.pi _ _ (fun _ => @MeasurableSpace.pi _ _ (fun _ => meas))) μ) :
      EigenConstraint n S

private lemma compactAdele : CompactSpace (AdeleClass ℚ) := by
  let box := Set.Icc (0 : ℝ) 1 × ↥(intSubring ℚ)
  let : CompactSpace (intSubring ℚ) := isCompact_iff_compactSpace.mp (intSubring_isCompact ℚ)
  let : CompactSpace box := inferInstanceAs (CompactSpace (Set.Icc (0 : ℝ) 1 × ↥(intSubring ℚ)))
  let project : box → AdeleClass ℚ := fun b =>
    QuotientAddGroup.mk ((Cusp.ratInfRingEquiv.symm b.1.val, b.2.val) : 𝔸[ℚ])
  have cont : Continuous project := continuous_quot_mk.comp
    ((Cusp.ratInfRingEquiv_symm_continuous.comp (continuous_subtype_val.comp continuous_fst)).prodMk
      (continuous_subtype_val.comp continuous_snd))
  have onto : Function.Surjective project := by
    intro q
    induction q using QuotientAddGroup.induction_on with
    | _ x =>
      obtain ⟨⟨a, b⟩, eq, _⟩ := Cusp.ratAdele_decomp x
      refine ⟨(⟨b.1.val, Set.Ico_subset_Icc_self b.1.property⟩, b.2), ?_⟩
      change QuotientAddGroup.mk (Cusp.boxVal b) = QuotientAddGroup.mk x
      rw [QuotientAddGroup.eq, eq]
      refine ⟨a, ?_⟩
      change Cusp.ratDiag a = -Cusp.boxVal b + (Cusp.ratDiag a + Cusp.boxVal b)
      abel
  rw [← isCompact_univ_iff, ← onto.range_eq]
  exact isCompact_range cont

private lemma secondCountableAdele : SecondCountableTopology (AdeleClass ℚ) := by
  let : SecondCountableTopology 𝔸ᶠ[ℚ] := finite_countable ℚ
  let : SecondCountableTopology (InfiniteAdeleRing ℚ) := infinite_countable ℚ
  let : SecondCountableTopology 𝔸[ℚ] :=
    inferInstanceAs (SecondCountableTopology (InfiniteAdeleRing ℚ × 𝔸ᶠ[ℚ]))
  unfold AdeleClass
  infer_instance

private lemma unipotent_add_mat {R : Type} [CommRing R] {n : ℕ} (k : ℕ)
    (x y : Fin n → Fin n → R) :
    unipotent k (fun i j => x i j + y i j) = unipotent k x * unipotent k y := by
  let Nx : Matrix (Fin n) (Fin n) R := of fun i j => if i.val < k ∧ k ≤ j.val then x i j else 0
  let Ny : Matrix (Fin n) (Fin n) R := of fun i j => if i.val < k ∧ k ≤ j.val then y i j else 0
  have hxy : Nx * Ny = 0 := by
    ext i j
    refine Matrix.mul_apply.trans (Finset.sum_eq_zero fun l _ => ?_)
    rcases lt_or_ge l.1 k with h | h <;> simp [Nx, Ny, h, not_le.2, not_lt.2]
  have hsum :
      (of fun i j => if i.val < k ∧ k ≤ j.val then x i j + y i j else 0) = Nx + Ny := by
    ext i j
    by_cases h : i.val < k ∧ k ≤ j.val <;> simp [Nx, Ny, h]
  apply Units.ext
  rw [Units.val_mul]
  unfold RamanujanBound.Statement.unipotent
  dsimp only
  change 1 + (of fun i j => if i.val < k ∧ k ≤ j.val then x i j + y i j else 0) =
    (1 + Nx) * (1 + Ny)
  rw [hsum, add_mul, mul_add, mul_add, one_mul, mul_one, one_mul, hxy, add_zero, add_assoc,
    add_comm Ny Nx]

private lemma integrable_cusp_slice {n : ℕ} (φ : GL (Fin n) 𝔸[ℚ] → ℂ)
    (hcont : Continuous φ) (hleft : ∀ γ : GL (Fin n) ℚ, ∀ g, φ (ratAdele n γ * g) = φ g)
    (k : ℕ) (g : GL (Fin n) 𝔸[ℚ])
    (meas : MeasurableSpace (AdeleClass ℚ))
    (borel : @BorelSpace (AdeleClass ℚ) _ meas)
    (μ : @Measure (Fin n → Fin n → AdeleClass ℚ)
      (@MeasurableSpace.pi _ _ (fun _ => @MeasurableSpace.pi _ _ (fun _ => meas))))
    (haar : @Measure.IsAddHaarMeasure (Fin n → Fin n → AdeleClass ℚ) _ _
      (@MeasurableSpace.pi _ _ (fun _ => @MeasurableSpace.pi _ _ (fun _ => meas))) μ) :
    let _ := meas
    Integrable (fun x : Fin n → Fin n → AdeleClass ℚ =>
      φ (unipotent k (fun i j => (x i j).out) * g)) μ := by
  let _ : CompactSpace (AdeleClass ℚ) := compactAdele
  let _ : SecondCountableTopology (AdeleClass ℚ) := secondCountableAdele
  let _ := meas
  let _ := borel
  let _ := haar
  let fRaw : (Fin n → Fin n → 𝔸[ℚ]) → ℂ := fun y => φ (unipotent k y * g)
  have hf_cont : Continuous fRaw := by
    refine hcont.comp ?_
    refine Continuous.mul ?_ continuous_const
    rw [Units.continuous_iff]
    refine ⟨continuous_matrix fun i j => ?_, continuous_matrix fun i j => ?_⟩
    · unfold RamanujanBound.Statement.unipotent
      by_cases h : i.val < k ∧ k ≤ j.val <;> simp [h] <;> fun_prop
    · unfold RamanujanBound.Statement.unipotent
      by_cases h : i.val < k ∧ k ≤ j.val <;> simp [h] <;> fun_prop
  have hcompat : ∀ y₁ y₂ : Fin n → Fin n → 𝔸[ℚ],
      (fun i j => (QuotientAddGroup.mk (y₁ i j) : AdeleClass ℚ)) =
        (fun i j => (QuotientAddGroup.mk (y₂ i j) : AdeleClass ℚ)) →
      fRaw y₁ = fRaw y₂ := by
    intro y₁ y₂ heq
    have hq (i j : Fin n) : ∃ q : ℚ, y₁ i j = algebraMap ℚ 𝔸[ℚ] q + y₂ i j := by
      have hmk := congrFun (congrFun heq i) j
      obtain ⟨q, hq⟩ := QuotientAddGroup.eq.mp hmk.symm
      refine ⟨q, ?_⟩
      have hsub : y₁ i j - y₂ i j = algebraMap ℚ 𝔸[ℚ] q := by
        rw [sub_eq_add_neg, add_comm]
        exact hq.symm
      exact (sub_add_cancel (y₁ i j) (y₂ i j)).symm.trans (congrArg (· + y₂ i j) hsub)
    choose q hq using hq
    have hy : y₁ = fun i j => algebraMap ℚ 𝔸[ℚ] (q i j) + y₂ i j := funext fun i => funext (hq i)
    dsimp [fRaw]
    rw [hy, unipotent_add_mat, mul_assoc]
    have hrat : unipotent k (fun i j => algebraMap ℚ 𝔸[ℚ] (q i j)) =
        ratAdele n (unipotent k q) := by
      apply Units.ext; apply Matrix.ext; intro i j
      change _ = algebraMap ℚ 𝔸[ℚ] ((unipotent k q).val i j)
      unfold RamanujanBound.Statement.unipotent
      simp only [Matrix.add_apply, map_add, Matrix.one_apply, Matrix.of_apply,
        apply_ite (algebraMap ℚ 𝔸[ℚ]), map_one, map_zero]
    rw [hrat]
    exact hleft (unipotent k q) _
  let qMap : (Fin n → Fin n → 𝔸[ℚ]) → (Fin n → Fin n → AdeleClass ℚ) :=
    Pi.map fun _ => Pi.map fun _ => (QuotientAddGroup.mk : 𝔸[ℚ] → AdeleClass ℚ)
  have hqMap : IsOpenQuotientMap qMap :=
    IsOpenQuotientMap.piMap fun _ => IsOpenQuotientMap.piMap fun _ =>
      QuotientAddGroup.isOpenQuotientMap_mk
  let fQuot : (Fin n → Fin n → AdeleClass ℚ) → ℂ :=
    fun x => φ (unipotent k (fun i j => (x i j).out) * g)
  have hcomp : fQuot ∘ qMap = fRaw := by
    funext y
    apply hcompat
    funext i j
    exact Quotient.out_eq' (QuotientAddGroup.mk (y i j) : AdeleClass ℚ)
  have hfQuot_cont : Continuous fQuot := by
    rw [← hqMap.continuous_comp_iff, hcomp]
    exact hf_cont
  exact hfQuot_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace fQuot)

private noncomputable def cuspIntegral {n : ℕ} (φ : GL (Fin n) 𝔸[ℚ] → ℂ)
    (k : ℕ) (g : GL (Fin n) 𝔸[ℚ])
    (meas : MeasurableSpace (AdeleClass ℚ))
    (μ : @Measure (Fin n → Fin n → AdeleClass ℚ)
      (@MeasurableSpace.pi _ _ (fun _ => @MeasurableSpace.pi _ _ (fun _ => meas)))) : ℂ :=
  let _ := meas
  ∫ x, φ (unipotent k (fun a b => (x a b).out) * g) ∂μ

/-- Unified evaluation vector for a joint `(GL_n(ℝ) × integralLevelGL n) → ℂ` family via
`glAdelicExtend` (unit and non-unit uniformly). -/
def adelicEv {n N : ℕ} (F : Fin N → GL (Fin n) ℝ → integralLevelGL n → ℂ)
    (g : GL (Fin n) 𝔸[ℚ]) : Fin N → ℂ :=
  fun i => glAdelicExtend (F i) g

def eigenEv {n N : ℕ} (F : Fin N → GL (Fin n) ℝ → ℂ) (g : GL (Fin n) 𝔸[ℚ]) : Fin N → ℂ :=
  adelicEv (fun i a _ => F i a) g

noncomputable def adelicRowVec {n N : ℕ} (F : Fin N → GL (Fin n) ℝ → integralLevelGL n → ℂ)
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)))
    (α : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ) → Fin n → ℂ) :
    EigenConstraint n S → Fin N → ℂ
  | .hecke p _ _ _ j _ hj g =>
    let _ : Fintype (Sheets (glK p n) (glHecke p n j)) := localSheetsGLFintype p n j hj
    let d := Fintype.card (Sheets (glK p n) (glHecke p n j))
    let hd : 0 < d := Fintype.card_pos
    let idx := Fintype.equivFin (Sheets (glK p n) (glHecke p n j))
    let r : Fin d × Fin d := (⟨0, hd⟩, ⟨0, hd⟩)
    (fun i => ∑ e ∈ HeckeCoincidence.exits hd r,
      glAdelicExtend (F i) (g * matrixAt p ((idx.symm e.1).out.val * glHecke p n j))) -
    ((√(p.asIdeal.absNorm : ℝ) : ℝ) ^ (j * (n - j)) *
      (∑ s ∈ Finset.univ.powersetCard j, ∏ i ∈ s, α p i)) • adelicEv F g
  | .cusp k _ _ g meas _ μ _ =>
    fun i => cuspIntegral (glAdelicExtend (F i)) k g meas μ

noncomputable def eigenRowVec {n N : ℕ} (F : Fin N → GL (Fin n) ℝ → ℂ)
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)))
    (α : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ) → Fin n → ℂ) :
    EigenConstraint n S → Fin N → ℂ :=
  adelicRowVec (fun i a _ => F i a) S α

private def adelicEigenformOfLinearFunctional {n N : ℕ}
    (F : Fin N → GL (Fin n) ℝ → integralLevelGL n → ℂ)
    (hZ : ∀ i (γ : GL (Fin n) ℚ) (hγ : ratFinite n γ ∈ integralLevelGL n)
      (a : GL (Fin n) ℝ) (k : integralLevelGL n),
      F i (ratArch n γ * a) (⟨ratFinite n γ, hγ⟩ * k) = F i a k)
    (hcont : ∀ i, Continuous (fun p : GL (Fin n) ℝ × integralLevelGL n => F i p.1 p.2))
    (hbd : ∀ i, ∃ C, ∀ (a : GL (Fin n) ℝ) (k : integralLevelGL n), ‖F i a k‖ ≤ C)
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)))
    (hunr : ∀ i, ∀ p ∉ S, ∀ (u : glK p n) (a : GL (Fin n) ℝ) (k : integralLevelGL n),
      F i a (k * embedIntegralGL n p u) = F i a k)
    (α : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ) → Fin n → ℂ)
    (g₀ : GL (Fin n) 𝔸[ℚ])
    (L : (Fin N → ℂ) →ₗ[ℂ] ℂ)
    (hL_mark : L (adelicEv F g₀) = 1)
    (hL_row : ∀ r : EigenConstraint n S, L (adelicRowVec F S α r) = 0) :
    { e : FormsOfAllRanks.Statement.Eigenform n ℚ //
      e.S = S ∧ e.α = α ∧
      (∀ w : LocalHecke.Prime,
        (∀ i (u : glK w n) (a : GL (Fin n) ℝ) (k : integralLevelGL n),
          F i a (k * embedIntegralGL n w u) = F i a k) →
        IsUnramified w e.φ) ∧
      ∀ g, e.φ g = L (adelicEv F g) } := by
  let c : Fin N → ℂ := fun i => L (Pi.single i 1)
  let F_sol : GL (Fin n) ℝ → integralLevelGL n → ℂ := fun a k => ∑ i : Fin N, c i * F i a k
  have hF_Z : ∀ (γ : GL (Fin n) ℚ) (hγ : ratFinite n γ ∈ integralLevelGL n)
      (a : GL (Fin n) ℝ) (k : integralLevelGL n),
      F_sol (ratArch n γ * a) (⟨ratFinite n γ, hγ⟩ * k) = F_sol a k := fun γ hγ a k =>
    Finset.sum_congr rfl fun i _ => by rw [hZ i γ hγ a k]
  have hF_cont : Continuous (fun p : GL (Fin n) ℝ × integralLevelGL n => F_sol p.1 p.2) :=
    continuous_finsetSum Finset.univ fun i _ => continuous_const.mul (hcont i)
  have hF_bd : ∃ C, ∀ (a : GL (Fin n) ℝ) (k : integralLevelGL n), ‖F_sol a k‖ ≤ C := by
    have hex_bd : ∃ Ci : Fin N → ℝ,
        ∀ i (p : GL (Fin n) ℝ × integralLevelGL n), ‖F i p.1 p.2‖ ≤ Ci i :=
      Classical.axiomOfChoice fun i =>
        let ⟨C, hC⟩ := hbd i
        ⟨C, fun (p : GL (Fin n) ℝ × integralLevelGL n) => hC p.1 p.2⟩
    obtain ⟨Ci, hCi⟩ := hex_bd
    refine ⟨∑ i : Fin N, ‖c i‖ * max (Ci i) 0, fun a k => ?_⟩
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left ((hCi i (a, k)).trans (le_max_left _ _)) (norm_nonneg _)
  let φ : GL (Fin n) 𝔸[ℚ] → ℂ := glAdelicExtend F_sol
  have hφ_eq (g : GL (Fin n) 𝔸[ℚ]) : φ g = ∑ i : Fin N, c i * glAdelicExtend (F i) g := rfl
  have hL_eval (v : Fin N → ℂ) : L v = ∑ i : Fin N, c i * v i := by
    have hv : v = ∑ i : Fin N, v i • Pi.single i (1 : ℂ) := by
      ext j
      rw [Finset.sum_apply, Finset.sum_eq_single j]
      · simp
      · intro i _ hij; simp [hij.symm]
      · intro hj; exact (hj (Finset.mem_univ j)).elim
    conv_lhs => rw [hv, map_sum]
    refine Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_comm]
  obtain ⟨_, hcontφ, hbdφ, hleftφ, hunrSφ⟩ := glAdelicExtend_automorphic hF_Z
    (fun hz => by
      have h1 : glAdelicExtend F_sol g₀ = 1 := by
        change ∑ i : Fin N, c i * adelicEv F g₀ i = 1
        rw [← hL_eval (adelicEv F g₀), hL_mark]
      have h0 : glAdelicExtend F_sol g₀ = 0 := by
        dsimp [glAdelicExtend]
        rw [hz]
        rfl
      exact one_ne_zero (h1.symm.trans h0)) hF_cont hF_bd S
    (fun w hw u a k => Finset.sum_congr rfl fun i _ => by rw [hunr i w hw u a k])
  have hunr_at : ∀ w : LocalHecke.Prime,
      (∀ i (u : glK w n) (a : GL (Fin n) ℝ) (k : integralLevelGL n),
        F i a (k * embedIntegralGL n w u) = F i a k) →
      IsUnramified w φ := fun w hw =>
    glAdelicExtend_unramified_at hF_Z w fun u a k =>
      Finset.sum_congr rfl fun i _ => by rw [hw i u a k]
  refine ⟨⟨φ, S, α, ⟨?_, hcontφ, hbdφ, hleftφ, ?_⟩, ?_⟩, rfl, rfl, hunr_at, fun g => ?_⟩
  · intro hz
    have h1 : φ g₀ = 1 := by
      change ∑ i : Fin N, c i * adelicEv F g₀ i = 1
      rw [← hL_eval (adelicEv F g₀), hL_mark]
    exact one_ne_zero (h1.symm.trans (congrFun hz g₀))
  · intro meas borel μ haar k lo hi g
    let _ := meas
    let _ := borel
    let _ := haar
    have hint (i : Fin N) :
        Integrable (fun x : Fin n → Fin n → AdeleClass ℚ =>
          c i * glAdelicExtend (F i) (unipotent k (fun a b => (x a b).out) * g)) μ :=
      (integrable_cusp_slice (glAdelicExtend (F i))
        (glAdelicExtend_continuous (hZ i) (hcont i)) (glAdelicExtend_left (hZ i))
        k g meas borel μ haar).const_mul (c i)
    simp_rw [hφ_eq]
    rw [integral_finsetSum _ fun i _ => hint i]
    have hcmul :
        (∑ i : Fin N, ∫ x, c i * glAdelicExtend (F i)
            (unipotent k (fun a b => (x a b).out) * g) ∂μ) =
        ∑ i : Fin N, c i * ∫ x, glAdelicExtend (F i)
            (unipotent k (fun a b => (x a b).out) * g) ∂μ :=
      Finset.sum_congr rfl fun i _ => integral_const_mul _ _
    rw [hcmul]
    exact (hL_eval (adelicRowVec F S α (.cusp k lo hi g meas borel μ haar))).symm.trans
      (hL_row (.cusp k lo hi g meas borel μ haar))
  · intro p hp
    refine ⟨hunrSφ p hp, fun ϖ hϖ j lo hj g => ?_⟩
    let _ : Fintype (Sheets (glK p n) (glHecke p n j)) := localSheetsGLFintype p n j hj
    have hres := hL_row (.hecke p hp ϖ hϖ j lo hj g)
    rw [hL_eval] at hres
    dsimp [adelicRowVec, adelicEv] at hres
    simp only [mul_sub, Finset.sum_sub_distrib, sub_eq_zero] at hres
    have hright_phi : ∀ x k : LocalGL p n, k ∈ glK p n →
        φ (g * matrixAt p (x * k)) = φ (g * matrixAt p x) := fun x k hk => by
      rw [_root_.map_mul (matrixAt p), ← mul_assoc]
      exact hunrSφ p hp k ((SetLike.ext_iff.mp (compact_eq p n) k).mpr hk) (g * matrixAt p x)
    have horb_phi :
        (∑ᶠ x ∈ MulAction.orbit (maximalCompact n p)
            (QuotientGroup.mk (heckeMatrix (n := n) ϖ j) : LocalGL p n ⧸ maximalCompact n p),
          φ (g * matrixAt p x.out)) =
        ∑ e ∈ HeckeCoincidence.exits (Fintype.card_pos :
              0 < Fintype.card (Sheets (glK p n) (glHecke p n j)))
            (⟨0, Fintype.card_pos⟩, ⟨0, Fintype.card_pos⟩),
          φ (g * matrixAt p (((Fintype.equivFin (Sheets (glK p n) (glHecke p n j))).symm e.1).out.val *
            glHecke p n j)) :=
      (hecke_orbit_eq_exits p j hj ϖ hϖ (fun y => φ (g * matrixAt p y)) hright_phi).1
    have hlhs :
        (∑ᶠ x ∈ MulAction.orbit (maximalCompact n p)
            (QuotientGroup.mk (heckeMatrix (n := n) ϖ j) : LocalGL p n ⧸ maximalCompact n p),
          φ (g * matrixAt p x.out)) =
        ∑ i : Fin N, c i * ∑ e ∈ HeckeCoincidence.exits (Fintype.card_pos :
              0 < Fintype.card (Sheets (glK p n) (glHecke p n j)))
            (⟨0, Fintype.card_pos⟩, ⟨0, Fintype.card_pos⟩),
          glAdelicExtend (F i) (g * matrixAt p
            (((Fintype.equivFin (Sheets (glK p n) (glHecke p n j))).symm e.1).out.val *
              glHecke p n j)) := by
      rw [horb_phi]
      simp_rw [hφ_eq, Finset.mul_sum]
      exact Finset.sum_comm
    have hrhs :
        (√(p.asIdeal.absNorm : ℝ) : ℝ) ^ (j * (n - j)) *
            (∑ s ∈ Finset.univ.powersetCard j, ∏ i ∈ s, α p i) * φ g =
        ∑ i : Fin N, c i * ((√(p.asIdeal.absNorm : ℝ) : ℝ) ^ (j * (n - j)) *
            (∑ s ∈ Finset.univ.powersetCard j, ∏ i ∈ s, α p i) * glAdelicExtend (F i) g) := by
      rw [hφ_eq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hlhs, hrhs]
    exact hres
  · exact (hL_eval (adelicEv F g)).symm

private def eigenformOfLinearFunctional {n N : ℕ}
    (F : Fin N → GL (Fin n) ℝ → ℂ)
    (hZ : ∀ i (γ : GL (Fin n) ℚ), ratFinite n γ ∈ integralLevelGL n →
      ∀ a : GL (Fin n) ℝ, F i (ratArch n γ * a) = F i a)
    (hcont : ∀ i, Continuous (F i))
    (hbd : ∀ i, ∃ C, ∀ a : GL (Fin n) ℝ, ‖F i a‖ ≤ C)
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)))
    (α : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ) → Fin n → ℂ)
    (g₀ : GL (Fin n) 𝔸[ℚ])
    (L : (Fin N → ℂ) →ₗ[ℂ] ℂ)
    (hL_mark : L (eigenEv F g₀) = 1)
    (hL_row : ∀ r : EigenConstraint n S, L (eigenRowVec F S α r) = 0) :
    { e : FormsOfAllRanks.Statement.Eigenform n ℚ //
      e.S = S ∧ e.α = α ∧ (∀ w, IsUnramified w e.φ) ∧ ∀ g, e.φ g = L (eigenEv F g) } :=
  let ⟨e, heS, heα, hunr, heval⟩ := adelicEigenformOfLinearFunctional (fun i a _ => F i a)
    (fun i γ hγ a _ => hZ i γ hγ a) (fun i => (hcont i).comp continuous_fst)
    (fun i => let ⟨C, hC⟩ := hbd i; ⟨C, fun a _ => hC a⟩) S (fun _ _ _ _ _ _ => rfl)
    α g₀ L hL_mark hL_row
  ⟨e, heS, heα, fun w => hunr w (fun _ _ _ _ => rfl), heval⟩

private theorem adelicEigenformOfRankHyp {n N : ℕ}
    (F : Fin N → GL (Fin n) ℝ → integralLevelGL n → ℂ)
    (hZ : ∀ i (γ : GL (Fin n) ℚ) (hγ : ratFinite n γ ∈ integralLevelGL n)
      (a : GL (Fin n) ℝ) (k : integralLevelGL n),
      F i (ratArch n γ * a) (⟨ratFinite n γ, hγ⟩ * k) = F i a k)
    (hcont : ∀ i, Continuous (fun p : GL (Fin n) ℝ × integralLevelGL n => F i p.1 p.2))
    (hbd : ∀ i, ∃ C, ∀ (a : GL (Fin n) ℝ) (k : integralLevelGL n), ‖F i a k‖ ≤ C)
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)))
    (hunr : ∀ i, ∀ p ∉ S, ∀ (u : glK p n) (a : GL (Fin n) ℝ) (k : integralLevelGL n),
      F i a (k * embedIntegralGL n p u) = F i a k)
    (α : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ) → Fin n → ℂ)
    (g₀ : GL (Fin n) 𝔸[ℚ])
    (hrank : ∀ s : Finset (EigenConstraint n S),
      adelicEv F g₀ ∉ Submodule.span ℂ (adelicRowVec F S α '' ↑s)) :
    Nonempty (FormsOfAllRanks.Statement.Eigenform n ℚ) := by
  let RowSpace : Submodule ℂ (Fin N → ℂ) := Submodule.span ℂ (Set.range (adelicRowVec F S α))
  have hnot : adelicEv F g₀ ∉ RowSpace := by
    intro hmem
    rw [Submodule.mem_span_set] at hmem
    obtain ⟨c, hc_supp, hc_sum⟩ := hmem
    have hsub : ↑(c.support) ⊆ Set.range (adelicRowVec F S α) := hc_supp
    have hfin : ∃ s : Finset (EigenConstraint n S),
        ↑(c.support) ⊆ adelicRowVec F S α '' ↑s := by
      let imgs : Finset (Fin N → ℂ) := c.support
      have hex (v : Fin N → ℂ) (hv : v ∈ imgs) :
          ∃ r : EigenConstraint n S, adelicRowVec F S α r = v := hsub hv
      let pick : ↥imgs → EigenConstraint n S := fun v => (hex v.1 v.2).choose
      have hpick (v : ↥imgs) : adelicRowVec F S α (pick v) = v.1 := (hex v.1 v.2).choose_spec
      refine ⟨Finset.univ.image pick, fun v hv => ?_⟩
      rw [Set.mem_image]
      refine ⟨pick ⟨v, hv⟩, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ _)),
        hpick ⟨v, hv⟩⟩
    obtain ⟨s, hs⟩ := hfin
    apply hrank s
    rw [← hc_sum]
    exact Submodule.sum_mem _ fun v hv => Submodule.smul_mem _ _ (Submodule.subset_span (hs hv))
  let Q := (Fin N → ℂ) ⧸ RowSpace
  let q : Q := Submodule.mkQ RowSpace (adelicEv F g₀)
  have hq_ne : q ≠ 0 := fun hz => hnot ((Submodule.Quotient.mk_eq_zero RowSpace).mp hz)
  obtain ⟨Kcomp, hcompl⟩ := (Submodule.span ℂ {q}).exists_isCompl
  let L : (Fin N → ℂ) →ₗ[ℂ] ℂ :=
    ((LinearEquiv.toSpanNonzeroSingleton ℂ Q q hq_ne).symm.toLinearMap.comp
      (Submodule.projectionOnto _ _ hcompl)).comp (Submodule.mkQ RowSpace)
  have hL_row (r : EigenConstraint n S) : L (adelicRowVec F S α r) = 0 := by
    have hmem : adelicRowVec F S α r ∈ RowSpace := Submodule.subset_span ⟨r, rfl⟩
    change (LinearEquiv.toSpanNonzeroSingleton ℂ Q q hq_ne).symm
      (Submodule.projectionOnto (Submodule.span ℂ {q}) Kcomp hcompl
        (RowSpace.mkQ (adelicRowVec F S α r))) = 0
    rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero RowSpace).mpr hmem, map_zero, map_zero]
  have hL_mark : L (adelicEv F g₀) = 1 := by
    have hp : Submodule.projectionOnto (Submodule.span ℂ {q}) Kcomp hcompl q =
        ⟨q, Submodule.mem_span_singleton_self q⟩ :=
      Submodule.projectionOnto_apply_left hcompl ⟨q, Submodule.mem_span_singleton_self q⟩
    change (LinearEquiv.toSpanNonzeroSingleton ℂ Q q hq_ne).symm
      (Submodule.projectionOnto (Submodule.span ℂ {q}) Kcomp hcompl q) = 1
    rw [hp]
    exact (LinearEquiv.toSpanNonzeroSingleton ℂ Q q hq_ne).symm_apply_eq.mpr (by simp)
  exact ⟨(adelicEigenformOfLinearFunctional F hZ hcont hbd S hunr α g₀ L hL_mark hL_row).1⟩

private theorem eigenformOfRankHyp {n N : ℕ}
    (F : Fin N → GL (Fin n) ℝ → ℂ)
    (hZ : ∀ i (γ : GL (Fin n) ℚ), ratFinite n γ ∈ integralLevelGL n →
      ∀ a : GL (Fin n) ℝ, F i (ratArch n γ * a) = F i a)
    (hcont : ∀ i, Continuous (F i))
    (hbd : ∀ i, ∃ C, ∀ a : GL (Fin n) ℝ, ‖F i a‖ ≤ C)
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)))
    (α : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ) → Fin n → ℂ)
    (g₀ : GL (Fin n) 𝔸[ℚ])
    (hrank : ∀ s : Finset (EigenConstraint n S),
      eigenEv F g₀ ∉ Submodule.span ℂ (eigenRowVec F S α '' ↑s)) :
    ∃ e : FormsOfAllRanks.Statement.Eigenform n ℚ,
      ∀ w : LocalHecke.Prime, IsUnramified w e.φ := by
  let RowSpace : Submodule ℂ (Fin N → ℂ) := Submodule.span ℂ (Set.range (eigenRowVec F S α))
  have hnot : eigenEv F g₀ ∉ RowSpace := by
    intro hmem
    rw [Submodule.mem_span_set] at hmem
    obtain ⟨c, hc_supp, hc_sum⟩ := hmem
    have hsub : ↑(c.support) ⊆ Set.range (eigenRowVec F S α) := hc_supp
    have hfin : ∃ s : Finset (EigenConstraint n S),
        ↑(c.support) ⊆ eigenRowVec F S α '' ↑s := by
      let imgs : Finset (Fin N → ℂ) := c.support
      have hex (v : Fin N → ℂ) (hv : v ∈ imgs) :
          ∃ r : EigenConstraint n S, eigenRowVec F S α r = v := hsub hv
      let pick : ↥imgs → EigenConstraint n S := fun v => (hex v.1 v.2).choose
      have hpick (v : ↥imgs) : eigenRowVec F S α (pick v) = v.1 := (hex v.1 v.2).choose_spec
      refine ⟨Finset.univ.image pick, fun v hv => ?_⟩
      rw [Set.mem_image]
      refine ⟨pick ⟨v, hv⟩, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ _)),
        hpick ⟨v, hv⟩⟩
    obtain ⟨s, hs⟩ := hfin
    apply hrank s
    rw [← hc_sum]
    exact Submodule.sum_mem _ fun v hv => Submodule.smul_mem _ _ (Submodule.subset_span (hs hv))
  let Q := (Fin N → ℂ) ⧸ RowSpace
  let q : Q := Submodule.mkQ RowSpace (eigenEv F g₀)
  have hq_ne : q ≠ 0 := fun hz => hnot ((Submodule.Quotient.mk_eq_zero RowSpace).mp hz)
  obtain ⟨Kcomp, hcompl⟩ := (Submodule.span ℂ {q}).exists_isCompl
  let L : (Fin N → ℂ) →ₗ[ℂ] ℂ :=
    ((LinearEquiv.toSpanNonzeroSingleton ℂ Q q hq_ne).symm.toLinearMap.comp
      (Submodule.projectionOnto _ _ hcompl)).comp (Submodule.mkQ RowSpace)
  have hL_row (r : EigenConstraint n S) : L (eigenRowVec F S α r) = 0 := by
    have hmem : eigenRowVec F S α r ∈ RowSpace := Submodule.subset_span ⟨r, rfl⟩
    change (LinearEquiv.toSpanNonzeroSingleton ℂ Q q hq_ne).symm
      (Submodule.projectionOnto (Submodule.span ℂ {q}) Kcomp hcompl
        (RowSpace.mkQ (eigenRowVec F S α r))) = 0
    rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero RowSpace).mpr hmem, map_zero, map_zero]
  have hL_mark : L (eigenEv F g₀) = 1 := by
    have hp : Submodule.projectionOnto (Submodule.span ℂ {q}) Kcomp hcompl q =
        ⟨q, Submodule.mem_span_singleton_self q⟩ :=
      Submodule.projectionOnto_apply_left hcompl ⟨q, Submodule.mem_span_singleton_self q⟩
    change (LinearEquiv.toSpanNonzeroSingleton ℂ Q q hq_ne).symm
      (Submodule.projectionOnto (Submodule.span ℂ {q}) Kcomp hcompl q) = 1
    rw [hp]
    exact (LinearEquiv.toSpanNonzeroSingleton ℂ Q q hq_ne).symm_apply_eq.mpr (by simp)
  obtain ⟨e, _, _, hunr, _⟩ := eigenformOfLinearFunctional F hZ hcont hbd S α g₀ L hL_mark hL_row
  exact ⟨e, hunr⟩

/-- **Unified Adelic + Archimedean Rank Criterion for `Eigenform n ℚ`**:
works identically for unit (`S = ∅`) and non-unit (`S ≠ ∅`) joint families
`F : Fin N → GL (Fin n) ℝ → integralLevelGL n → ℂ` via `glAdelicExtend`. -/
theorem gl_adelic_eigenform_rank_criterion {n N : ℕ}
    (F : Fin N → GL (Fin n) ℝ → integralLevelGL n → ℂ)
    (hZ : ∀ i (γ : GL (Fin n) ℚ) (hγ : ratFinite n γ ∈ integralLevelGL n)
      (a : GL (Fin n) ℝ) (k : integralLevelGL n),
      F i (ratArch n γ * a) (⟨ratFinite n γ, hγ⟩ * k) = F i a k)
    (hcont : ∀ i, Continuous (fun p : GL (Fin n) ℝ × integralLevelGL n => F i p.1 p.2))
    (hbd : ∀ i, ∃ C, ∀ (a : GL (Fin n) ℝ) (k : integralLevelGL n), ‖F i a k‖ ≤ C)
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)))
    (hunr : ∀ i, ∀ p ∉ S, ∀ (u : glK p n) (a : GL (Fin n) ℝ) (k : integralLevelGL n),
      F i a (k * embedIntegralGL n p u) = F i a k)
    (α : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ) → Fin n → ℂ)
    (g₀ : GL (Fin n) 𝔸[ℚ]) :
    let ev : GL (Fin n) 𝔸[ℚ] → (Fin N → ℂ) := adelicEv F
    let rowVec : EigenConstraint n S → (Fin N → ℂ) := adelicRowVec F S α
    (∀ s : Finset (EigenConstraint n S), ev g₀ ∉ Submodule.span ℂ (rowVec '' ↑s)) →
    Nonempty (FormsOfAllRanks.Statement.Eigenform n ℚ) :=
  fun hrank => adelicEigenformOfRankHyp F hZ hcont hbd S hunr α g₀ hrank

/-- **Unbounded Refinement / Finite-List Rank Criterion for `Eigenform n ℚ`** (unit edge case):
Given `N` continuous bounded `GL_n(ℤ)`-invariant functions `F : Fin N → GL (Fin n) ℝ → ℂ`,
`S`, and `α`, if a mark `g₀` escapes the `ℂ`-span of every finite list of `HasSatake` Hecke
and `IsCuspidal` constraint rows, then there exists a linear combination `c : Fin N → ℂ`
whose `glIntExtend` lift witnesses `FormsOfAllRanks.Statement.Eigenform n ℚ`. -/
theorem gl_eigenform_rank_criterion {n N : ℕ}
    (F : Fin N → GL (Fin n) ℝ → ℂ)
    (hZ : ∀ i (γ : GL (Fin n) ℚ), ratFinite n γ ∈ integralLevelGL n →
      ∀ a : GL (Fin n) ℝ, F i (ratArch n γ * a) = F i a)
    (hcont : ∀ i, Continuous (F i))
    (hbd : ∀ i, ∃ C, ∀ a : GL (Fin n) ℝ, ‖F i a‖ ≤ C)
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)))
    (α : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ) → Fin n → ℂ)
    (g₀ : GL (Fin n) 𝔸[ℚ]) :
    let ev : GL (Fin n) 𝔸[ℚ] → (Fin N → ℂ) := eigenEv F
    let rowVec : EigenConstraint n S → (Fin N → ℂ) := eigenRowVec F S α
    (∀ s : Finset (EigenConstraint n S), ev g₀ ∉ Submodule.span ℂ (rowVec '' ↑s)) →
    Nonempty (FormsOfAllRanks.Statement.Eigenform n ℚ) :=
  fun hrank => let ⟨e, _⟩ := eigenformOfRankHyp F hZ hcont hbd S α g₀ hrank; ⟨e⟩

end UnboundedRefinement

section ExactValueClosure

open MeasureTheory Topology Filter
open scoped Topology

/-- Finite-dimensional stabilization for joint `(GL_n(ℝ) × integralLevelGL n)` families. -/
theorem adelicRowSpace_finite_cover {n N : ℕ}
    (F : Fin N → GL (Fin n) ℝ → integralLevelGL n → ℂ)
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)))
    (α : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ) → Fin n → ℂ) :
    ∃ s₀ : Finset (EigenConstraint n S),
      Submodule.span ℂ (Set.range (adelicRowVec F S α)) =
        Submodule.span ℂ (adelicRowVec F S α '' ↑s₀) := by
  let RowSpace := Submodule.span ℂ (Set.range (adelicRowVec F S α))
  let _ : Module.Finite ℂ RowSpace := inferInstance
  let b := Module.finBasis ℂ RowSpace
  have hfin (i : Fin (Module.finrank ℂ RowSpace)) :
      ∃ s : Finset (EigenConstraint n S),
        (b i).1 ∈ Submodule.span ℂ (adelicRowVec F S α '' ↑s) := by
    have hmem : (b i).1 ∈ RowSpace := (b i).2
    rw [Submodule.mem_span_set] at hmem
    obtain ⟨c, hc_supp, hc_sum⟩ := hmem
    have hex (v : Fin N → ℂ) (hv : v ∈ c.support) :
        ∃ r : EigenConstraint n S, adelicRowVec F S α r = v := hc_supp hv
    let pick : ↥c.support → EigenConstraint n S := fun v => (hex v.1 v.2).choose
    have hpick (v : ↥c.support) : adelicRowVec F S α (pick v) = v.1 := (hex v.1 v.2).choose_spec
    refine ⟨Finset.univ.image pick, ?_⟩
    rw [← hc_sum]
    refine Submodule.sum_mem _ fun v hv => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    exact ⟨pick ⟨v, hv⟩, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ _)),
      hpick ⟨v, hv⟩⟩
  choose s hs using hfin
  refine ⟨Finset.univ.biUnion s, le_antisymm ?_ (Submodule.span_mono (Set.image_subset_range _ _))⟩
  intro x hx
  have hval : x = ∑ i, (b.repr ⟨x, hx⟩ i) • (b i).1 := by
    have hsub := congrArg Subtype.val (b.sum_repr ⟨x, hx⟩).symm
    refine hsub.trans ?_
    simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul]
  rw [hval]
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
  exact Submodule.span_mono
    (Set.image_mono (Finset.coe_subset.mpr (Finset.subset_biUnion_of_mem s (Finset.mem_univ i))))
    (hs i)

/-- Unit edge case of `adelicRowSpace_finite_cover`. -/
theorem eigenRowSpace_finite_cover {n N : ℕ}
    (F : Fin N → GL (Fin n) ℝ → ℂ)
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)))
    (α : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ) → Fin n → ℂ) :
    ∃ s₀ : Finset (EigenConstraint n S),
      Submodule.span ℂ (Set.range (eigenRowVec F S α)) =
        Submodule.span ℂ (eigenRowVec F S α '' ↑s₀) :=
  adelicRowSpace_finite_cover (fun i a _ => F i a) S α

/-- Unified finite-step rank ascent on `EigenConstraint n S` for joint adelic-archimedean families. -/
noncomputable def adelicRankAscent {n N : ℕ}
    (F : Fin N → GL (Fin n) ℝ → integralLevelGL n → ℂ)
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)))
    (α : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ) → Fin n → ℂ)
    (U₀ : Finset (EigenConstraint n S)) : ℕ → Finset (EigenConstraint n S)
  | 0 => U₀
  | k + 1 =>
    let U := adelicRankAscent F S α U₀ k
    if h : ∃ r : EigenConstraint n S,
        adelicRowVec F S α r ∉ Submodule.span ℂ (adelicRowVec F S α '' ↑U)
    then insert h.choose U else U

noncomputable def rankAscent {n N : ℕ}
    (F : Fin N → GL (Fin n) ℝ → ℂ)
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)))
    (α : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ) → Fin n → ℂ)
    (U₀ : Finset (EigenConstraint n S)) : ℕ → Finset (EigenConstraint n S) :=
  adelicRankAscent (fun i a _ => F i a) S α U₀

theorem adelicRankAscent_mono {n N : ℕ}
    (F : Fin N → GL (Fin n) ℝ → integralLevelGL n → ℂ)
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)))
    (α : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ) → Fin n → ℂ)
    (U₀ : Finset (EigenConstraint n S)) (k : ℕ) :
    adelicRankAscent F S α U₀ k ⊆ adelicRankAscent F S α U₀ (k + 1) := by
  dsimp [adelicRankAscent]
  split_ifs
  · exact Finset.subset_insert _ _
  · exact Finset.Subset.rfl

theorem rankAscent_mono {n N : ℕ}
    (F : Fin N → GL (Fin n) ℝ → ℂ)
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)))
    (α : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ) → Fin n → ℂ)
    (U₀ : Finset (EigenConstraint n S)) (k : ℕ) :
    rankAscent F S α U₀ k ⊆ rankAscent F S α U₀ (k + 1) :=
  adelicRankAscent_mono (fun i a _ => F i a) S α U₀ k

theorem adelicRankAscent_stabilizes {n N : ℕ}
    (F : Fin N → GL (Fin n) ℝ → integralLevelGL n → ℂ)
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)))
    (α : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ) → Fin n → ℂ)
    (U₀ : Finset (EigenConstraint n S)) (k : ℕ) (hk : N ≤ k) :
    Submodule.span ℂ (adelicRowVec F S α '' ↑(adelicRankAscent F S α U₀ k)) =
      Submodule.span ℂ (Set.range (adelicRowVec F S α)) := by
  let RowSpace := Submodule.span ℂ (Set.range (adelicRowVec F S α))
  let W (m : ℕ) := Submodule.span ℂ (adelicRowVec F S α '' ↑(adelicRankAscent F S α U₀ m))
  have hle_row (m : ℕ) : W m ≤ RowSpace :=
    Submodule.span_mono (Set.image_subset_range _ _)
  have hlt_bound : ∀ m, W m < RowSpace → m ≤ Module.finrank ℂ (W m) := by
    intro m
    induction m with
    | zero =>
      intro _
      exact Nat.zero_le _
    | succ m ih =>
      intro hlt_succ
      have hm_le : W m ≤ W (m + 1) :=
        Submodule.span_mono
          (Set.image_mono (Finset.coe_subset.mpr (adelicRankAscent_mono F S α U₀ m)))
      have hm_lt : W m < RowSpace := lt_of_le_of_lt hm_le hlt_succ
      have ih_m := ih hm_lt
      have hex : ∃ r : EigenConstraint n S, adelicRowVec F S α r ∉ W m := by
        by_contra hnone
        push Not at hnone
        have htop : RowSpace ≤ W m := Submodule.span_le.mpr (by
          rintro _ ⟨r, rfl⟩; exact hnone r)
        exact (not_le_of_gt hm_lt) htop
      have hW_succ : W (m + 1) =
          Submodule.span ℂ (adelicRowVec F S α '' ↑(insert hex.choose (adelicRankAscent F S α U₀ m))) := by
        dsimp [W, adelicRankAscent]
        split_ifs with h'
        · rfl
        · exact (h' hex).elim
      have hstrict : W m < W (m + 1) := by
        refine lt_of_le_not_ge hm_le ?_
        intro hrev
        have hmem : adelicRowVec F S α hex.choose ∈ W (m + 1) := by
          rw [hW_succ]
          exact Submodule.subset_span ⟨hex.choose, Finset.mem_coe.mpr (Finset.mem_insert_self _ _), rfl⟩
        exact hex.choose_spec (hrev hmem)
      have hfin_lt : Module.finrank ℂ (W m) < Module.finrank ℂ (W (m + 1)) :=
        Submodule.finrank_lt_finrank_of_lt hstrict
      omega
  refine le_antisymm (hle_row k) ?_
  by_contra hnot
  have hlt : W k < RowSpace := lt_of_le_of_ne (hle_row k) (fun heq => hnot heq.ge)
  have hlow := hlt_bound k hlt
  have hfin_lt : Module.finrank ℂ (W k) < Module.finrank ℂ RowSpace :=
    Submodule.finrank_lt_finrank_of_lt hlt
  have hfin_row : Module.finrank ℂ RowSpace ≤ N := by
    simpa [Module.finrank_fin_fun ℂ] using Submodule.finrank_le RowSpace
  omega

theorem rankAscent_stabilizes {n N : ℕ}
    (F : Fin N → GL (Fin n) ℝ → ℂ)
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)))
    (α : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ) → Fin n → ℂ)
    (U₀ : Finset (EigenConstraint n S)) (k : ℕ) (hk : N ≤ k) :
    Submodule.span ℂ (eigenRowVec F S α '' ↑(rankAscent F S α U₀ k)) =
      Submodule.span ℂ (Set.range (eigenRowVec F S α)) :=
  adelicRankAscent_stabilizes (fun i a _ => F i a) S α U₀ k hk

/-- Unified finite-survival constraint level for joint adelic-archimedean families. -/
def AdelicRankSurvivalLevel {n N : ℕ}
    (F : Fin N → GL (Fin n) ℝ → integralLevelGL n → ℂ)
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)))
    (α : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ) → Fin n → ℂ)
    (g₀ : GL (Fin n) 𝔸[ℚ])
    (U : ℕ → Finset (EigenConstraint n S))
    (k : ℕ) : Type :=
  { _u : Unit // adelicEv F g₀ ∉ Submodule.span ℂ (adelicRowVec F S α '' ↑(U k)) }

def adelicRankSurvivalDown {n N : ℕ}
    (F : Fin N → GL (Fin n) ℝ → integralLevelGL n → ℂ)
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)))
    (α : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ) → Fin n → ℂ)
    (g₀ : GL (Fin n) 𝔸[ℚ])
    (U : ℕ → Finset (EigenConstraint n S))
    (hmono : ∀ k, U k ⊆ U (k + 1)) (k : ℕ) :
    AdelicRankSurvivalLevel F S α g₀ U (k + 1) → AdelicRankSurvivalLevel F S α g₀ U k :=
  fun x => ⟨(), fun hm => x.property (Submodule.span_mono (Set.image_mono (hmono k)) hm)⟩

def RankSurvivalLevel {n N : ℕ}
    (F : Fin N → GL (Fin n) ℝ → ℂ)
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)))
    (α : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ) → Fin n → ℂ)
    (g₀ : GL (Fin n) 𝔸[ℚ])
    (U : ℕ → Finset (EigenConstraint n S))
    (k : ℕ) : Type :=
  AdelicRankSurvivalLevel (fun i a _ => F i a) S α g₀ U k

def rankSurvivalDown {n N : ℕ}
    (F : Fin N → GL (Fin n) ℝ → ℂ)
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)))
    (α : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ) → Fin n → ℂ)
    (g₀ : GL (Fin n) 𝔸[ℚ])
    (U : ℕ → Finset (EigenConstraint n S))
    (hmono : ∀ k, U k ⊆ U (k + 1)) (k : ℕ) :
    RankSurvivalLevel F S α g₀ U (k + 1) → RankSurvivalLevel F S α g₀ U k :=
  adelicRankSurvivalDown (fun i a _ => F i a) S α g₀ U hmono k

/-- **Unified Finite Survival Rank Closure** (unit and non-unit uniformly via `glAdelicExtend`). -/
theorem adelic_rank_survival_closure {n N : ℕ}
    (F : Fin N → GL (Fin n) ℝ → integralLevelGL n → ℂ)
    (hZ : ∀ i (γ : GL (Fin n) ℚ) (hγ : ratFinite n γ ∈ integralLevelGL n)
      (a : GL (Fin n) ℝ) (k : integralLevelGL n),
      F i (ratArch n γ * a) (⟨ratFinite n γ, hγ⟩ * k) = F i a k)
    (hcont : ∀ i, Continuous (fun p : GL (Fin n) ℝ × integralLevelGL n => F i p.1 p.2))
    (hbd : ∀ i, ∃ C, ∀ (a : GL (Fin n) ℝ) (k : integralLevelGL n), ‖F i a k‖ ≤ C)
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)))
    (hunr : ∀ i, ∀ p ∉ S, ∀ (u : glK p n) (a : GL (Fin n) ℝ) (k : integralLevelGL n),
      F i a (k * embedIntegralGL n p u) = F i a k)
    (α : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ) → Fin n → ℂ)
    (g₀ : GL (Fin n) 𝔸[ℚ])
    (U₀ : Finset (EigenConstraint n S)) :
    let U := adelicRankAscent F S α U₀
    let hmono := adelicRankAscent_mono F S α U₀
    CompleteSurvival.{0, 0} (adelicRankSurvivalDown F S α g₀ U hmono) ∧
      (Nonempty (Thread (adelicRankSurvivalDown F S α g₀ U hmono)) ↔
        ∀ s : Finset (EigenConstraint n S),
          adelicEv F g₀ ∉ Submodule.span ℂ (adelicRowVec F S α '' ↑s)) ∧
      (Nonempty (Thread (adelicRankSurvivalDown F S α g₀ U hmono)) →
        Nonempty (FormsOfAllRanks.Statement.Eigenform n ℚ)) ∧
      ((∃ k, adelicEv F g₀ ∈ Submodule.span ℂ (adelicRowVec F S α '' ↑(U k))) →
        (∃! d, FirstEmpty (AdelicRankSurvivalLevel F S α g₀ U) d) ∧
        ∀ k, stableImage (adelicRankSurvivalDown F S α g₀ U hmono) k = ∅) := by
  intro U hmono
  have _ : ∀ k, Finite (AdelicRankSurvivalLevel F S α g₀ U k) := fun k => by
    unfold AdelicRankSurvivalLevel; infer_instance
  obtain ⟨hsurv, hor⟩ := complete_survival.{0, 0} (adelicRankSurvivalDown F S α g₀ U hmono)
  have hiff_k : Nonempty (Thread (adelicRankSurvivalDown F S α g₀ U hmono)) ↔
      ∀ k, adelicEv F g₀ ∉ Submodule.span ℂ (adelicRowVec F S α '' ↑(U k)) := by
    rw [hsurv.existence]
    exact ⟨fun h k => (h k).some.property, fun h k => ⟨⟨(), h k⟩⟩⟩
  have hiff : Nonempty (Thread (adelicRankSurvivalDown F S α g₀ U hmono)) ↔
      ∀ s : Finset (EigenConstraint n S),
        adelicEv F g₀ ∉ Submodule.span ℂ (adelicRowVec F S α '' ↑s) := by
    rw [hiff_k]
    constructor
    · intro hk s hmem
      apply hk N
      rw [adelicRankAscent_stabilizes F S α U₀ N le_rfl]
      exact Submodule.span_mono (Set.image_subset_range _ _) hmem
    · intro hs k
      exact hs (U k)
  refine ⟨hsurv, hiff, fun hthr => ?_, fun ⟨k₀, hk₀⟩ => ?_⟩
  · exact gl_adelic_eigenform_rank_criterion F hZ hcont hbd S hunr α g₀ (hiff.mp hthr)
  · rcases hor with hthr | hfail
    · exact ((hiff_k.mp hthr k₀) hk₀).elim
    · exact hfail

theorem rank_survival_closure {n N : ℕ}
    (F : Fin N → GL (Fin n) ℝ → ℂ)
    (hZ : ∀ i (γ : GL (Fin n) ℚ), ratFinite n γ ∈ integralLevelGL n →
      ∀ a : GL (Fin n) ℝ, F i (ratArch n γ * a) = F i a)
    (hcont : ∀ i, Continuous (F i))
    (hbd : ∀ i, ∃ C, ∀ a : GL (Fin n) ℝ, ‖F i a‖ ≤ C)
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)))
    (α : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ) → Fin n → ℂ)
    (g₀ : GL (Fin n) 𝔸[ℚ])
    (U₀ : Finset (EigenConstraint n S)) :
    let U := rankAscent F S α U₀
    let hmono := rankAscent_mono F S α U₀
    CompleteSurvival.{0, 0} (rankSurvivalDown F S α g₀ U hmono) ∧
      (Nonempty (Thread (rankSurvivalDown F S α g₀ U hmono)) ↔
        ∀ s : Finset (EigenConstraint n S),
          eigenEv F g₀ ∉ Submodule.span ℂ (eigenRowVec F S α '' ↑s)) ∧
      (Nonempty (Thread (rankSurvivalDown F S α g₀ U hmono)) →
        Nonempty (FormsOfAllRanks.Statement.Eigenform n ℚ)) ∧
      ((∃ k, eigenEv F g₀ ∈ Submodule.span ℂ (eigenRowVec F S α '' ↑(U k))) →
        (∃! d, FirstEmpty (RankSurvivalLevel F S α g₀ U) d) ∧
        ∀ k, stableImage (rankSurvivalDown F S α g₀ U hmono) k = ∅) :=
  adelic_rank_survival_closure (fun i a _ => F i a) (fun i γ hγ a _ => hZ i γ hγ a)
    (fun i => (hcont i).comp continuous_fst)
    (fun i => let ⟨C, hC⟩ := hbd i; ⟨C, fun a _ => hC a⟩) S (fun _ _ _ _ _ _ => rfl) α g₀ U₀

/-- **Exact Value Stabilization Tower**: records the exact dimension chain `k ↦ finrank (span (U k))`
in `Fin (N + 1)` along `rankAscent`, forcing a unique infinite thread under `CompleteSurvival` whose
entries stabilize at the exact full span `RowSpace` by depth `N`. -/
def exactDimLevel {n N : ℕ}
    (F : Fin N → GL (Fin n) ℝ → ℂ)
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)))
    (α : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ) → Fin n → ℂ)
    (U : ℕ → Finset (EigenConstraint n S)) (k : ℕ) : Type :=
  ∀ i : Fin k, { d : Fin (N + 1) //
    d.val = Module.finrank ℂ (Submodule.span ℂ (eigenRowVec F S α '' ↑(U i.val))) }

def exactDimDown {n N : ℕ}
    (F : Fin N → GL (Fin n) ℝ → ℂ)
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)))
    (α : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ) → Fin n → ℂ)
    (U : ℕ → Finset (EigenConstraint n S)) (k : ℕ) :
    exactDimLevel F S α U (k + 1) → exactDimLevel F S α U k :=
  fun f i => f i.castSucc

theorem exact_dim_survival {n N : ℕ}
    (F : Fin N → GL (Fin n) ℝ → ℂ)
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)))
    (α : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ) → Fin n → ℂ)
    (U₀ : Finset (EigenConstraint n S)) :
    let U := rankAscent F S α U₀
    CompleteSurvival.{0, 0} (exactDimDown F S α U) ∧
      (∃! _th : Thread (exactDimDown F S α U), True) ∧
      ∀ k ≥ N, Submodule.span ℂ (eigenRowVec F S α '' ↑(U k)) =
        Submodule.span ℂ (Set.range (eigenRowVec F S α)) := by
  intro U
  have hlt (i : ℕ) :
      Module.finrank ℂ (Submodule.span ℂ (eigenRowVec F S α '' ↑(U i))) < N + 1 := by
    have hle := Submodule.finrank_le (Submodule.span ℂ (eigenRowVec F S α '' ↑(U i)))
    have hcard : Module.finrank ℂ (Fin N → ℂ) = N := Module.finrank_fin_fun ℂ
    omega
  have _ : ∀ k, Unique (exactDimLevel F S α U k) := fun k => by
    have hi : ∀ i : Fin k, Unique { d : Fin (N + 1) //
        d.val = Module.finrank ℂ (Submodule.span ℂ (eigenRowVec F S α '' ↑(U i.val))) } :=
      fun i =>
        { default := ⟨⟨_, hlt i.val⟩, rfl⟩
          uniq := fun x => Subtype.ext (Fin.ext x.2) }
    exact Pi.unique
  have _ : ∀ k, Finite (exactDimLevel F S α U k) := fun k => inferInstance
  obtain ⟨hsurv, _⟩ := complete_survival.{0, 0} (exactDimDown F S α U)
  refine ⟨hsurv, ⟨⟨fun _ => default, fun _ => Subsingleton.elim _ _⟩, trivial, fun _th _ => ?_⟩,
    fun k hk => rankAscent_stabilizes F S α U₀ k hk⟩
  apply Subtype.ext; funext i; exact Subsingleton.elim _ _

/-- **Exact Value Closure**: when a surviving `RankSurvivalLevel` thread along `rankAscent` spans a
hyperplane together with `eigenEv F g₀` (`RowSpace ⊔ ℂ ∙ ev g₀ = ⊤`), the separating linear
functional `L`, combination coefficients `c : Fin N → ℂ`, and every exact adelic value `φ g` of the
resulting `FormsOfAllRanks.Statement.Eigenform n ℚ` are **uniquely determined**. -/
theorem exact_value_closure_of_thread {n N : ℕ}
    (F : Fin N → GL (Fin n) ℝ → ℂ)
    (hZ : ∀ i (γ : GL (Fin n) ℚ), ratFinite n γ ∈ integralLevelGL n →
      ∀ a : GL (Fin n) ℝ, F i (ratArch n γ * a) = F i a)
    (hcont : ∀ i, Continuous (F i))
    (hbd : ∀ i, ∃ C, ∀ a : GL (Fin n) ℝ, ‖F i a‖ ≤ C)
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)))
    (α : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ) → Fin n → ℂ)
    (g₀ : GL (Fin n) 𝔸[ℚ])
    (U₀ : Finset (EigenConstraint n S))
    (hthr : Thread (rankSurvivalDown F S α g₀ (rankAscent F S α U₀) (rankAscent_mono F S α U₀)))
    (hhyper : Submodule.span ℂ (Set.range (eigenRowVec F S α)) ⊔
      Submodule.span ℂ {eigenEv F g₀} = ⊤) :
    ∃ (e : FormsOfAllRanks.Statement.Eigenform n ℚ)
      (L : (Fin N → ℂ) →ₗ[ℂ] ℂ),
      L (eigenEv F g₀) = 1 ∧
      (∀ r : EigenConstraint n S, L (eigenRowVec F S α r) = 0) ∧
      (∀ L' : (Fin N → ℂ) →ₗ[ℂ] ℂ, L' (eigenEv F g₀) = 1 →
        (∀ r : EigenConstraint n S, L' (eigenRowVec F S α r) = 0) → L' = L) ∧
      (∀ g, e.φ g = ∑ i : Fin N, L (Pi.single i 1) *
        F i (ratArch n (intFactor (finite n g)) * arch n g)) := by
  let RowSpace := Submodule.span ℂ (Set.range (eigenRowVec F S α))
  have hnot : eigenEv F g₀ ∉ RowSpace := by
    dsimp only [RowSpace]
    rw [← rankAscent_stabilizes F S α U₀ N le_rfl]
    exact (hthr.val N).property
  let Q := (Fin N → ℂ) ⧸ RowSpace
  let q : Q := Submodule.mkQ RowSpace (eigenEv F g₀)
  have hq_ne : q ≠ 0 := fun hz => hnot ((Submodule.Quotient.mk_eq_zero RowSpace).mp hz)
  obtain ⟨Kcomp, hcompl⟩ := (Submodule.span ℂ {q}).exists_isCompl
  let L : (Fin N → ℂ) →ₗ[ℂ] ℂ :=
    ((LinearEquiv.toSpanNonzeroSingleton ℂ Q q hq_ne).symm.toLinearMap.comp
      (Submodule.projectionOnto _ _ hcompl)).comp (Submodule.mkQ RowSpace)
  have hL_row (r : EigenConstraint n S) : L (eigenRowVec F S α r) = 0 := by
    have hmem : eigenRowVec F S α r ∈ RowSpace := Submodule.subset_span ⟨r, rfl⟩
    change (LinearEquiv.toSpanNonzeroSingleton ℂ Q q hq_ne).symm
      (Submodule.projectionOnto (Submodule.span ℂ {q}) Kcomp hcompl
        (RowSpace.mkQ (eigenRowVec F S α r))) = 0
    rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero RowSpace).mpr hmem, map_zero, map_zero]
  have hL_mark : L (eigenEv F g₀) = 1 := by
    have hp : Submodule.projectionOnto (Submodule.span ℂ {q}) Kcomp hcompl q =
        ⟨q, Submodule.mem_span_singleton_self q⟩ :=
      Submodule.projectionOnto_apply_left hcompl ⟨q, Submodule.mem_span_singleton_self q⟩
    change (LinearEquiv.toSpanNonzeroSingleton ℂ Q q hq_ne).symm
      (Submodule.projectionOnto (Submodule.span ℂ {q}) Kcomp hcompl q) = 1
    rw [hp]
    exact (LinearEquiv.toSpanNonzeroSingleton ℂ Q q hq_ne).symm_apply_eq.mpr (by simp)
  obtain ⟨e, _, _, _, he_val⟩ := eigenformOfLinearFunctional F hZ hcont hbd S α g₀ L hL_mark hL_row
  have huniq : ∀ L' : (Fin N → ℂ) →ₗ[ℂ] ℂ, L' (eigenEv F g₀) = 1 →
      (∀ r : EigenConstraint n S, L' (eigenRowVec F S α r) = 0) → L' = L := by
    intro L' hL'1 hL'r
    apply LinearMap.ext
    intro v
    have hv_top : v ∈ RowSpace ⊔ Submodule.span ℂ {eigenEv F g₀} := hhyper ▸ Submodule.mem_top
    rw [Submodule.mem_sup] at hv_top
    obtain ⟨u, hu, w, hw, rfl⟩ := hv_top
    rw [Submodule.mem_span_singleton] at hw
    obtain ⟨t, rfl⟩ := hw
    have hL_sub (M : (Fin N → ℂ) →ₗ[ℂ] ℂ)
        (hM : ∀ r : EigenConstraint n S, M (eigenRowVec F S α r) = 0) : M u = 0 := by
      have hu' : u ∈ LinearMap.ker M := Submodule.span_le.mpr (by
        rintro _ ⟨r, rfl⟩; exact LinearMap.mem_ker.mpr (hM r)) hu
      exact LinearMap.mem_ker.mp hu'
    simp only [map_add, map_smul, hL_sub L' hL'r, hL_sub L hL_row, hL'1, hL_mark, zero_add]
  refine ⟨e, L, hL_mark, hL_row, huniq, fun g => ?_⟩
  rw [he_val g]
  have hv : eigenEv F g = ∑ i : Fin N, eigenEv F g i • Pi.single i (1 : ℂ) := by
    ext j
    rw [Finset.sum_apply, Finset.sum_eq_single j]
    · simp
    · intro i _ hij; simp [hij.symm]
    · intro hj; exact (hj (Finset.mem_univ j)).elim
  conv_lhs => rw [hv, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_eq_mul, mul_comm]
  rfl

/-- Iterated `k`-fold `HasSatake` Hecke operator on `GL_n(𝔸[ℚ])`. -/
def heckeWordOp {n : ℕ} (p : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ))
    (ϖ : (LocalField p)ˣ) (j : ℕ) : ℕ → (GL (Fin n) 𝔸[ℚ] → ℂ) → GL (Fin n) 𝔸[ℚ] → ℂ
  | 0, φ, g => φ g
  | k + 1, φ, g =>
    ∑ᶠ x ∈ MulAction.orbit (maximalCompact n p)
        (QuotientGroup.mk (heckeMatrix (n := n) ϖ j) : LocalGL p n ⧸ maximalCompact n p),
      heckeWordOp p ϖ j k φ (g * matrixAt p x.out)

/-- Exact closure of iterated `k`-step Hecke word sums and `unbounded_hecke_move_survival`
threads under `ExactFiniteClearing` (`glIntExtend`). -/
theorem unbounded_hecke_word_exact_closure {n : ℕ}
    (e : FormsOfAllRanks.Statement.Eigenform n ℚ)
    (p : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)) (hp : p ∉ e.S)
    (ϖ : (LocalField p)ˣ) (hϖ : Valued.v ϖ.1 = WithZero.exp (-1 : ℤ))
    (j : ℕ) (lo : 1 ≤ j) (hj : j ≤ n) :
    (∀ k (g : GL (Fin n) 𝔸[ℚ]),
      heckeWordOp p ϖ j k e.φ g =
        ((√(p.asIdeal.absNorm : ℝ) : ℝ) ^ (j * (n - j)) *
          (∑ s ∈ Finset.univ.powersetCard j, ∏ i ∈ s, e.α p i)) ^ k * e.φ g) ∧
    (∀ (F : GL (Fin n) ℝ → ℂ)
      (th : Thread (unboundedHeckeDown n p j hj)) (k : ℕ) (i : Fin k) (g : GL (Fin n) 𝔸[ℚ]),
      let _ : Fintype (Sheets (glK p n) (glHecke p n j)) := localSheetsGLFintype p n j hj
      let idx := Fintype.equivFin (Sheets (glK p n) (glHecke p n j))
      let rep := (idx.symm (th.val k i).val.1).out.val * glHecke p n j
      glIntExtend F (g * matrixAt p rep) =
        F (ratArch n (intFactor (finite n (g * matrixAt p rep))) * arch n (g * matrixAt p rep))) := by
  refine ⟨fun k => ?_, fun F th k i g => rfl⟩
  induction k with
  | zero =>
    intro g
    simp [heckeWordOp]
  | succ k ih =>
    intro g
    have hstep (x : LocalGL p n ⧸ maximalCompact n p) :
        heckeWordOp p ϖ j k e.φ (g * matrixAt p x.out) =
          ((√(p.asIdeal.absNorm : ℝ) : ℝ) ^ (j * (n - j)) *
            (∑ s ∈ Finset.univ.powersetCard j, ∏ i ∈ s, e.α p i)) ^ k *
            e.φ (g * matrixAt p x.out) := ih (g * matrixAt p x.out)
    simp_rw [heckeWordOp, hstep]
    let _ : Fintype (Sheets (glK p n) (glHecke p n j)) := localSheetsGLFintype p n j hj
    have hright : ∀ x k' : LocalGL p n, k' ∈ glK p n →
        e.φ (g * matrixAt p (x * k')) = e.φ (g * matrixAt p x) := fun x k' hk' => by
      rw [_root_.map_mul (matrixAt p), ← mul_assoc]
      exact (e.satake p hp).unramified k' ((SetLike.ext_iff.mp (compact_eq p n) k').mpr hk')
        (g * matrixAt p x)
    have hright_c (c : ℂ) : ∀ x k' : LocalGL p n, k' ∈ glK p n →
        c * e.φ (g * matrixAt p (x * k')) = c * e.φ (g * matrixAt p x) := fun x k' hk' =>
      congrArg (c * ·) (hright x k' hk')
    let c := ((√(p.asIdeal.absNorm : ℝ) : ℝ) ^ (j * (n - j)) *
      (∑ s ∈ Finset.univ.powersetCard j, ∏ i ∈ s, e.α p i))
    have horb_c :
        (∑ᶠ x ∈ MulAction.orbit (maximalCompact n p)
            (QuotientGroup.mk (heckeMatrix (n := n) ϖ j) : LocalGL p n ⧸ maximalCompact n p),
          c ^ k * e.φ (g * matrixAt p x.out)) =
        ∑ s : Sheets (glK p n) (glHecke p n j),
          c ^ k * e.φ (g * matrixAt p (s.out.val * glHecke p n j)) := by
      rw [compact_eq, uniformizer_eq p n ϖ hϖ j]
      exact orbit_sum (glK p n) (glHecke p n j) (fun y => c ^ k * e.φ (g * matrixAt p y))
        (hright_c (c ^ k))
    have horb_1 :
        (∑ᶠ x ∈ MulAction.orbit (maximalCompact n p)
            (QuotientGroup.mk (heckeMatrix (n := n) ϖ j) : LocalGL p n ⧸ maximalCompact n p),
          e.φ (g * matrixAt p x.out)) =
        ∑ s : Sheets (glK p n) (glHecke p n j),
          e.φ (g * matrixAt p (s.out.val * glHecke p n j)) := by
      rw [compact_eq, uniformizer_eq p n ϖ hϖ j]
      exact orbit_sum (glK p n) (glHecke p n j) (fun y => e.φ (g * matrixAt p y)) hright
    rw [horb_c, ← Finset.mul_sum, ← horb_1, (e.satake p hp).hecke ϖ hϖ j lo hj g, pow_succ']
    ring

private lemma unipotent_det_one {R : Type} [CommRing R] {n : ℕ} (k : ℕ) (x : Fin n → Fin n → R) :
    Matrix.GeneralLinearGroup.det (unipotent k x) = 1 := by
  apply Units.ext
  change (unipotent k x).val.det = 1
  have hup : (unipotent k x).val.IsUpperTriangular := by
    intro i j hij
    change j < i at hij
    unfold RamanujanBound.Statement.unipotent
    have hno : ¬(i.val < k ∧ k ≤ j.val) := by omega
    simp [Matrix.add_apply, Matrix.one_apply_ne (ne_of_gt hij), hno]
  rw [Matrix.det_of_isUpperTriangular hup]
  refine Finset.prod_eq_one fun i _ => ?_
  unfold RamanujanBound.Statement.unipotent
  have hno : ¬(i.val < k ∧ k ≤ i.val) := by omega
  simp [Matrix.add_apply, Matrix.one_apply_eq, hno]

private lemma det_mem_intSubring_of_integralLevelGL {n : ℕ} {b : FiniteGL n}
    (hb : b ∈ integralLevelGL n) :
    b.det.val ∈ intSubring ℚ ∧ b.det.inv ∈ intSubring ℚ := by
  have hb_w := (mem_integralLevelGL_iff b).mp hb
  have hdet (M : Matrix (Fin n) (Fin n) 𝔸ᶠ[ℚ])
      (hM : ∀ (w : LocalHecke.Prime) (i j : Fin n), M i j w ∈ LocalInt w) :
      M.det ∈ intSubring ℚ := by
    intro w
    let evW : 𝔸ᶠ[ℚ] →+* LocalField w :=
      { toFun := fun z => z w
        map_one' := rfl
        map_mul' := fun _ _ => rfl
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    change evW M.det ∈ LocalInt w
    rw [Matrix.det_apply', map_sum]
    refine sum_mem fun σ _ => ?_
    change evW (((Equiv.Perm.sign σ : ℤ) : 𝔸ᶠ[ℚ]) * ∏ i : Fin n, M (σ i) i) ∈ LocalInt w
    rw [map_mul, map_intCast, map_prod]
    exact mul_mem (by rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;>
        simp [hs, (LocalInt w).one_mem])
      (prod_mem fun i _ => hM w (σ i) i)
  exact ⟨hdet b.val (fun w i j => (hb_w w).1 i j), hdet b.inv (fun w i j => (hb_w w).2 i j)⟩

/-- **Exact Finite-Survival Obstruction for Determinant-Factored Inputs (`n ≥ 2`)**:
any family `F : Fin N → GL (Fin n) ℝ → ℂ` factoring through `det` fails the cuspidal constraint at
`RankSurvivalLevel` depth `0` (`FirstEmpty _ 0`). -/
theorem det_factor_survival_empty {n N : ℕ} (hn : 1 < n)
    (F : Fin N → GL (Fin n) ℝ → ℂ)
    (hZ : ∀ i (γ : GL (Fin n) ℚ), ratFinite n γ ∈ integralLevelGL n →
      ∀ a : GL (Fin n) ℝ, F i (ratArch n γ * a) = F i a)
    (hdet : ∀ i, ∃ f : ℝˣ → ℂ, ∀ a : GL (Fin n) ℝ, F i a = f a.det)
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)))
    (α : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ) → Fin n → ℂ)
    (g₀ : GL (Fin n) 𝔸[ℚ])
    (U : ℕ → Finset (EigenConstraint n S))
    (hmono : ∀ k, U k ⊆ U (k + 1))
    (hcusp : ∃ (meas : MeasurableSpace (AdeleClass ℚ)) (borel : @BorelSpace (AdeleClass ℚ) _ meas)
        (μ : @Measure (Fin n → Fin n → AdeleClass ℚ)
          (@MeasurableSpace.pi _ _ (fun _ => @MeasurableSpace.pi _ _ (fun _ => meas))))
        (haar : @Measure.IsAddHaarMeasure (Fin n → Fin n → AdeleClass ℚ) _ _
          (@MeasurableSpace.pi _ _ (fun _ => @MeasurableSpace.pi _ _ (fun _ => meas))) μ),
        EigenConstraint.cusp 1 zero_lt_one hn g₀ meas borel μ haar ∈ U 0) :
    (∃! d, FirstEmpty (RankSurvivalLevel F S α g₀ U) d) ∧
      FirstEmpty (RankSurvivalLevel F S α g₀ U) 0 := by
  have _ : ∀ k, Finite (RankSurvivalLevel F S α g₀ U k) := fun k => by
    unfold RankSurvivalLevel AdelicRankSurvivalLevel; infer_instance
  obtain ⟨_, hor⟩ := complete_survival.{0, 0} (rankSurvivalDown F S α g₀ U hmono)
  obtain ⟨meas, borel, μ, haar, hmemU0⟩ := hcusp
  let _ : CompactSpace (AdeleClass ℚ) := compactAdele
  let _ := meas
  let _ := borel
  let _ := haar
  have hconst (i : Fin N) (x : Fin n → Fin n → 𝔸[ℚ]) :
      glIntExtend (F i) (unipotent 1 x * g₀) = glIntExtend (F i) g₀ := by
    obtain ⟨f, hf⟩ := hdet i
    let γ₀ := intFactor (finite n g₀)
    let γ₁ := intFactor (finite n (unipotent 1 x * g₀))
    let δ : GL (Fin n) ℚ := γ₁ * γ₀⁻¹
    let k₁ := ratFinite n γ₁ * finite n (unipotent 1 x * g₀)
    let k₀ := ratFinite n γ₀ * finite n g₀
    have hk₁ : k₁ ∈ integralLevelGL n := intFactor_spec _
    have hk₀ : k₀ ∈ integralLevelGL n := intFactor_spec _
    have hmap_det_mat {R' S' : Type} [CommRing R'] [CommRing S'] (r : R' →+* S')
        (M : Matrix (Fin n) (Fin n) R') :
        (Matrix.map M r).det = r M.det := by
      rw [Matrix.det_apply', Matrix.det_apply', map_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      simp [map_prod]
    have hmap_det_unip {S' : Type} [CommRing S'] (r : 𝔸[ℚ] →+* S') :
        (GeneralLinearGroup.map r (unipotent 1 x)).det = 1 := by
      apply Units.ext
      change (Matrix.map (unipotent 1 x).val r).det = 1
      rw [hmap_det_mat, show (unipotent 1 x).val.det = 1 from congrArg Units.val (unipotent_det_one 1 x),
        map_one]
    have hdet_eq : (ratFinite n δ).det = k₁.det * k₀.det⁻¹ := by
      have h1 : (finite n (unipotent 1 x)).det = 1 := hmap_det_unip _
      have h2 : k₁.det = (ratFinite n γ₁).det * (finite n g₀).det := by
        dsimp [k₁]
        rw [map_mul (finite n), map_mul (Matrix.GeneralLinearGroup.det),
          map_mul (Matrix.GeneralLinearGroup.det), h1, one_mul]
      have h3 : k₀.det = (ratFinite n γ₀).det * (finite n g₀).det := by
        dsimp [k₀]
        rw [map_mul (Matrix.GeneralLinearGroup.det)]
      rw [h2, h3]
      dsimp [δ]
      simp only [map_mul, map_inv]
      group
    have hd_int : algebraMap ℚ 𝔸ᶠ[ℚ] δ.det.val ∈ intSubring ℚ ∧
        algebraMap ℚ 𝔸ᶠ[ℚ] δ.det.inv ∈ intSubring ℚ := by
      have hm1 := (det_mem_intSubring_of_integralLevelGL hk₁).1
      have hm0 := (det_mem_intSubring_of_integralLevelGL hk₀).2
      have hm1i := (det_mem_intSubring_of_integralLevelGL hk₁).2
      have hm0i := (det_mem_intSubring_of_integralLevelGL hk₀).1
      have hmap_val : algebraMap ℚ 𝔸ᶠ[ℚ] δ.det.val = (ratFinite n δ).det.val := by
        change algebraMap ℚ 𝔸ᶠ[ℚ] δ.val.det = (Matrix.map δ.val (algebraMap ℚ 𝔸ᶠ[ℚ])).det
        exact (hmap_det_mat (algebraMap ℚ 𝔸ᶠ[ℚ]) δ.val).symm
      have hmap_inv : algebraMap ℚ 𝔸ᶠ[ℚ] δ.det.inv = (ratFinite n δ).det.inv := by
        change algebraMap ℚ 𝔸ᶠ[ℚ] δ.inv.det = (Matrix.map δ.inv (algebraMap ℚ 𝔸ᶠ[ℚ])).det
        exact (hmap_det_mat (algebraMap ℚ 𝔸ᶠ[ℚ]) δ.inv).symm
      rw [hmap_val, hmap_inv, hdet_eq]
      exact ⟨(intSubring ℚ).mul_mem hm1 hm0, (intSubring ℚ).mul_mem hm0i hm1i⟩
    let ε : GL (Fin n) ℚ :=
      { val := Matrix.diagonal fun j : Fin n => if j.val = 0 then δ.det.val else 1
        inv := Matrix.diagonal fun j : Fin n => if j.val = 0 then δ.det.inv else 1
        val_inv := by
          rw [Matrix.diagonal_mul_diagonal]
          ext i j
          rw [Matrix.diagonal_apply, Matrix.one_apply]
          split_ifs <;> simp [δ.det_ne_zero]
        inv_val := by
          rw [Matrix.diagonal_mul_diagonal]
          ext i j
          rw [Matrix.diagonal_apply, Matrix.one_apply]
          split_ifs <;> simp [δ.det_ne_zero] }
    have hε_mem : ratFinite n ε ∈ integralLevelGL n := by
      have hent_int (q : ℚ) (hq : algebraMap ℚ 𝔸ᶠ[ℚ] q ∈ intSubring ℚ) (w : LocalHecke.Prime) :
          algebraMap ℚ (LocalField w) q ∈ LocalInt w := hq w
      rw [mem_integralLevelGL_iff]
      intro w
      refine ⟨fun i j => ?_, fun i j => ?_⟩
      · change algebraMap ℚ (LocalField w) (ε.val i j) ∈ LocalInt w
        dsimp [ε]
        rw [Matrix.diagonal_apply]
        split_ifs with h1 h2
        · exact hent_int _ hd_int.1 w
        · exact (LocalInt w).one_mem
        · exact (LocalInt w).zero_mem
      · change algebraMap ℚ (LocalField w) (ε.inv i j) ∈ LocalInt w
        dsimp [ε]
        rw [Matrix.diagonal_apply]
        split_ifs with h1 h2
        · exact hent_int _ hd_int.2 w
        · exact (LocalInt w).one_mem
        · exact (LocalInt w).zero_mem
    have hε_det : ε.det = δ.det := by
      apply Units.ext
      change (Matrix.diagonal fun j : Fin n => if j.val = 0 then δ.det.val else 1).det = δ.det.val
      rw [Matrix.det_diagonal]
      have h0 : (⟨0, zero_lt_one.trans hn⟩ : Fin n) ∈ Finset.univ := Finset.mem_univ _
      rw [Finset.prod_eq_single ⟨0, zero_lt_one.trans hn⟩]
      · simp
      · intro j _ hj
        have hj0 : j.val ≠ 0 := fun h => hj (Fin.ext h)
        simp [hj0]
      · intro hj; exact (hj h0).elim
    have hdet_lhs_rhs : (ratArch n γ₁ * arch n (unipotent 1 x * g₀)).det =
        (ratArch n ε * (ratArch n γ₀ * arch n g₀)).det := by
      have harch_u : (arch n (unipotent 1 x)).det = 1 := hmap_det_unip _
      have hmap_det (γ : GL (Fin n) ℚ) :
          (ratArch n γ).det = Units.map (algebraMap ℚ ℝ).toMonoidHom γ.det := by
        apply Units.ext
        change (Matrix.map γ.val (algebraMap ℚ ℝ)).det = algebraMap ℚ ℝ γ.val.det
        exact hmap_det_mat (algebraMap ℚ ℝ) γ.val
      rw [map_mul (arch n), ← mul_assoc, map_mul (Matrix.GeneralLinearGroup.det),
        map_mul (Matrix.GeneralLinearGroup.det), harch_u, mul_one,
        map_mul (Matrix.GeneralLinearGroup.det), map_mul (Matrix.GeneralLinearGroup.det),
        hmap_det γ₁, hmap_det ε, hmap_det γ₀, hε_det]
      have hδ : γ₁.det = δ.det * γ₀.det := by
        dsimp [δ]
        simp only [map_mul, map_inv]
        group
      rw [hδ, map_mul, mul_assoc]
    calc
      glIntExtend (F i) (unipotent 1 x * g₀) = f (ratArch n γ₁ * arch n (unipotent 1 x * g₀)).det :=
        hf _
      _ = f (ratArch n ε * (ratArch n γ₀ * arch n g₀)).det := by rw [hdet_lhs_rhs]
      _ = F i (ratArch n ε * (ratArch n γ₀ * arch n g₀)) := (hf _).symm
      _ = F i (ratArch n γ₀ * arch n g₀) := hZ i ε hε_mem _
      _ = glIntExtend (F i) g₀ := rfl
  have hrow_eq : eigenRowVec F S α (.cusp 1 zero_lt_one hn g₀ meas borel μ haar) =
      (μ.real Set.univ : ℂ) • eigenEv F g₀ := by
    ext i
    dsimp [eigenRowVec, cuspIntegral, eigenEv, adelicRowVec, adelicEv]
    change (∫ x : Fin n → Fin n → AdeleClass ℚ,
        glIntExtend (F i) (unipotent 1 (fun a b => (x a b).out) * g₀) ∂μ) = _
    simp_rw [hconst i]
    simp [integral_const, Complex.real_smul, glIntExtend]
  have hpos : (μ.real Set.univ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr measureReal_univ_pos.ne'
  have hmem : eigenEv F g₀ ∈
      Submodule.span ℂ (eigenRowVec F S α '' ↑(U 0)) := by
    have hr : eigenRowVec F S α (.cusp 1 zero_lt_one hn g₀ meas borel μ haar) ∈
        Submodule.span ℂ (eigenRowVec F S α '' ↑(U 0)) :=
      Submodule.subset_span ⟨_, Finset.mem_coe.mpr hmemU0, rfl⟩
    rw [hrow_eq] at hr
    have hr2 := Submodule.smul_mem (Submodule.span ℂ (eigenRowVec F S α '' ↑(U 0)))
      ((μ.real Set.univ : ℂ)⁻¹) hr
    rwa [smul_smul, inv_mul_cancel₀ hpos, one_smul] at hr2
  have hempty0 : IsEmpty (RankSurvivalLevel F S α g₀ U 0) := ⟨fun x => x.property hmem⟩
  have hfirst0 : FirstEmpty (RankSurvivalLevel F S α g₀ U) 0 :=
    ⟨fun k hk => (Nat.not_lt_zero k hk).elim, fun k _ =>
      ⟨fun x => hempty0.false (project (rankSurvivalDown F S α g₀ U hmono) (Nat.zero_le k) x)⟩⟩
  rcases hor with ⟨⟨t⟩⟩ | ⟨huniq, _⟩
  · exact (hempty0.false (t.val 0)).elim
  · exact ⟨huniq, hfirst0⟩

/-- **Exact Finite-Survival Obstruction for Any `U_k(ℝ)`-Left-Invariant Family (`0 < k < n`)**:
any `GL_n(ℤ)`-invariant family `F` that is left-invariant under real block unipotents
`unipotent k x` fails cuspidality at `RankSurvivalLevel` depth `0` (`FirstEmpty _ 0`) for any
integral-level mark `g₀`. -/
theorem unipotent_invariant_survival_empty {n N k : ℕ} (lo : 0 < k) (hi : k < n)
    (F : Fin N → GL (Fin n) ℝ → ℂ)
    (hZ : ∀ i (γ : GL (Fin n) ℚ), ratFinite n γ ∈ integralLevelGL n →
      ∀ a : GL (Fin n) ℝ, F i (ratArch n γ * a) = F i a)
    (hunip : ∀ i (x : Fin n → Fin n → ℝ) (a : GL (Fin n) ℝ),
      F i (unipotent k x * a) = F i a)
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)))
    (α : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ) → Fin n → ℂ)
    (g₀ : GL (Fin n) 𝔸[ℚ]) (hg₀ : finite n g₀ ∈ integralLevelGL n)
    (U₀ : Finset (EigenConstraint n S))
    (hcusp : ∃ (meas : MeasurableSpace (AdeleClass ℚ)) (borel : @BorelSpace (AdeleClass ℚ) _ meas)
        (μ : @Measure (Fin n → Fin n → AdeleClass ℚ)
          (@MeasurableSpace.pi _ _ (fun _ => @MeasurableSpace.pi _ _ (fun _ => meas))))
        (haar : @Measure.IsAddHaarMeasure (Fin n → Fin n → AdeleClass ℚ) _ _
          (@MeasurableSpace.pi _ _ (fun _ => @MeasurableSpace.pi _ _ (fun _ => meas))) μ),
        EigenConstraint.cusp k lo hi g₀ meas borel μ haar ∈ U₀) :
    let U := rankAscent F S α U₀
    let _hmono := rankAscent_mono F S α U₀
    (∃! d, FirstEmpty (RankSurvivalLevel F S α g₀ U) d) ∧
      FirstEmpty (RankSurvivalLevel F S α g₀ U) 0 := by
  intro U hmono
  have _ : ∀ m, Finite (RankSurvivalLevel F S α g₀ U m) := fun m => by
    unfold RankSurvivalLevel AdelicRankSurvivalLevel; infer_instance
  obtain ⟨_, hor⟩ := complete_survival.{0, 0} (rankSurvivalDown F S α g₀ U hmono)
  obtain ⟨meas, borel, μ, haar, hmemU0⟩ := hcusp
  let _ : CompactSpace (AdeleClass ℚ) := compactAdele
  let _ := meas
  let _ := borel
  let _ := haar
  have hconst (i : Fin N) (x : Fin n → Fin n → 𝔸[ℚ]) :
      glIntExtend (F i) (unipotent k x * g₀) = glIntExtend (F i) g₀ := by
    have hq_ex (a b : Fin n) : ∃ q : ℚ, algebraMap ℚ 𝔸ᶠ[ℚ] q + (x a b).2 ∈ intSubring ℚ := by
      obtain ⟨r, hr⟩ := exists_rat_sub_mem_intSubring (-(x a b).2)
      refine ⟨r, ?_⟩
      have hneg := (intSubring ℚ).neg_mem hr
      convert hneg using 1
      abel
    choose q hq using hq_ex
    let η : GL (Fin n) ℚ := unipotent k q
    have hclear_u : ratFinite n η * finite n (unipotent k x) ∈ integralLevelGL n := by
      have hmap_u (R' S' : Type) [CommRing R'] [CommRing S'] (r : R' →+* S')
          (y : Fin n → Fin n → R') :
          GeneralLinearGroup.map r (unipotent k y) = unipotent k (fun a b => r (y a b)) := by
        apply Units.ext; apply Matrix.ext; intro a b
        change r ((unipotent k y).val a b) = _
        unfold RamanujanBound.Statement.unipotent
        simp only [Matrix.add_apply, map_add, Matrix.one_apply, Matrix.of_apply, apply_ite r,
          map_one, map_zero]
      have hratF : ratFinite n η = unipotent k (fun a b => algebraMap ℚ 𝔸ᶠ[ℚ] (q a b)) :=
        hmap_u ℚ 𝔸ᶠ[ℚ] _ q
      have hfinU : finite n (unipotent k x) = unipotent k (fun a b => (x a b).2) :=
        hmap_u 𝔸[ℚ] 𝔸ᶠ[ℚ] _ x
      rw [hratF, hfinU, ← unipotent_add_mat]
      rw [mem_integralLevelGL_iff]
      intro w
      refine ⟨fun a b => ?_, fun a b => ?_⟩
      · change ((unipotent k (fun r s => algebraMap ℚ 𝔸ᶠ[ℚ] (q r s) + (x r s).2)).val a b) w ∈
          LocalInt w
        unfold RamanujanBound.Statement.unipotent
        simp only [Matrix.add_apply, Matrix.one_apply, Matrix.of_apply]
        by_cases hij : a = b
        · subst hij
          have hno : ¬(a.val < k ∧ k ≤ a.val) := by omega
          simp only [hno, ↓reduceIte, add_zero]
          exact (LocalInt w).one_mem
        · simp only [hij, ↓reduceIte, zero_add]
          split_ifs
          · exact hq a b w
          · exact (LocalInt w).zero_mem
      · change ((unipotent k (fun r s => algebraMap ℚ 𝔸ᶠ[ℚ] (q r s) + (x r s).2)).inv a b) w ∈
          LocalInt w
        unfold RamanujanBound.Statement.unipotent
        simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.of_apply]
        by_cases hij : a = b
        · subst hij
          have hno : ¬(a.val < k ∧ k ≤ a.val) := by omega
          simp only [hno, ↓reduceIte, sub_zero]
          exact (LocalInt w).one_mem
        · simp only [hij, ↓reduceIte, zero_sub]
          split_ifs
          · exact neg_mem (hq a b w)
          · rw [neg_zero]; exact zero_mem _
    have hclear : ratFinite n η * finite n (unipotent k x * g₀) ∈ integralLevelGL n := by
      rw [map_mul (finite n), ← mul_assoc]
      exact (integralLevelGL n).mul_mem hclear_u hg₀
    have hclear0 : ratFinite n 1 * finite n g₀ ∈ integralLevelGL n := by
      rw [map_one, one_mul]; exact hg₀
    rw [glIntExtend_eq_of_clear (hZ i) hclear, glIntExtend_eq_of_clear (hZ i) hclear0,
      map_one, one_mul, map_mul (arch n), ← mul_assoc]
    have hmap_uA : arch n (unipotent k x) = unipotent k (fun a b => Cusp.ratInfRingEquiv (x a b).1) := by
      apply Units.ext; apply Matrix.ext; intro a b
      change Cusp.ratInfRingEquiv (fstAdeleR ((unipotent k x).val a b)) = _
      unfold RamanujanBound.Statement.unipotent
      simp only [Matrix.add_apply, map_add, Matrix.one_apply, Matrix.of_apply,
        apply_ite fstAdeleR, map_one, map_zero]
      split_ifs <;> simp only [map_one, map_zero, add_zero, zero_add] <;> rfl
    have hmap_uQ : ratArch n η = unipotent k (fun a b => (q a b : ℝ)) := by
      apply Units.ext; apply Matrix.ext; intro a b
      change ((unipotent k q).val a b : ℝ) = _
      unfold RamanujanBound.Statement.unipotent
      simp only [Matrix.add_apply, Rat.cast_add, Matrix.one_apply, Matrix.of_apply]
      split_ifs <;> simp
    rw [hmap_uQ, hmap_uA, ← unipotent_add_mat]
    exact hunip i _ (arch n g₀)
  have hrow_eq : eigenRowVec F S α (.cusp k lo hi g₀ meas borel μ haar) =
      (μ.real Set.univ : ℂ) • eigenEv F g₀ := by
    ext i
    dsimp [eigenRowVec, cuspIntegral, eigenEv, adelicRowVec, adelicEv]
    change (∫ x : Fin n → Fin n → AdeleClass ℚ,
        glIntExtend (F i) (unipotent k (fun a b => (x a b).out) * g₀) ∂μ) = _
    simp_rw [hconst i]
    simp [integral_const, Complex.real_smul, glIntExtend]
  have hpos : (μ.real Set.univ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr measureReal_univ_pos.ne'
  have hU0_eq : U 0 = U₀ := rfl
  have hmem : eigenEv F g₀ ∈
      Submodule.span ℂ (eigenRowVec F S α '' ↑(U 0)) := by
    have hr : eigenRowVec F S α (.cusp k lo hi g₀ meas borel μ haar) ∈
        Submodule.span ℂ (eigenRowVec F S α '' ↑(U 0)) :=
      Submodule.subset_span ⟨_, Finset.mem_coe.mpr (hU0_eq ▸ hmemU0), rfl⟩
    rw [hrow_eq] at hr
    have hr2 := Submodule.smul_mem (Submodule.span ℂ (eigenRowVec F S α '' ↑(U 0)))
      ((μ.real Set.univ : ℂ)⁻¹) hr
    rwa [smul_smul, inv_mul_cancel₀ hpos, one_smul] at hr2
  have hempty0 : IsEmpty (RankSurvivalLevel F S α g₀ U 0) := ⟨fun x => x.property hmem⟩
  have hfirst0 : FirstEmpty (RankSurvivalLevel F S α g₀ U) 0 :=
    ⟨fun m hm => (Nat.not_lt_zero m hm).elim, fun m _ =>
      ⟨fun x => hempty0.false (project (rankSurvivalDown F S α g₀ U hmono) (Nat.zero_le m) x)⟩⟩
  rcases hor with ⟨⟨t⟩⟩ | ⟨huniq, _⟩
  · exact (hempty0.false (t.val 0)).elim
  · exact ⟨huniq, hfirst0⟩

private abbrev CompIntGL (n : ℕ) :=
  GL (Fin n) (Π w : LocalHecke.Prime, LocalInt w)

private def compStructRing : (Π w : LocalHecke.Prime, LocalInt w) →+* 𝔸ᶠ[ℚ] where
  toFun := RestrictedProduct.structureMap (fun w : LocalHecke.Prime => LocalField w)
    (fun w => (LocalInt w : Set (LocalField w))) Filter.cofinite
  map_one' := by apply RestrictedProduct.ext; intro w; rfl
  map_mul' _ _ := by apply RestrictedProduct.ext; intro w; rfl
  map_zero' := by apply RestrictedProduct.ext; intro w; rfl
  map_add' _ _ := by apply RestrictedProduct.ext; intro w; rfl

private def coeFin (w : LocalHecke.Prime) : (Π u : LocalHecke.Prime, LocalInt u) →+* LocalField w :=
  (LocalInt w).subtype.comp (Pi.evalRingHom (fun u : LocalHecke.Prime => LocalInt u) w)

private def compToFinite (n : ℕ) : CompIntGL n →* FiniteGL n :=
  GeneralLinearGroup.map compStructRing

private lemma continuous_compToFinite (n : ℕ) : Continuous (compToFinite n) := by
  have hst : Continuous compStructRing :=
    (RestrictedProduct.isEmbedding_structureMap (R := fun w : LocalHecke.Prime => LocalField w)
      (A := fun w => (LocalInt w : Set (LocalField w)))).continuous
  rw [Units.continuous_iff]
  refine ⟨continuous_matrix fun i j => ?_, continuous_matrix fun i j => ?_⟩
  · exact hst.comp (Units.continuous_val.matrix_elem i j)
  · have heq : (fun a : CompIntGL n => (((compToFinite n a)⁻¹).val) i j) =
        (fun a : CompIntGL n => compStructRing ((a⁻¹).val i j)) := by
      funext a; rw [← map_inv (compToFinite n)]; rfl
    rw [heq]
    exact hst.comp ((Units.continuous_iff.mp continuous_id).2.matrix_elem i j)

private def liftCompInt {n : ℕ} (k : FiniteGL n) (hk : k ∈ integralLevelGL n) : CompIntGL n where
  val := Matrix.of fun i j w => ⟨k.val i j w, (mem_integralLevelGL_iff k).mp hk w |>.1 i j⟩
  inv := Matrix.of fun i j w => ⟨k.inv i j w, (mem_integralLevelGL_iff k).mp hk w |>.2 i j⟩
  val_inv := by
    apply Matrix.ext; intro i j; funext w; apply Subtype.ext
    have h1 : (coeFin w).mapMatrix (Matrix.of fun r s u =>
        (⟨k.val r s u, (mem_integralLevelGL_iff k).mp hk u |>.1 r s⟩ : LocalInt u)) =
        (evFin w).mapMatrix k.val := Matrix.ext fun _ _ => rfl
    have h2 : (coeFin w).mapMatrix (Matrix.of fun r s u =>
        (⟨k.inv r s u, (mem_integralLevelGL_iff k).mp hk u |>.2 r s⟩ : LocalInt u)) =
        (evFin w).mapMatrix k.inv := Matrix.ext fun _ _ => rfl
    have hm : (coeFin w).mapMatrix ((Matrix.of fun r s u =>
          (⟨k.val r s u, (mem_integralLevelGL_iff k).mp hk u |>.1 r s⟩ : LocalInt u)) *
        Matrix.of fun r s u =>
          (⟨k.inv r s u, (mem_integralLevelGL_iff k).mp hk u |>.2 r s⟩ : LocalInt u)) =
        (coeFin w).mapMatrix 1 := by
      rw [map_mul, h1, h2, ← map_mul, k.val_inv, map_one, map_one]
    exact congrFun (congrFun hm i) j
  inv_val := by
    apply Matrix.ext; intro i j; funext w; apply Subtype.ext
    have h1 : (coeFin w).mapMatrix (Matrix.of fun r s u =>
        (⟨k.inv r s u, (mem_integralLevelGL_iff k).mp hk u |>.2 r s⟩ : LocalInt u)) =
        (evFin w).mapMatrix k.inv := Matrix.ext fun _ _ => rfl
    have h2 : (coeFin w).mapMatrix (Matrix.of fun r s u =>
        (⟨k.val r s u, (mem_integralLevelGL_iff k).mp hk u |>.1 r s⟩ : LocalInt u)) =
        (evFin w).mapMatrix k.val := Matrix.ext fun _ _ => rfl
    have hm : (coeFin w).mapMatrix ((Matrix.of fun r s u =>
          (⟨k.inv r s u, (mem_integralLevelGL_iff k).mp hk u |>.2 r s⟩ : LocalInt u)) *
        Matrix.of fun r s u =>
          (⟨k.val r s u, (mem_integralLevelGL_iff k).mp hk u |>.1 r s⟩ : LocalInt u)) =
        (coeFin w).mapMatrix 1 := by
      rw [map_mul, h1, h2, ← map_mul, k.inv_val, map_one, map_one]
    exact congrFun (congrFun hm i) j

private def truncComp {n : ℕ} (T : Finset LocalHecke.Prime) (x : CompIntGL n) : CompIntGL n where
  val := Matrix.of fun i j w =>
    if w ∈ T then x.val i j w else (1 : Matrix (Fin n) (Fin n) (LocalInt w)) i j
  inv := Matrix.of fun i j w =>
    if w ∈ T then x.inv i j w else (1 : Matrix (Fin n) (Fin n) (LocalInt w)) i j
  val_inv := by
    apply Matrix.ext; intro i j; funext w
    let evalW := Pi.evalRingHom (fun u : LocalHecke.Prime => LocalInt u) w
    have hm : evalW.mapMatrix ((Matrix.of fun r s u =>
          if u ∈ T then x.val r s u else (1 : Matrix (Fin n) (Fin n) (LocalInt u)) r s) *
        Matrix.of fun r s u =>
          if u ∈ T then x.inv r s u else (1 : Matrix (Fin n) (Fin n) (LocalInt u)) r s) =
        evalW.mapMatrix 1 := by
      rw [map_mul, map_one]
      by_cases hw : w ∈ T
      · have h1 : evalW.mapMatrix (Matrix.of fun r s u =>
            if u ∈ T then x.val r s u else (1 : Matrix (Fin n) (Fin n) (LocalInt u)) r s) =
            evalW.mapMatrix x.val := Matrix.ext fun _ _ => by simp [evalW, hw]
        have h2 : evalW.mapMatrix (Matrix.of fun r s u =>
            if u ∈ T then x.inv r s u else (1 : Matrix (Fin n) (Fin n) (LocalInt u)) r s) =
            evalW.mapMatrix x.inv := Matrix.ext fun _ _ => by simp [evalW, hw]
        rw [h1, h2, ← map_mul, x.val_inv, map_one]
      · have h1 : evalW.mapMatrix (Matrix.of fun r s u =>
            if u ∈ T then x.val r s u else (1 : Matrix (Fin n) (Fin n) (LocalInt u)) r s) = 1 :=
          Matrix.ext fun r s => by simp [evalW, hw]
        have h2 : evalW.mapMatrix (Matrix.of fun r s u =>
            if u ∈ T then x.inv r s u else (1 : Matrix (Fin n) (Fin n) (LocalInt u)) r s) = 1 :=
          Matrix.ext fun r s => by simp [evalW, hw]
        rw [h1, h2, one_mul]
    exact congrFun (congrFun hm i) j
  inv_val := by
    apply Matrix.ext; intro i j; funext w
    let evalW := Pi.evalRingHom (fun u : LocalHecke.Prime => LocalInt u) w
    have hm : evalW.mapMatrix ((Matrix.of fun r s u =>
          if u ∈ T then x.inv r s u else (1 : Matrix (Fin n) (Fin n) (LocalInt u)) r s) *
        Matrix.of fun r s u =>
          if u ∈ T then x.val r s u else (1 : Matrix (Fin n) (Fin n) (LocalInt u)) r s) =
        evalW.mapMatrix 1 := by
      rw [map_mul, map_one]
      by_cases hw : w ∈ T
      · have h1 : evalW.mapMatrix (Matrix.of fun r s u =>
            if u ∈ T then x.inv r s u else (1 : Matrix (Fin n) (Fin n) (LocalInt u)) r s) =
            evalW.mapMatrix x.inv := Matrix.ext fun _ _ => by simp [evalW, hw]
        have h2 : evalW.mapMatrix (Matrix.of fun r s u =>
            if u ∈ T then x.val r s u else (1 : Matrix (Fin n) (Fin n) (LocalInt u)) r s) =
            evalW.mapMatrix x.val := Matrix.ext fun _ _ => by simp [evalW, hw]
        rw [h1, h2, ← map_mul, x.inv_val, map_one]
      · have h1 : evalW.mapMatrix (Matrix.of fun r s u =>
            if u ∈ T then x.inv r s u else (1 : Matrix (Fin n) (Fin n) (LocalInt u)) r s) = 1 :=
          Matrix.ext fun r s => by simp [evalW, hw]
        have h2 : evalW.mapMatrix (Matrix.of fun r s u =>
            if u ∈ T then x.val r s u else (1 : Matrix (Fin n) (Fin n) (LocalInt u)) r s) = 1 :=
          Matrix.ext fun r s => by simp [evalW, hw]
        rw [h1, h2, one_mul]
    exact congrFun (congrFun hm i) j

private lemma unramified_mul_integral_eq {n : ℕ} (φ : GL (Fin n) 𝔸[ℚ] → ℂ)
    (hcont : Continuous φ) (hunr : ∀ w : LocalHecke.Prime, IsUnramified w φ)
    (a' : GL (Fin n) ℝ) (k : FiniteGL n) (hk : k ∈ integralLevelGL n) :
    φ (archEmbed a' * finiteEmbed k) = φ (archEmbed a') := by
  let kComp : CompIntGL n := liftCompInt k hk
  have hcomp_eq : compToFinite n kComp = k := by
    apply Units.ext; apply Matrix.ext; intro i j; apply RestrictedProduct.ext; intro w; rfl
  rw [← hcomp_eq]
  have hstep : ∀ T : Finset LocalHecke.Prime,
      φ (archEmbed a' * finiteEmbed (compToFinite n (truncComp T kComp))) = φ (archEmbed a') := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      have h1 : compToFinite n (truncComp ∅ kComp) = 1 := by
        apply Units.ext; apply Matrix.ext; intro i j; apply RestrictedProduct.ext; intro w
        suffices hev : evFin w ((compToFinite n (truncComp ∅ kComp)).val i j) =
            evFin w ((1 : Matrix (Fin n) (Fin n) 𝔸ᶠ[ℚ]) i j) from hev
        have hl : evFin w ((compToFinite n (truncComp ∅ kComp)).val i j) =
            ((1 : Matrix (Fin n) (Fin n) (LocalInt w)) i j : LocalField w) := rfl
        rw [hl]
        by_cases hij : i = j <;> simp [evFin, Matrix.one_apply, hij]
      have hf1 : finiteEmbed (n := n) 1 = 1 := Units.ext pairMat_one
      rw [h1, hf1, mul_one]
    | @insert w T hw ih =>
      have hk_w : projGLAt n w k ∈ maximalCompact n w := by
        rw [compact_eq w n]
        exact (mem_integralLevelGL_iff k).mp hk w
      have hmul_T : finiteEmbed (compToFinite n (truncComp (insert w T) kComp)) =
          finiteEmbed (compToFinite n (truncComp T kComp)) * matrixAt w (projGLAt n w k) := by
        apply Units.ext; apply Matrix.ext; intro i j; refine Prod.ext ?_ ?_
        · suffices hfst : fstAdeleR ((finiteEmbed (compToFinite n (truncComp (insert w T) kComp))).val i j) =
              fstAdeleR ((finiteEmbed (compToFinite n (truncComp T kComp)) *
                matrixAt w (projGLAt n w k)).val i j) from hfst
          have hfin1 : ∀ x : FiniteGL n, ∀ r s, fstAdeleR ((finiteEmbed x).val r s) =
              (1 : Matrix (Fin n) (Fin n) (InfiniteAdeleRing ℚ)) r s := fun _ _ _ => rfl
          have hmat1 : ∀ l s, fstAdeleR ((matrixAt w (projGLAt n w k)).val l s) =
              (1 : Matrix (Fin n) (Fin n) (InfiniteAdeleRing ℚ)) l s := by
            intro l s
            change fstAdeleR ((1 : Matrix (Fin n) (Fin n) 𝔸[ℚ]) l s +
              adeleAt w (((projGLAt n w k).val - 1) l s)) = _
            rw [map_add]
            have hz : fstAdeleR (adeleAt w (((projGLAt n w k).val - 1) l s)) = 0 := rfl
            rw [hz, add_zero]
            by_cases hls : l = s <;> simp [Matrix.one_apply, hls]
          rw [hfin1, Units.val_mul, Matrix.mul_apply, map_sum]
          have hl : (∑ l, fstAdeleR ((finiteEmbed (compToFinite n (truncComp T kComp))).val i l *
              (matrixAt w (projGLAt n w k)).val l j)) =
              ∑ l, (1 : Matrix (Fin n) (Fin n) (InfiniteAdeleRing ℚ)) i l *
                (1 : Matrix (Fin n) (Fin n) (InfiniteAdeleRing ℚ)) l j :=
            Finset.sum_congr rfl fun l _ => by rw [map_mul, hfin1, hmat1 l j]
          rw [hl, ← Matrix.mul_apply, one_mul]
        · apply RestrictedProduct.ext; intro u
          suffices hsnd : evFin u (sndAdeleR ((finiteEmbed (compToFinite n (truncComp (insert w T) kComp))).val i j)) =
              evFin u (sndAdeleR ((finiteEmbed (compToFinite n (truncComp T kComp)) *
                matrixAt w (projGLAt n w k)).val i j)) from hsnd
          rw [Units.val_mul, Matrix.mul_apply, map_sum, map_sum]
          by_cases huw : u = w
          · subst huw
            have hlhs : evFin u (sndAdeleR ((finiteEmbed (compToFinite n (truncComp (insert u T) kComp))).val i j)) =
                k.val i j u := by
              change ((if u ∈ insert u T then kComp.val i j u else
                (1 : Matrix (Fin n) (Fin n) (LocalInt u)) i j : LocalInt u) : LocalField u) = _
              rw [if_pos (Finset.mem_insert_self u T)]
              rfl
            have hT : ∀ l, evFin u (sndAdeleR ((finiteEmbed (compToFinite n (truncComp T kComp))).val i l)) =
                (1 : Matrix (Fin n) (Fin n) (LocalField u)) i l := fun l => by
              change ((if u ∈ T then kComp.val i l u else
                (1 : Matrix (Fin n) (Fin n) (LocalInt u)) i l : LocalInt u) : LocalField u) = _
              rw [if_neg hw]
              by_cases hil : i = l <;> simp [Matrix.one_apply, hil]
            have hm : ∀ l, evFin u (sndAdeleR ((matrixAt u (projGLAt n u k)).val l j)) = k.val l j u := fun l => by
              change evFin u (sndAdeleR ((1 : Matrix (Fin n) (Fin n) 𝔸[ℚ]) l j +
                adeleAt u (((projGLAt n u k).val - 1) l j))) = k.val l j u
              rw [map_add, map_add]
              have h1s : evFin u (sndAdeleR ((1 : Matrix (Fin n) (Fin n) 𝔸[ℚ]) l j)) =
                  if l = j then 1 else 0 := by
                by_cases hlj : l = j <;> simp [evFin, sndAdeleR, Matrix.one_apply, hlj] <;> rfl
              have h2s : evFin u (sndAdeleR (adeleAt u (((projGLAt n u k).val - 1) l j))) =
                  (k.val l j u - if l = j then 1 else 0) := by
                change (RestrictedProduct.single (fun z => LocalInt z) u
                  ((projGLAt n u k).val l j - (1 : Matrix (Fin n) (Fin n) (LocalField u)) l j)) u = _
                rw [RestrictedProduct.single_eq_same]
                by_cases hlj : l = j <;> simp [Matrix.one_apply, hlj] <;> rfl
              rw [h1s, h2s]
              ring
            have hl : (∑ l, evFin u (sndAdeleR ((finiteEmbed (compToFinite n (truncComp T kComp))).val i l *
                (matrixAt u (projGLAt n u k)).val l j))) =
                ∑ l, (1 : Matrix (Fin n) (Fin n) (LocalField u)) i l * k.val l j u :=
              Finset.sum_congr rfl fun l _ => by
                rw [map_mul, map_mul, hT l, hm l]
            rw [hlhs, hl]
            simp [Matrix.one_apply]
          · have hm : ∀ l, evFin u (sndAdeleR ((matrixAt w (projGLAt n w k)).val l j)) =
                (1 : Matrix (Fin n) (Fin n) (LocalField u)) l j := fun l => by
              change evFin u (sndAdeleR ((1 : Matrix (Fin n) (Fin n) 𝔸[ℚ]) l j +
                adeleAt w (((projGLAt n w k).val - 1) l j))) = _
              rw [map_add, map_add]
              have h1s : evFin u (sndAdeleR ((1 : Matrix (Fin n) (Fin n) 𝔸[ℚ]) l j)) =
                  (1 : Matrix (Fin n) (Fin n) (LocalField u)) l j := by
                by_cases hlj : l = j <;> simp [evFin, sndAdeleR, Matrix.one_apply, hlj] <;> rfl
              have h2s : evFin u (sndAdeleR (adeleAt w (((projGLAt n w k).val - 1) l j))) = 0 := by
                change (RestrictedProduct.single (fun z => LocalInt z) w
                  ((projGLAt n w k).val l j - (1 : Matrix (Fin n) (Fin n) (LocalField w)) l j)) u = 0
                exact RestrictedProduct.single_eq_of_ne _ _ huw
              rw [h1s, h2s, add_zero]
            have hl : (∑ l, evFin u (sndAdeleR ((finiteEmbed (compToFinite n (truncComp T kComp))).val i l *
                (matrixAt w (projGLAt n w k)).val l j))) =
                ∑ l, evFin u (sndAdeleR ((finiteEmbed (compToFinite n (truncComp T kComp))).val i l)) *
                  (1 : Matrix (Fin n) (Fin n) (LocalField u)) l j :=
              Finset.sum_congr rfl fun l _ => by
                rw [map_mul, map_mul, hm l]
            rw [hl, Finset.sum_eq_single j]
            · simp only [Matrix.one_apply_eq, mul_one]
              change ((if u ∈ insert w T then kComp.val i j u else
                (1 : Matrix (Fin n) (Fin n) (LocalInt u)) i j : LocalInt u) : LocalField u) =
                ((if u ∈ T then kComp.val i j u else
                (1 : Matrix (Fin n) (Fin n) (LocalInt u)) i j : LocalInt u) : LocalField u)
              rw [if_congr (Finset.mem_insert.trans (or_iff_right huw)) rfl rfl]
            · intro l _ hlj; simp [Matrix.one_apply_ne hlj]
            · intro hj; exact (hj (Finset.mem_univ j)).elim
      rw [hmul_T, ← mul_assoc, hunr w (projGLAt n w k) hk_w]
      exact ih
  have htend : Filter.Tendsto
      (fun T : Finset LocalHecke.Prime => φ (archEmbed a' * finiteEmbed (compToFinite n (truncComp T kComp))))
      Filter.atTop (𝓝 (φ (archEmbed a' * finiteEmbed (compToFinite n kComp)))) := by
    have ht_comp : Filter.Tendsto (fun T : Finset LocalHecke.Prime => truncComp T kComp)
        Filter.atTop (𝓝 kComp) := by
      rw [Units.isInducing_embedProduct.tendsto_nhds_iff]
      change Filter.Tendsto
          (fun T : Finset LocalHecke.Prime =>
            ((truncComp T kComp).val, MulOpposite.op (truncComp T kComp).inv))
          Filter.atTop (𝓝 (kComp.val, MulOpposite.op kComp.inv))
      rw [nhds_prod_eq]
      refine Filter.Tendsto.prodMk
        (tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j =>
          tendsto_pi_nhds.mpr fun w => ?_)
        (MulOpposite.continuous_op.continuousAt.tendsto.comp
          (tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j =>
            tendsto_pi_nhds.mpr fun w => ?_))
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [Filter.eventually_atTop.mpr ⟨{w}, fun T hT => hT (Finset.mem_singleton_self w)⟩]
          with T hwT
        change _ = (if w ∈ T then kComp.val i j w else _)
        rw [if_pos hwT]
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [Filter.eventually_atTop.mpr ⟨{w}, fun T hT => hT (Finset.mem_singleton_self w)⟩]
          with T hwT
        change _ = (if w ∈ T then kComp.inv i j w else _)
        rw [if_pos hwT]
    have ht_all : Filter.Tendsto
        (fun T : Finset LocalHecke.Prime => archEmbed a' * finiteEmbed (compToFinite n (truncComp T kComp)))
        Filter.atTop (𝓝 (archEmbed a' * finiteEmbed (compToFinite n kComp))) :=
      tendsto_const_nhds.mul (continuous_finiteEmbed.continuousAt.tendsto.comp
        ((continuous_compToFinite n).continuousAt.tendsto.comp ht_comp))
    exact (hcont.continuousAt.tendsto.comp ht_all)
  have htend_const : Filter.Tendsto
      (fun T : Finset LocalHecke.Prime => φ (archEmbed a' * finiteEmbed (compToFinite n (truncComp T kComp))))
      Filter.atTop (𝓝 (φ (archEmbed a'))) :=
    tendsto_const_nhds.congr fun T => (hstep T).symm
  exact tendsto_nhds_unique htend htend_const

/-- **Unified Joint Adelic-Archimedean Identity**: EVERY `GL_n(ℚ)`-left-invariant function
`φ : GL (Fin n) 𝔸[ℚ] → ℂ` (whether unit `S = ∅` or non-unit `S ≠ ∅`) agrees identically with
`glAdelicExtend (fun a k => φ (archEmbed a * finiteEmbed k.val))`. -/
theorem adelic_eq_glAdelicExtend {n : ℕ} (φ : GL (Fin n) 𝔸[ℚ] → ℂ)
    (hleft : ∀ (γ : GL (Fin n) ℚ) (g : GL (Fin n) 𝔸[ℚ]), φ (ratAdele n γ * g) = φ g) :
    ∀ g : GL (Fin n) 𝔸[ℚ],
      φ g = glAdelicExtend (fun a k => φ (archEmbed a * finiteEmbed k.val)) g := by
  intro g
  let γ := intFactor (finite n g)
  let k := ratFinite n γ * finite n g
  have hsplit : ratAdele n γ * g = archEmbed (ratArch n γ * arch n g) * finiteEmbed k := by
    have hmul := (archEmbed_mul_finiteEmbed (ratAdele n γ * g)).symm
    have ha : arch n (ratAdele n γ * g) = ratArch n γ * arch n g := by
      rw [map_mul (arch n), arch_ratAdele]
    have hf : finite n (ratAdele n γ * g) = k := by
      rw [map_mul (finite n), finite_ratAdele]
    rwa [ha, hf] at hmul
  change φ g = φ (archEmbed (ratArch n γ * arch n g) * finiteEmbed k)
  rw [← hsplit, hleft γ g]

/-- Every continuous, `GL_n(ℚ)`-left-invariant, everywhere-unramified function `φ` on
`GL_n(𝔸[ℚ])` agrees identically with the `glIntExtend` lift of its archimedean restriction
`fun a => φ (archEmbed a)` (the unit edge case of `adelic_eq_glAdelicExtend`). -/
theorem unramified_eq_glIntExtend {n : ℕ} (φ : GL (Fin n) 𝔸[ℚ] → ℂ)
    (hcont : Continuous φ)
    (hleft : ∀ (γ : GL (Fin n) ℚ) (g : GL (Fin n) 𝔸[ℚ]), φ (ratAdele n γ * g) = φ g)
    (hunr : ∀ w : LocalHecke.Prime, IsUnramified w φ) :
    ∀ g : GL (Fin n) 𝔸[ℚ], φ g = glIntExtend (fun a => φ (archEmbed a)) g := by
  intro g
  rw [adelic_eq_glAdelicExtend φ hleft g]
  exact unramified_mul_integral_eq φ hcont hunr _ _ (intFactor_spec (finite n g))

private lemma finiteEmbed_mul {n : ℕ} (b₁ b₂ : FiniteGL n) :
    finiteEmbed (b₁ * b₂) = finiteEmbed b₁ * finiteEmbed b₂ := by
  rw [finiteEmbed, finiteEmbed, finiteEmbed, adeleProdGL_mul, one_mul]

/-- **Unified Exact Equivalence for Rank-`n` Eigenforms (Unit and Non-Unit)**:
existence of ANY `FormsOfAllRanks.Statement.Eigenform n ℚ` (arbitrary finite ramification `S`,
unit or non-unit level) is equivalent to the existence of a surviving `AdelicRankSurvivalLevel`
thread along `adelicRankAscent`. -/
theorem eigenform_iff_adelic_rank_thread (n : ℕ) :
    Nonempty (FormsOfAllRanks.Statement.Eigenform n ℚ) ↔
    ∃ (N : ℕ) (F : Fin N → GL (Fin n) ℝ → integralLevelGL n → ℂ)
      (_hZ : ∀ i (γ : GL (Fin n) ℚ) (hγ : ratFinite n γ ∈ integralLevelGL n)
        (a : GL (Fin n) ℝ) (k : integralLevelGL n),
        F i (ratArch n γ * a) (⟨ratFinite n γ, hγ⟩ * k) = F i a k)
      (_hcont : ∀ i, Continuous (fun p : GL (Fin n) ℝ × integralLevelGL n => F i p.1 p.2))
      (_hbd : ∀ i, ∃ C, ∀ (a : GL (Fin n) ℝ) (k : integralLevelGL n), ‖F i a k‖ ≤ C)
      (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)))
      (_hunr : ∀ i, ∀ p ∉ S, ∀ (u : glK p n) (a : GL (Fin n) ℝ) (k : integralLevelGL n),
        F i a (k * embedIntegralGL n p u) = F i a k)
      (α : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ) → Fin n → ℂ)
      (g₀ : GL (Fin n) 𝔸[ℚ]) (U₀ : Finset (EigenConstraint n S)),
      Nonempty (Thread (adelicRankSurvivalDown F S α g₀
        (adelicRankAscent F S α U₀) (adelicRankAscent_mono F S α U₀))) := by
  constructor
  · rintro ⟨e⟩
    let F : Fin 1 → GL (Fin n) ℝ → integralLevelGL n → ℂ :=
      fun _ a k => e.φ (archEmbed a * finiteEmbed k.val)
    have hZ : ∀ i (γ : GL (Fin n) ℚ) (hγ : ratFinite n γ ∈ integralLevelGL n)
        (a : GL (Fin n) ℝ) (k : integralLevelGL n),
        F i (ratArch n γ * a) (⟨ratFinite n γ, hγ⟩ * k) = F i a k := by
      intro _ γ hγ a k
      have hsp : archEmbed (ratArch n γ * a) * finiteEmbed (ratFinite n γ * k.val) =
          ratAdele n γ * (archEmbed a * finiteEmbed k.val) := by
        have hmul := (archEmbed_mul_finiteEmbed (ratAdele n γ * (archEmbed a * finiteEmbed k.val))).symm
        have ha : arch n (ratAdele n γ * (archEmbed a * finiteEmbed k.val)) = ratArch n γ * a := by
          rw [map_mul (arch n), arch_ratAdele, map_mul (arch n), arch_archEmbed,
            arch_finiteEmbed, mul_one]
        have hf : finite n (ratAdele n γ * (archEmbed a * finiteEmbed k.val)) =
            ratFinite n γ * k.val := by
          rw [map_mul (finite n), finite_ratAdele, map_mul (finite n), finite_archEmbed,
            one_mul, finite_finiteEmbed]
        rw [ha, hf] at hmul
        exact hmul.symm
      change e.φ (archEmbed (ratArch n γ * a) * finiteEmbed (ratFinite n γ * k.val)) =
        e.φ (archEmbed a * finiteEmbed k.val)
      rw [hsp]
      exact e.cusp.left γ _
    have hcont : ∀ i, Continuous (fun p : GL (Fin n) ℝ × integralLevelGL n => F i p.1 p.2) :=
      fun _ => e.cusp.continuous.comp
        ((continuous_archEmbed.comp continuous_fst).mul
          (continuous_finiteEmbed.comp (continuous_subtype_val.comp continuous_snd)))
    have hbd : ∀ i, ∃ C, ∀ (a : GL (Fin n) ℝ) (k : integralLevelGL n), ‖F i a k‖ ≤ C :=
      fun _ => let ⟨C, hC⟩ := e.cusp.bounded; ⟨C, fun a k => hC _⟩
    have hunr : ∀ i, ∀ p ∉ e.S, ∀ (u : glK p n) (a : GL (Fin n) ℝ) (k : integralLevelGL n),
        F i a (k * embedIntegralGL n p u) = F i a k := by
      intro _ p hp u a k
      have hmat : matrixAt p u.val = finiteEmbed (embedGLAt n p u.val) := by
        have h1 : archEmbed (1 : GL (Fin n) ℝ) = 1 := by
          rw [archEmbed, map_one]
          apply Units.ext
          exact pairMat_one
        have ha1 : arch n (matrixAt p u.val) = 1 := by
          apply Units.ext; apply Matrix.ext; intro r s
          change inf ((1 : Mat n 𝔸[ℚ]) r s + adeleAt p ((u.val.val - 1) r s)) = _
          have zero (z : LocalField p) : inf (adeleAt p z) = 0 := Cusp.ratInfRingEquiv.map_zero
          rw [map_add, zero, add_zero, Units.val_one, Matrix.one_apply, Matrix.one_apply]
          split <;> simp
        calc
          matrixAt p u.val = archEmbed (arch n (matrixAt p u.val)) *
              finiteEmbed (finite n (matrixAt p u.val)) := (archEmbed_mul_finiteEmbed _).symm
          _ = finiteEmbed (embedGLAt n p u.val) := by rw [ha1, h1, one_mul, matrix_at]
      have hm : archEmbed a * finiteEmbed (k * embedIntegralGL n p u).val =
          (archEmbed a * finiteEmbed k.val) * matrixAt p u.val := by
        change archEmbed a * finiteEmbed (k.val * embedGLAt n p u.val) = _
        rw [finiteEmbed_mul, ← hmat, mul_assoc]
      change e.φ (archEmbed a * finiteEmbed (k * embedIntegralGL n p u).val) =
        e.φ (archEmbed a * finiteEmbed k.val)
      rw [hm]
      exact (e.satake p hp).unramified u.val
        ((SetLike.ext_iff.mp (compact_eq p n) u.val).mpr u.property) _
    obtain ⟨g₀, hg₀⟩ := Function.ne_iff.mp e.cusp.ne_zero
    have heq := adelic_eq_glAdelicExtend e.φ e.cusp.left
    have hrow_zero : ∀ r : EigenConstraint n e.S, adelicRowVec F e.S e.α r = 0 := by
      intro r
      ext i
      cases r with
      | hecke p hp ϖ hϖ j lo hj g =>
        let _ : Fintype (Sheets (glK p n) (glHecke p n j)) := localSheetsGLFintype p n j hj
        dsimp [adelicRowVec, adelicEv]
        have hF0 : ∀ y, glAdelicExtend (F i) y = e.φ y := fun y => (heq y).symm
        simp_rw [hF0]
        have horb := (hecke_orbit_eq_exits p j hj ϖ hϖ (fun y => e.φ (g * matrixAt p y))
          (fun x k hk => by
            rw [_root_.map_mul (matrixAt p), ← mul_assoc]
            exact (e.satake p hp).unramified k ((SetLike.ext_iff.mp (compact_eq p n) k).mpr hk)
              (g * matrixAt p x))).1
        exact sub_eq_zero.mpr (horb.symm.trans ((e.satake p hp).hecke ϖ hϖ j lo hj g))
      | cusp k lo hi g meas borel μ haar =>
        dsimp [adelicRowVec, cuspIntegral]
        have hF0 : ∀ y, glAdelicExtend (F i) y = e.φ y := fun y => (heq y).symm
        simp_rw [hF0]
        exact e.cusp.cuspidal μ k lo hi g
    refine ⟨1, F, hZ, hcont, hbd, e.S, hunr, e.α, g₀, ∅, ?_⟩
    rw [(adelic_rank_survival_closure F hZ hcont hbd e.S hunr e.α g₀ ∅).2.1]
    intro s hmem
    have hbot : Submodule.span ℂ (adelicRowVec F e.S e.α '' ↑s) ≤ ⊥ :=
      Submodule.span_le.mpr (by
        rintro _ ⟨r, _, rfl⟩
        rw [SetLike.mem_coe, Submodule.mem_bot]
        exact hrow_zero r)
    have hbot_mem := hbot hmem
    rw [Submodule.mem_bot] at hbot_mem
    have h0 := congrFun hbot_mem 0
    have hne0 : adelicEv F g₀ 0 ≠ 0 := by
      dsimp [adelicEv]
      rw [← heq g₀]
      exact hg₀
    exact hne0 h0
  · rintro ⟨N, F, hZ, hcont, hbd, S, hunr, α, g₀, U₀, hthr⟩
    have hrank := (adelic_rank_survival_closure F hZ hcont hbd S hunr α g₀ U₀).2.1.mp hthr
    exact adelicEigenformOfRankHyp F hZ hcont hbd S hunr α g₀ hrank

/-- **Exact Equivalence for Everywhere-Unramified Rank-`n` Eigenforms** (unit edge case). -/
theorem unramified_eigenform_iff_rank_thread (n : ℕ) :
    (∃ e : FormsOfAllRanks.Statement.Eigenform n ℚ,
      ∀ w : LocalHecke.Prime, IsUnramified w e.φ) ↔
    ∃ (N : ℕ) (F : Fin N → GL (Fin n) ℝ → ℂ)
      (_hZ : ∀ i (γ : GL (Fin n) ℚ), ratFinite n γ ∈ integralLevelGL n →
        ∀ a : GL (Fin n) ℝ, F i (ratArch n γ * a) = F i a)
      (_hcont : ∀ i, Continuous (F i))
      (_hbd : ∀ i, ∃ C, ∀ a : GL (Fin n) ℝ, ‖F i a‖ ≤ C)
      (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)))
      (α : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ) → Fin n → ℂ)
      (g₀ : GL (Fin n) 𝔸[ℚ]) (U₀ : Finset (EigenConstraint n S)),
      Nonempty (Thread (rankSurvivalDown F S α g₀
        (rankAscent F S α U₀) (rankAscent_mono F S α U₀))) := by
  constructor
  · rintro ⟨e, hunr⟩
    let F : Fin 1 → GL (Fin n) ℝ → ℂ := fun _ a => e.φ (archEmbed a)
    have hZ : ∀ i (γ : GL (Fin n) ℚ), ratFinite n γ ∈ integralLevelGL n →
        ∀ a : GL (Fin n) ℝ, F i (ratArch n γ * a) = F i a := by
      intro _ γ hγ a
      let g₁ : GL (Fin n) 𝔸[ℚ] := archEmbed (ratArch n γ * a)
      have hsp : ratAdele n γ⁻¹ * g₁ = archEmbed a * finiteEmbed (ratFinite n γ⁻¹) := by
        have hmul := (archEmbed_mul_finiteEmbed (ratAdele n γ⁻¹ * g₁)).symm
        have ha : arch n (ratAdele n γ⁻¹ * g₁) = a := by
          rw [map_mul (arch n), arch_ratAdele, arch_archEmbed, map_inv (ratArch n),
            inv_mul_cancel_left]
        have hf : finite n (ratAdele n γ⁻¹ * g₁) = ratFinite n γ⁻¹ := by
          rw [map_mul (finite n), finite_ratAdele, finite_archEmbed, mul_one]
        rw [ha, hf] at hmul
        exact hmul
      have hinv_mem : ratFinite n γ⁻¹ ∈ integralLevelGL n := by
        rw [map_inv (ratFinite n)]
        exact (integralLevelGL n).inv_mem hγ
      change e.φ g₁ = e.φ (archEmbed a)
      dsimp [ratAdele] at hsp
      rw [← e.cusp.left γ⁻¹ g₁, hsp]
      exact unramified_mul_integral_eq e.φ e.cusp.continuous hunr a _ hinv_mem
    have hcont : ∀ i, Continuous (F i) := fun _ => e.cusp.continuous.comp continuous_archEmbed
    have hbd : ∀ i, ∃ C, ∀ a : GL (Fin n) ℝ, ‖F i a‖ ≤ C := fun _ =>
      let ⟨C, hC⟩ := e.cusp.bounded
      ⟨C, fun a => hC (archEmbed a)⟩
    obtain ⟨g₀, hg₀⟩ := Function.ne_iff.mp e.cusp.ne_zero
    have heq := unramified_eq_glIntExtend e.φ e.cusp.continuous e.cusp.left hunr
    have hrow_zero : ∀ r : EigenConstraint n e.S, eigenRowVec F e.S e.α r = 0 := by
      intro r
      ext i
      cases r with
      | hecke p hp ϖ hϖ j lo hj g =>
        let _ : Fintype (Sheets (glK p n) (glHecke p n j)) := localSheetsGLFintype p n j hj
        dsimp [eigenRowVec, eigenEv, adelicRowVec, adelicEv]
        have hF0 : ∀ y, glAdelicExtend (fun a _ => F i a) y = e.φ y := fun y => (heq y).symm
        simp_rw [hF0]
        have horb := (hecke_orbit_eq_exits p j hj ϖ hϖ (fun y => e.φ (g * matrixAt p y))
          (fun x k hk => by
            rw [_root_.map_mul (matrixAt p), ← mul_assoc]
            exact (e.satake p hp).unramified k ((SetLike.ext_iff.mp (compact_eq p n) k).mpr hk)
              (g * matrixAt p x))).1
        exact sub_eq_zero.mpr (horb.symm.trans ((e.satake p hp).hecke ϖ hϖ j lo hj g))
      | cusp k lo hi g meas borel μ haar =>
        dsimp [eigenRowVec, adelicRowVec, cuspIntegral]
        have hF0 : ∀ y, glAdelicExtend (fun a _ => F i a) y = e.φ y := fun y => (heq y).symm
        simp_rw [hF0]
        exact e.cusp.cuspidal μ k lo hi g
    refine ⟨1, F, hZ, hcont, hbd, e.S, e.α, g₀, ∅, ?_⟩
    rw [(rank_survival_closure F hZ hcont hbd e.S e.α g₀ ∅).2.1]
    intro s hmem
    have hbot : Submodule.span ℂ (eigenRowVec F e.S e.α '' ↑s) ≤ ⊥ :=
      Submodule.span_le.mpr (by
        rintro _ ⟨r, _, rfl⟩
        rw [SetLike.mem_coe, Submodule.mem_bot]
        exact hrow_zero r)
    have hbot_mem := hbot hmem
    rw [Submodule.mem_bot] at hbot_mem
    have h0 := congrFun hbot_mem 0
    have hne0 : eigenEv F g₀ 0 ≠ 0 := by
      change glIntExtend (F 0) g₀ ≠ 0
      rw [← heq g₀]
      exact hg₀
    exact hne0 h0
  · rintro ⟨N, F, hZ, hcont, hbd, S, α, g₀, U₀, hthr⟩
    have hrank := (rank_survival_closure F hZ hcont hbd S α g₀ U₀).2.1.mp hthr
    obtain ⟨e, hunr⟩ := eigenformOfRankHyp F hZ hcont hbd S α g₀ hrank
    exact ⟨e, hunr⟩

/-- **Unified Finite-Cutoff Stabilization of `AdelicRankSurvivalLevel`** (unit & non-unit). -/
theorem adelic_rank_cutoff_survival_iff {n N : ℕ}
    (F : Fin N → GL (Fin n) ℝ → integralLevelGL n → ℂ)
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)))
    (α : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ) → Fin n → ℂ)
    (g₀ : GL (Fin n) 𝔸[ℚ])
    (U₀ : Finset (EigenConstraint n S)) :
    let U := adelicRankAscent F S α U₀
    let hmono := adelicRankAscent_mono F S α U₀
    (Nonempty (AdelicRankSurvivalLevel F S α g₀ U N) ↔
      ∀ k, Nonempty (AdelicRankSurvivalLevel F S α g₀ U k)) ∧
    (Nonempty (Thread (adelicRankSurvivalDown F S α g₀ U hmono)) ↔
      Nonempty (AdelicRankSurvivalLevel F S α g₀ U N)) ∧
    (IsEmpty (AdelicRankSurvivalLevel F S α g₀ U N) ↔
      (∃! d, FirstEmpty (AdelicRankSurvivalLevel F S α g₀ U) d) ∧
      ∀ k, stableImage (adelicRankSurvivalDown F S α g₀ U hmono) k = ∅) := by
  intro U hmono
  have _ : ∀ k, Finite (AdelicRankSurvivalLevel F S α g₀ U k) := fun k => by
    unfold AdelicRankSurvivalLevel; infer_instance
  obtain ⟨hsurv, hor⟩ := complete_survival.{0, 0} (adelicRankSurvivalDown F S α g₀ U hmono)
  have hcut : Nonempty (AdelicRankSurvivalLevel F S α g₀ U N) ↔
      ∀ k, Nonempty (AdelicRankSurvivalLevel F S α g₀ U k) := by
    refine ⟨fun ⟨x⟩ k => ⟨⟨(), fun hmem => x.property ?_⟩⟩, fun hall => hall N⟩
    dsimp [U]
    rw [adelicRankAscent_stabilizes F S α U₀ N le_rfl]
    exact Submodule.span_mono (Set.image_subset_range _ _) hmem
  have hthr : Nonempty (Thread (adelicRankSurvivalDown F S α g₀ U hmono)) ↔
      Nonempty (AdelicRankSurvivalLevel F S α g₀ U N) :=
    hsurv.existence.trans hcut.symm
  refine ⟨hcut, hthr, ?_⟩
  constructor
  · intro hemp
    have hno : ¬ Nonempty (Thread (adelicRankSurvivalDown F S α g₀ U hmono)) :=
      fun h => hemp.false (hthr.mp h).some
    rcases hor with ht | hfail
    · exact (hno ht).elim
    · exact hfail
  · rintro ⟨⟨d, hd, _⟩, _⟩
    rw [← not_nonempty_iff]
    intro hne
    have hno : Nonempty (Thread (adelicRankSurvivalDown F S α g₀ U hmono)) := hthr.mpr hne
    exact (hd.2 d le_rfl).false (hno.some.val d)

/-- **Finite-Cutoff Stabilization of `RankSurvivalLevel`** (unit edge case). -/
theorem rank_cutoff_survival_iff {n N : ℕ}
    (F : Fin N → GL (Fin n) ℝ → ℂ)
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)))
    (α : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ) → Fin n → ℂ)
    (g₀ : GL (Fin n) 𝔸[ℚ])
    (U₀ : Finset (EigenConstraint n S)) :
    let U := rankAscent F S α U₀
    let hmono := rankAscent_mono F S α U₀
    (Nonempty (RankSurvivalLevel F S α g₀ U N) ↔
      ∀ k, Nonempty (RankSurvivalLevel F S α g₀ U k)) ∧
    (Nonempty (Thread (rankSurvivalDown F S α g₀ U hmono)) ↔
      Nonempty (RankSurvivalLevel F S α g₀ U N)) ∧
    (IsEmpty (RankSurvivalLevel F S α g₀ U N) ↔
      (∃! d, FirstEmpty (RankSurvivalLevel F S α g₀ U) d) ∧
      ∀ k, stableImage (rankSurvivalDown F S α g₀ U hmono) k = ∅) :=
  adelic_rank_cutoff_survival_iff (fun i a _ => F i a) S α g₀ U₀

/-- **Unified Non-Emptiness ↔ Finite Survival (Unit and Non-Unit)**:
`Nonempty (FormsOfAllRanks.Statement.Eigenform n ℚ)` holds (for arbitrary finite `S`, unit or
non-unit) if and only if some finite joint adelic-archimedean family `(N, F, ...)` survives
`AdelicRankSurvivalLevel` at cutoff `N`; equivalently, emptiness holds if and only if every joint
family hits `FirstEmpty` at `≤ N` with `stableImage = ∅`. -/
theorem eigenform_nonempty_iff_finite_survival (n : ℕ) :
    (Nonempty (FormsOfAllRanks.Statement.Eigenform n ℚ) ↔
    ∃ (N : ℕ) (F : Fin N → GL (Fin n) ℝ → integralLevelGL n → ℂ)
      (_hZ : ∀ i (γ : GL (Fin n) ℚ) (hγ : ratFinite n γ ∈ integralLevelGL n)
        (a : GL (Fin n) ℝ) (k : integralLevelGL n),
        F i (ratArch n γ * a) (⟨ratFinite n γ, hγ⟩ * k) = F i a k)
      (_hcont : ∀ i, Continuous (fun p : GL (Fin n) ℝ × integralLevelGL n => F i p.1 p.2))
      (_hbd : ∀ i, ∃ C, ∀ (a : GL (Fin n) ℝ) (k : integralLevelGL n), ‖F i a k‖ ≤ C)
      (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)))
      (_hunr : ∀ i, ∀ p ∉ S, ∀ (u : glK p n) (a : GL (Fin n) ℝ) (k : integralLevelGL n),
        F i a (k * embedIntegralGL n p u) = F i a k)
      (α : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ) → Fin n → ℂ)
      (g₀ : GL (Fin n) 𝔸[ℚ]) (U₀ : Finset (EigenConstraint n S)),
      Nonempty (AdelicRankSurvivalLevel F S α g₀ (adelicRankAscent F S α U₀) N)) ∧
    (IsEmpty (FormsOfAllRanks.Statement.Eigenform n ℚ) ↔
    ∀ (N : ℕ) (F : Fin N → GL (Fin n) ℝ → integralLevelGL n → ℂ)
      (_hZ : ∀ i (γ : GL (Fin n) ℚ) (hγ : ratFinite n γ ∈ integralLevelGL n)
        (a : GL (Fin n) ℝ) (k : integralLevelGL n),
        F i (ratArch n γ * a) (⟨ratFinite n γ, hγ⟩ * k) = F i a k)
      (_hcont : ∀ i, Continuous (fun p : GL (Fin n) ℝ × integralLevelGL n => F i p.1 p.2))
      (_hbd : ∀ i, ∃ C, ∀ (a : GL (Fin n) ℝ) (k : integralLevelGL n), ‖F i a k‖ ≤ C)
      (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)))
      (_hunr : ∀ i, ∀ p ∉ S, ∀ (u : glK p n) (a : GL (Fin n) ℝ) (k : integralLevelGL n),
        F i a (k * embedIntegralGL n p u) = F i a k)
      (α : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ) → Fin n → ℂ)
      (g₀ : GL (Fin n) 𝔸[ℚ]) (U₀ : Finset (EigenConstraint n S)),
      IsEmpty (AdelicRankSurvivalLevel F S α g₀ (adelicRankAscent F S α U₀) N) ∧
        (∃! d, FirstEmpty (AdelicRankSurvivalLevel F S α g₀ (adelicRankAscent F S α U₀)) d) ∧
        ∀ k, stableImage (adelicRankSurvivalDown F S α g₀
          (adelicRankAscent F S α U₀) (adelicRankAscent_mono F S α U₀)) k = ∅) := by
  have hpos : Nonempty (FormsOfAllRanks.Statement.Eigenform n ℚ) ↔
      ∃ (N : ℕ) (F : Fin N → GL (Fin n) ℝ → integralLevelGL n → ℂ)
        (_hZ : ∀ i (γ : GL (Fin n) ℚ) (hγ : ratFinite n γ ∈ integralLevelGL n)
          (a : GL (Fin n) ℝ) (k : integralLevelGL n),
          F i (ratArch n γ * a) (⟨ratFinite n γ, hγ⟩ * k) = F i a k)
        (_hcont : ∀ i, Continuous (fun p : GL (Fin n) ℝ × integralLevelGL n => F i p.1 p.2))
        (_hbd : ∀ i, ∃ C, ∀ (a : GL (Fin n) ℝ) (k : integralLevelGL n), ‖F i a k‖ ≤ C)
        (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)))
        (_hunr : ∀ i, ∀ p ∉ S, ∀ (u : glK p n) (a : GL (Fin n) ℝ) (k : integralLevelGL n),
          F i a (k * embedIntegralGL n p u) = F i a k)
        (α : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ) → Fin n → ℂ)
        (g₀ : GL (Fin n) 𝔸[ℚ]) (U₀ : Finset (EigenConstraint n S)),
        Nonempty (AdelicRankSurvivalLevel F S α g₀ (adelicRankAscent F S α U₀) N) := by
    rw [eigenform_iff_adelic_rank_thread]
    constructor
    · rintro ⟨N, F, hZ, hcont, hbd, S, hunr, α, g₀, U₀, hthr⟩
      exact ⟨N, F, hZ, hcont, hbd, S, hunr, α, g₀, U₀,
        (adelic_rank_cutoff_survival_iff F S α g₀ U₀).2.1.mp hthr⟩
    · rintro ⟨N, F, hZ, hcont, hbd, S, hunr, α, g₀, U₀, hne⟩
      exact ⟨N, F, hZ, hcont, hbd, S, hunr, α, g₀, U₀,
        (adelic_rank_cutoff_survival_iff F S α g₀ U₀).2.1.mpr hne⟩
  refine ⟨hpos, ?_⟩
  rw [← not_nonempty_iff]
  constructor
  · intro hno N F hZ hcont hbd S hunr α g₀ U₀
    have hemp : IsEmpty (AdelicRankSurvivalLevel F S α g₀ (adelicRankAscent F S α U₀) N) := by
      rw [← not_nonempty_iff]
      intro hne
      exact hno (hpos.mpr ⟨N, F, hZ, hcont, hbd, S, hunr, α, g₀, U₀, hne⟩)
    exact ⟨hemp, (adelic_rank_cutoff_survival_iff F S α g₀ U₀).2.2.mp hemp⟩
  · intro hall ⟨e⟩
    obtain ⟨N, F, hZ, hcont, hbd, S, hunr, α, g₀, U₀, hne⟩ := hpos.mp ⟨e⟩
    exact (hall N F hZ hcont hbd S hunr α g₀ U₀).1.false hne.some

/-- **Non-Emptiness ↔ Finite Survival**: an everywhere-unramified rank-`n` eigenform exists
(`is not empty`) if and only if some finite family `(N, F, hZ, hcont, hbd, S, α, g₀, U₀)` admits
finite survival at the stabilization cutoff `N`; equivalently, emptiness of the unramified
rank-`n` eigenform type holds if and only if *every* such family fails `RankSurvivalLevel` at `N`,
hits a unique `FirstEmpty` cutoff `d`, and has `stableImage = ∅` at every level. -/
theorem unramified_eigenform_nonempty_iff_finite_survival (n : ℕ) :
    ((∃ e : FormsOfAllRanks.Statement.Eigenform n ℚ,
      ∀ w : LocalHecke.Prime, IsUnramified w e.φ) ↔
    ∃ (N : ℕ) (F : Fin N → GL (Fin n) ℝ → ℂ)
      (_hZ : ∀ i (γ : GL (Fin n) ℚ), ratFinite n γ ∈ integralLevelGL n →
        ∀ a : GL (Fin n) ℝ, F i (ratArch n γ * a) = F i a)
      (_hcont : ∀ i, Continuous (F i))
      (_hbd : ∀ i, ∃ C, ∀ a : GL (Fin n) ℝ, ‖F i a‖ ≤ C)
      (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)))
      (α : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ) → Fin n → ℂ)
      (g₀ : GL (Fin n) 𝔸[ℚ]) (U₀ : Finset (EigenConstraint n S)),
      Nonempty (RankSurvivalLevel F S α g₀ (rankAscent F S α U₀) N)) ∧
    ((¬ ∃ e : FormsOfAllRanks.Statement.Eigenform n ℚ,
      ∀ w : LocalHecke.Prime, IsUnramified w e.φ) ↔
    ∀ (N : ℕ) (F : Fin N → GL (Fin n) ℝ → ℂ)
      (_hZ : ∀ i (γ : GL (Fin n) ℚ), ratFinite n γ ∈ integralLevelGL n →
        ∀ a : GL (Fin n) ℝ, F i (ratArch n γ * a) = F i a)
      (_hcont : ∀ i, Continuous (F i))
      (_hbd : ∀ i, ∃ C, ∀ a : GL (Fin n) ℝ, ‖F i a‖ ≤ C)
      (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)))
      (α : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ) → Fin n → ℂ)
      (g₀ : GL (Fin n) 𝔸[ℚ]) (U₀ : Finset (EigenConstraint n S)),
      IsEmpty (RankSurvivalLevel F S α g₀ (rankAscent F S α U₀) N) ∧
        (∃! d, FirstEmpty (RankSurvivalLevel F S α g₀ (rankAscent F S α U₀)) d) ∧
        ∀ k, stableImage (rankSurvivalDown F S α g₀
          (rankAscent F S α U₀) (rankAscent_mono F S α U₀)) k = ∅) := by
  have hpos : (∃ e : FormsOfAllRanks.Statement.Eigenform n ℚ,
        ∀ w : LocalHecke.Prime, IsUnramified w e.φ) ↔
      ∃ (N : ℕ) (F : Fin N → GL (Fin n) ℝ → ℂ)
        (_hZ : ∀ i (γ : GL (Fin n) ℚ), ratFinite n γ ∈ integralLevelGL n →
          ∀ a : GL (Fin n) ℝ, F i (ratArch n γ * a) = F i a)
        (_hcont : ∀ i, Continuous (F i))
        (_hbd : ∀ i, ∃ C, ∀ a : GL (Fin n) ℝ, ‖F i a‖ ≤ C)
        (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)))
        (α : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ) → Fin n → ℂ)
        (g₀ : GL (Fin n) 𝔸[ℚ]) (U₀ : Finset (EigenConstraint n S)),
        Nonempty (RankSurvivalLevel F S α g₀ (rankAscent F S α U₀) N) := by
    rw [unramified_eigenform_iff_rank_thread]
    constructor
    · rintro ⟨N, F, hZ, hcont, hbd, S, α, g₀, U₀, hthr⟩
      exact ⟨N, F, hZ, hcont, hbd, S, α, g₀, U₀,
        (rank_cutoff_survival_iff F S α g₀ U₀).2.1.mp hthr⟩
    · rintro ⟨N, F, hZ, hcont, hbd, S, α, g₀, U₀, hne⟩
      exact ⟨N, F, hZ, hcont, hbd, S, α, g₀, U₀,
        (rank_cutoff_survival_iff F S α g₀ U₀).2.1.mpr hne⟩
  refine ⟨hpos, ?_⟩
  constructor
  · intro hno N F hZ hcont hbd S α g₀ U₀
    have hemp : IsEmpty (RankSurvivalLevel F S α g₀ (rankAscent F S α U₀) N) := by
      rw [← not_nonempty_iff]
      intro hne
      exact hno (hpos.mpr ⟨N, F, hZ, hcont, hbd, S, α, g₀, U₀, hne⟩)
    exact ⟨hemp, (rank_cutoff_survival_iff F S α g₀ U₀).2.2.mp hemp⟩
  · intro hall hex
    obtain ⟨N, F, hZ, hcont, hbd, S, α, g₀, U₀, hne⟩ := hpos.mp hex
    exact (hall N F hZ hcont hbd S α g₀ U₀).1.false hne.some

/-- Rank-1 finite survival witness at cutoff `N = 1`. -/
theorem rank_one_finite_survival :
    ∃ (N : ℕ) (F : Fin N → GL (Fin 1) ℝ → ℂ)
      (_hZ : ∀ i (γ : GL (Fin 1) ℚ), ratFinite 1 γ ∈ integralLevelGL 1 →
        ∀ a : GL (Fin 1) ℝ, F i (ratArch 1 γ * a) = F i a)
      (_hcont : ∀ i, Continuous (F i))
      (_hbd : ∀ i, ∃ C, ∀ a : GL (Fin 1) ℝ, ‖F i a‖ ≤ C)
      (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)))
      (α : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ) → Fin 1 → ℂ)
      (g₀ : GL (Fin 1) 𝔸[ℚ]) (U₀ : Finset (EigenConstraint 1 S)),
      Nonempty (RankSurvivalLevel F S α g₀ (rankAscent F S α U₀) N) := by
  refine (unramified_eigenform_nonempty_iff_finite_survival 1).1.mp ?_
  have hsat : ∀ p : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ),
      HasSatake p (fun _ : GL (Fin 1) 𝔸[ℚ] => (1 : ℂ)) (fun _ => 1) := by
    intro p
    refine ⟨fun _ _ _ => rfl, fun ϖ _ j hj1 hj2 _ => ?_⟩
    have hj : j = 1 := by omega
    subst hj
    have hord : MulAction.orbit (maximalCompact 1 p)
        (QuotientGroup.mk (heckeMatrix (n := 1) ϖ 1) : LocalGL p 1 ⧸ maximalCompact 1 p) =
        {(QuotientGroup.mk (heckeMatrix (n := 1) ϖ 1) : LocalGL p 1 ⧸ maximalCompact 1 p)} := by
      ext x
      rw [MulAction.mem_orbit_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨k, rfl⟩
        have hcomm : (k.val : GL (Fin 1) (LocalField p)) * heckeMatrix ϖ 1 =
            heckeMatrix ϖ 1 * k.val := by
          apply Units.ext; ext i j
          fin_cases i; fin_cases j
          simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_one]
          exact mul_comm _ _
        change QuotientGroup.mk ((k.val : GL (Fin 1) (LocalField p)) * heckeMatrix ϖ 1) =
          QuotientGroup.mk (heckeMatrix ϖ 1)
        rw [hcomm, QuotientGroup.eq, _root_.mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
        exact (maximalCompact 1 p).inv_mem k.property
      · rintro rfl
        exact ⟨1, by simp⟩
    simp [hord]
  refine ⟨⟨fun _ => 1, ∅, fun _ _ => 1, ?_, fun p _ => hsat p⟩, fun w => (hsat w).unramified⟩
  exact ⟨fun h => by simpa using congrFun h 1, continuous_const, ⟨1, fun _ => by simp⟩,
    fun _ _ => rfl, fun μ _ k hk1 hk2 _ => by omega⟩

private lemma hecke_packet_count_eq_zero_of_nc {d : ℕ} (hd : 0 < d) (i j : Fin d × Fin d)
    (hj : (HeckeCoincidence.packet d hd).coincidence j = false) :
    (HeckeCoincidence.packet d hd).countMatrix i j = 0 := by
  by_contra h
  obtain ⟨e, _, eq⟩ := ((HeckeCoincidence.packet d hd).count_positive_iff_child i j).mp
    (Nat.pos_of_ne_zero h)
  have hcoin : (HeckeCoincidence.packet d hd).coincidence
      ((HeckeCoincidence.packet d hd).target i e.1) = true := by
    simp [HeckeCoincidence.packet, Foundations.Substitutions.Model.CompletePacket.coincidence,
      HeckeCoincidence.pair, _root_.PairedOccurrenceEnumeration.separation]
  rw [eq, hj] at hcoin
  contradiction

/-- **General Elimination of Non-Coincident Hecke Channels**: for any carrier size `0 < d`
(in particular `d = Fintype.card (Sheets (glK w n) (glHecke w n j))`) and any noncoincident root
subset `R`, the `LevelCarrier` stationary packet geometry of `HeckeCoincidence.packet d hd` admits
no closed noncoincident class meeting `R`, excluding `(∀ k, det (capacity k) = 0)` in
`stationary_carrier` and proving strictly positive diagonal defect and positive definiteness
`(capacity 1).PosDef` at depth `1`. -/
theorem hecke_packet_posDef_excludes_nc (d : ℕ) (hd : 0 < d)
    (R : Finset (Fin d × Fin d))
    (Rnc : ∀ i ∈ R, (HeckeCoincidence.packet d hd).coincidence i = false) :
    let C := HeckeCoincidence.packet d hd
    let P := Ravel.LevelCarrier.PacketTree.stationary C R Rnc
    (¬ ∃ S, Ravel.LevelCarrier.PacketTree.ClosedClass C S ∧ ∃ i ∈ R, i ∈ S) ∧
    (¬ ∀ k, (P.geometry.capacity k).det = 0) ∧
    (∀ i, 0 < (P.geometry.capacity 1) i i) ∧
    (P.geometry.capacity 1).det ≠ 0 ∧
    (P.geometry.capacity 1).PosDef := by
  intro C P
  have hexit_coin : ∀ i : Fin d × Fin d,
      ∃ l : Fin d × Fin d, ¬ C.coincidence l = false ∧ C.countMatrix i l ≠ 0 := by
    intro i
    by_contra hnone
    push Not at hnone
    have hzero : ∑ l : Fin d × Fin d, (C.countMatrix i l : ℝ) * C.mass l = 0 := by
      refine Finset.sum_eq_zero fun l _ => ?_
      by_cases hl : C.coincidence l = false
      · rw [hecke_packet_count_eq_zero_of_nc hd i l hl, Nat.cast_zero, zero_mul]
      · rw [hnone l hl, Nat.cast_zero, zero_mul]
    rw [C.complete_mass_row i] at hzero
    have hpos : 0 < C.system.beta * C.mass i :=
      mul_pos (zero_lt_one.trans_le C.one_le_beta) (C.mass_positive i)
    exact hpos.ne' hzero
  have hno_closed : ¬ ∃ S, Ravel.LevelCarrier.PacketTree.ClosedClass C S ∧ ∃ i ∈ R, i ∈ S := by
    rintro ⟨S, cl, i, _, hiS⟩
    obtain ⟨l, hl_coin, hl_nz⟩ := hexit_coin i
    exact hl_coin (cl l ((cl i hiS).2 l hl_nz)).1
  have hnot_all : ¬ ∀ k, (P.geometry.capacity k).det = 0 := by
    rw [(Ravel.LevelCarrier.PacketTree.stationary_carrier C R Rnc).1]
    exact hno_closed
  have hdiag : ∀ i : P.geometry.X [], 0 < (P.geometry.capacity 1) i i := by
    intro i
    have hle : 0 ≤ (P.geometry.capacity 1) i i := by
      simpa only [Ravel.LevelCarrier.Geometry.capacity, Matrix.diagonal_apply_eq] using
        P.geometry.capacity_nonneg 1 i
    refine lt_of_le_of_ne hle fun hzero => ?_
    have hmem1 : [()] ∈ P.geometry.level 1 := by
      rw [P.geometry.mem_level]
      exact ⟨⟨trivial, Finset.mem_univ ()⟩, rfl⟩
    have hdef0 : P.geometry.defect [()] i.val = 0 := by
      have hsum0 : ∑ h ∈ P.geometry.level 1, P.geometry.defect h i.val = 0 := by
        simpa only [Ravel.LevelCarrier.Geometry.capacity, Matrix.diagonal_apply_eq] using hzero.symm
      exact (Finset.sum_eq_zero_iff_of_nonneg fun h hh =>
        P.geometry.defect_nonneg i.2 h ((P.geometry.mem_level 1 h).mp hh).1).mp hsum0 [()] hmem1
    rw [P.geometry.defect_cons [] (Finset.mem_univ ()) i.val,
      P.geometry.defect_root i.2, mul_zero, zero_add] at hdef0
    have he_pos : P.geometry.e [] () i.val = 0 := by
      have hsum : ∑ k ∈ P.geometry.X [], (P.geometry.path [] i.val k : ℝ) * P.geometry.e [] () k =
          P.geometry.e [] () i.val := by
        rw [Finset.sum_eq_single i.val]
        · simp [Ravel.LevelCarrier.Geometry.path]
        · intro k _ hki
          have : i.val ≠ k := hki.symm
          simp [Ravel.LevelCarrier.Geometry.path, this]
        · intro hi; exact (hi i.2).elim
      rwa [hsum] at hdef0
    obtain ⟨l, hl_coin, hl_nz⟩ := hexit_coin i.val
    exact hl_nz ((P.exit_eq_zero_iff [] () i.val).mp he_pos l hl_coin)
  have hdet : (P.geometry.capacity 1).det ≠ 0 := (P.geometry.regular_iff 1).mp hdiag
  have hposDef : (P.geometry.capacity 1).PosDef := (P.geometry.posDef_capacity_iff 1).mpr hdet
  exact ⟨hno_closed, hnot_all, hdiag, hdet, hposDef⟩

/-- Specialization of `hecke_packet_posDef_excludes_nc` to the `GL_n(ℚ_w)` sheet packet
at any rank `n`, prime `w`, and `j ≤ n`. -/
theorem gl_hecke_packet_posDef (n : ℕ) (w : LocalHecke.Prime) (j : ℕ) (_hj : j ≤ n)
    [Fintype (Sheets (glK w n) (glHecke w n j))]
    (R : Finset (Fin (Fintype.card (Sheets (glK w n) (glHecke w n j))) ×
      Fin (Fintype.card (Sheets (glK w n) (glHecke w n j)))))
    (Rnc : ∀ i ∈ R, (HeckeCoincidence.packet
      (Fintype.card (Sheets (glK w n) (glHecke w n j))) Fintype.card_pos).coincidence i = false) :
    let d := Fintype.card (Sheets (glK w n) (glHecke w n j))
    let C := HeckeCoincidence.packet d Fintype.card_pos
    let P := Ravel.LevelCarrier.PacketTree.stationary C R Rnc
    (¬ ∃ S, Ravel.LevelCarrier.PacketTree.ClosedClass C S ∧ ∃ i ∈ R, i ∈ S) ∧
    (¬ ∀ k, (P.geometry.capacity k).det = 0) ∧
    (∀ i, 0 < (P.geometry.capacity 1) i i) ∧
    (P.geometry.capacity 1).det ≠ 0 ∧
    (P.geometry.capacity 1).PosDef :=
  hecke_packet_posDef_excludes_nc _ Fintype.card_pos R Rnc

/-- **Unified Span / Finite-Survival Equivalence (Unit and Non-Unit)**: for any rank `n` and any
continuous bounded joint `GL_n(ℤ)`-invariant family `F : Fin N → GL (Fin n) ℝ → integralLevelGL n → ℂ`
unramified away from `S`, existence of a cuspidal `S`-unramified Hecke eigenform in the
`glAdelicExtend`-span of `F` is equivalent to `AdelicRankSurvivalLevel` at cutoff `N`. -/
theorem adelic_span_eigenform_iff_rank_survival {n N : ℕ}
    (F : Fin N → GL (Fin n) ℝ → integralLevelGL n → ℂ)
    (hZ : ∀ i (γ : GL (Fin n) ℚ) (hγ : ratFinite n γ ∈ integralLevelGL n)
      (a : GL (Fin n) ℝ) (k : integralLevelGL n),
      F i (ratArch n γ * a) (⟨ratFinite n γ, hγ⟩ * k) = F i a k)
    (hcont : ∀ i, Continuous (fun p : GL (Fin n) ℝ × integralLevelGL n => F i p.1 p.2))
    (hbd : ∀ i, ∃ C, ∀ (a : GL (Fin n) ℝ) (k : integralLevelGL n), ‖F i a k‖ ≤ C)
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)))
    (hunr : ∀ i, ∀ p ∉ S, ∀ (u : glK p n) (a : GL (Fin n) ℝ) (k : integralLevelGL n),
      F i a (k * embedIntegralGL n p u) = F i a k)
    (α : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ) → Fin n → ℂ)
    (g₀ : GL (Fin n) 𝔸[ℚ])
    (U₀ : Finset (EigenConstraint n S)) :
    let U := adelicRankAscent F S α U₀
    let hmono := adelicRankAscent_mono F S α U₀
    (∃ φ : GL (Fin n) 𝔸[ℚ] → ℂ,
      (∃ c : Fin N → ℂ, ∀ g, φ g = ∑ i : Fin N, c i * glAdelicExtend (F i) g) ∧
      φ g₀ ≠ 0 ∧ IsCuspForm φ ∧
      ∀ p ∉ S, HasSatake p φ (α p)) ↔
    Nonempty (AdelicRankSurvivalLevel F S α g₀ U N) ∧
    (∀ k, Nonempty (AdelicRankSurvivalLevel F S α g₀ U k)) ∧
    Nonempty (Thread (adelicRankSurvivalDown F S α g₀ U hmono)) := by
  intro U hmono
  constructor
  · rintro ⟨φ, ⟨c, hφ_eq⟩, hφ_g₀, hcusp, hsat⟩
    let L : (Fin N → ℂ) →ₗ[ℂ] ℂ :=
      { toFun := fun v => ∑ i : Fin N, c i * v i
        map_add' := fun v w => by
          simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
        map_smul' := fun a v => by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring }
    have hL_row : ∀ r : EigenConstraint n S, L (adelicRowVec F S α r) = 0 := by
      intro r
      cases r with
      | hecke p hp ϖ hϖ j lo hj g =>
        let _ : Fintype (Sheets (glK p n) (glHecke p n j)) := localSheetsGLFintype p n j hj
        dsimp [L, adelicRowVec, adelicEv]
        simp only [mul_sub, Finset.sum_sub_distrib]
        have hright_phi : ∀ x k : LocalGL p n, k ∈ glK p n →
            φ (g * matrixAt p (x * k)) = φ (g * matrixAt p x) := fun x k hk => by
          rw [_root_.map_mul (matrixAt p), ← mul_assoc]
          exact (hsat p hp).unramified k ((SetLike.ext_iff.mp (compact_eq p n) k).mpr hk)
            (g * matrixAt p x)
        let d := Fintype.card (Sheets (glK p n) (glHecke p n j))
        let hd : 0 < d := Fintype.card_pos
        let idx := Fintype.equivFin (Sheets (glK p n) (glHecke p n j))
        let r : Fin d × Fin d := (⟨0, hd⟩, ⟨0, hd⟩)
        have h1 :
            (∑ i : Fin N, c i * ∑ e ∈ HeckeCoincidence.exits hd r,
              glAdelicExtend (F i) (g * matrixAt p ((idx.symm e.1).out.val * glHecke p n j))) =
            ∑ e ∈ HeckeCoincidence.exits hd r,
              φ (g * matrixAt p ((idx.symm e.1).out.val * glHecke p n j)) := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [hφ_eq]
        have horb := (hecke_orbit_eq_exits p j hj ϖ hϖ
          (fun y => φ (g * matrixAt p y)) hright_phi).1
        have h2 :
            (∑ i : Fin N, c i * ((√(p.asIdeal.absNorm : ℝ) : ℝ) ^ (j * (n - j)) *
              (∑ s ∈ Finset.univ.powersetCard j, ∏ i ∈ s, α p i) * glAdelicExtend (F i) g)) =
            (√(p.asIdeal.absNorm : ℝ) : ℝ) ^ (j * (n - j)) *
              (∑ s ∈ Finset.univ.powersetCard j, ∏ i ∈ s, α p i) * φ g := by
          rw [hφ_eq]
          conv_rhs => rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [mul_left_comm, mul_assoc]
        have hdiff :
            (∑ i : Fin N, c i * ∑ e ∈ HeckeCoincidence.exits hd r,
              glAdelicExtend (F i) (g * matrixAt p ((idx.symm e.1).out.val * glHecke p n j))) -
            (∑ i : Fin N, c i * ((√(p.asIdeal.absNorm : ℝ) : ℝ) ^ (j * (n - j)) *
              (∑ s ∈ Finset.univ.powersetCard j, ∏ i ∈ s, α p i) * glAdelicExtend (F i) g)) = 0 := by
          rw [h1, h2]
          exact sub_eq_zero.mpr (horb.symm.trans ((hsat p hp).hecke ϖ hϖ j lo hj g))
        exact hdiff
      | cusp k lo hi g meas borel μ haar =>
        let _ := meas
        let _ := borel
        let _ := haar
        dsimp [L, adelicRowVec, cuspIntegral]
        have hint (i : Fin N) :
            MeasureTheory.Integrable (fun x : Fin n → Fin n → AdeleClass ℚ =>
              c i * glAdelicExtend (F i) (unipotent k (fun a b => (x a b).out) * g)) μ :=
          (integrable_cusp_slice (glAdelicExtend (F i))
            (glAdelicExtend_continuous (hZ i) (hcont i)) (glAdelicExtend_left (hZ i))
            k g meas borel μ haar).const_mul (c i)
        have hcmul :
            (∑ i : Fin N, c i * ∫ x, glAdelicExtend (F i)
                (unipotent k (fun a b => (x a b).out) * g) ∂μ) =
            ∑ i : Fin N, ∫ x, c i * glAdelicExtend (F i)
                (unipotent k (fun a b => (x a b).out) * g) ∂μ :=
          Finset.sum_congr rfl fun i _ => (MeasureTheory.integral_const_mul _ _).symm
        rw [hcmul, ← MeasureTheory.integral_finsetSum _ fun i _ => hint i]
        simp_rw [← hφ_eq]
        exact hcusp.cuspidal μ k lo hi g
    have hL_ev : L (adelicEv F g₀) ≠ 0 := by
      dsimp [L, adelicEv]
      rwa [← hφ_eq g₀]
    have hneN : Nonempty (AdelicRankSurvivalLevel F S α g₀ U N) := by
      refine ⟨⟨(), fun hmem => hL_ev ?_⟩⟩
      exact (Submodule.span_le.mpr (by
        rintro _ ⟨r, _, rfl⟩
        exact LinearMap.mem_ker.mpr (hL_row r)) hmem)
    exact ⟨hneN, (adelic_rank_cutoff_survival_iff F S α g₀ U₀).1.mp hneN,
      (adelic_rank_cutoff_survival_iff F S α g₀ U₀).2.1.mpr hneN⟩
  · rintro ⟨hneN, _, _⟩
    have hnot : adelicEv F g₀ ∉ Submodule.span ℂ (Set.range (adelicRowVec F S α)) := by
      intro hmem
      apply hneN.some.property
      dsimp [U]
      rwa [adelicRankAscent_stabilizes F S α U₀ N le_rfl]
    let RowSpace := Submodule.span ℂ (Set.range (adelicRowVec F S α))
    let q : (Fin N → ℂ) ⧸ RowSpace := Submodule.mkQ RowSpace (adelicEv F g₀)
    have hq_ne : q ≠ 0 := fun hz => hnot ((Submodule.Quotient.mk_eq_zero RowSpace).mp hz)
    obtain ⟨Kcomp, hcompl⟩ := (Submodule.span ℂ {q}).exists_isCompl
    let L : (Fin N → ℂ) →ₗ[ℂ] ℂ :=
      ((LinearEquiv.toSpanNonzeroSingleton ℂ ((Fin N → ℂ) ⧸ RowSpace) q hq_ne).symm.toLinearMap.comp
        (Submodule.projectionOnto _ _ hcompl)).comp (Submodule.mkQ RowSpace)
    have hL_row (r : EigenConstraint n S) : L (adelicRowVec F S α r) = 0 := by
      have hmem : adelicRowVec F S α r ∈ RowSpace := Submodule.subset_span ⟨r, rfl⟩
      change (LinearEquiv.toSpanNonzeroSingleton ℂ _ q hq_ne).symm
        (Submodule.projectionOnto (Submodule.span ℂ {q}) Kcomp hcompl
          (RowSpace.mkQ (adelicRowVec F S α r))) = 0
      rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero RowSpace).mpr hmem, map_zero, map_zero]
    have hL_mark : L (adelicEv F g₀) = 1 := by
      have hp : Submodule.projectionOnto (Submodule.span ℂ {q}) Kcomp hcompl q =
          ⟨q, Submodule.mem_span_singleton_self q⟩ :=
        Submodule.projectionOnto_apply_left hcompl ⟨q, Submodule.mem_span_singleton_self q⟩
      change (LinearEquiv.toSpanNonzeroSingleton ℂ _ q hq_ne).symm
        (Submodule.projectionOnto (Submodule.span ℂ {q}) Kcomp hcompl q) = 1
      rw [hp]
      exact (LinearEquiv.toSpanNonzeroSingleton ℂ _ q hq_ne).symm_apply_eq.mpr (by simp)
    obtain ⟨e, heS, heα, _, he_val⟩ :=
      adelicEigenformOfLinearFunctional F hZ hcont hbd S hunr α g₀ L hL_mark hL_row
    refine ⟨e.φ, ⟨fun i => L (Pi.single i 1), fun g => ?_⟩, ?_, e.cusp, ?_⟩
    · rw [he_val g]
      have hv : adelicEv F g = ∑ i : Fin N, adelicEv F g i • Pi.single i (1 : ℂ) := by
        ext j
        rw [Finset.sum_apply, Finset.sum_eq_single j]
        · simp
        · intro i _ hij; simp [hij.symm]
        · intro hj; exact (hj (Finset.mem_univ j)).elim
      conv_lhs => rw [hv, map_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_comm]; rfl
    · rw [he_val g₀, hL_mark]
      exact one_ne_zero
    · intro p hp
      simpa only [heS, heα] using e.satake p (by rwa [heS])

/-- Unit edge case of `adelic_span_eigenform_iff_rank_survival`. -/
theorem arch_span_eigenform_iff_rank_survival {n N : ℕ}
    (F : Fin N → GL (Fin n) ℝ → ℂ)
    (hZ : ∀ i (γ : GL (Fin n) ℚ), ratFinite n γ ∈ integralLevelGL n →
      ∀ a : GL (Fin n) ℝ, F i (ratArch n γ * a) = F i a)
    (hcont : ∀ i, Continuous (F i))
    (hbd : ∀ i, ∃ C, ∀ a : GL (Fin n) ℝ, ‖F i a‖ ≤ C)
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)))
    (α : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ) → Fin n → ℂ)
    (g₀ : GL (Fin n) 𝔸[ℚ])
    (U₀ : Finset (EigenConstraint n S)) :
    let U := rankAscent F S α U₀
    let hmono := rankAscent_mono F S α U₀
    (∃ φ : GL (Fin n) 𝔸[ℚ] → ℂ,
      (∃ c : Fin N → ℂ, ∀ g, φ g = ∑ i : Fin N, c i * glIntExtend (F i) g) ∧
      φ g₀ ≠ 0 ∧ IsCuspForm φ ∧
      ∀ p ∉ S, HasSatake p φ (α p)) ↔
    Nonempty (RankSurvivalLevel F S α g₀ U N) ∧
    (∀ k, Nonempty (RankSurvivalLevel F S α g₀ U k)) ∧
    Nonempty (Thread (rankSurvivalDown F S α g₀ U hmono)) :=
  adelic_span_eigenform_iff_rank_survival (fun i a _ => F i a) (fun i γ hγ a _ => hZ i γ hγ a)
    (fun i => (hcont i).comp continuous_fst)
    (fun i => let ⟨C, hC⟩ := hbd i; ⟨C, fun a _ => hC a⟩) S (fun _ _ _ _ _ _ => rfl) α g₀ U₀

/-- **Unified Exclusion of Joint-`U_k`-Invariant Families (`0 < k < n`)**: any joint `GL_n(ℤ)`-invariant
family `F : Fin N → GL (Fin n) ℝ → integralLevelGL n → ℂ` left-invariant under the simultaneous
`(unipotent k x_∞, unipotent k x_fin)` action fails cuspidality at `AdelicRankSurvivalLevel`
depth `0` (`FirstEmpty _ 0`). -/
theorem adelic_unipotent_invariant_survival_empty {n N k : ℕ} (lo : 0 < k) (hi : k < n)
    (F : Fin N → GL (Fin n) ℝ → integralLevelGL n → ℂ)
    (hZ : ∀ i (γ : GL (Fin n) ℚ) (hγ : ratFinite n γ ∈ integralLevelGL n)
      (a : GL (Fin n) ℝ) (f : integralLevelGL n),
      F i (ratArch n γ * a) (⟨ratFinite n γ, hγ⟩ * f) = F i a f)
    (hunip : ∀ i (x : Fin n → Fin n → ℝ) (y : Fin n → Fin n → 𝔸ᶠ[ℚ])
      (hy : unipotent k y ∈ integralLevelGL n) (a : GL (Fin n) ℝ) (f : integralLevelGL n),
      F i (unipotent k x * a) (⟨unipotent k y, hy⟩ * f) = F i a f)
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)))
    (α : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ) → Fin n → ℂ)
    (g₀ : GL (Fin n) 𝔸[ℚ]) (hg₀ : finite n g₀ ∈ integralLevelGL n)
    (U₀ : Finset (EigenConstraint n S))
    (hcusp : ∃ (meas : MeasurableSpace (AdeleClass ℚ)) (borel : @BorelSpace (AdeleClass ℚ) _ meas)
        (μ : @Measure (Fin n → Fin n → AdeleClass ℚ)
          (@MeasurableSpace.pi _ _ (fun _ => @MeasurableSpace.pi _ _ (fun _ => meas))))
        (haar : @Measure.IsAddHaarMeasure (Fin n → Fin n → AdeleClass ℚ) _ _
          (@MeasurableSpace.pi _ _ (fun _ => @MeasurableSpace.pi _ _ (fun _ => meas))) μ),
        EigenConstraint.cusp k lo hi g₀ meas borel μ haar ∈ U₀) :
    let U := adelicRankAscent F S α U₀
    let _hmono := adelicRankAscent_mono F S α U₀
    (∃! d, FirstEmpty (AdelicRankSurvivalLevel F S α g₀ U) d) ∧
      FirstEmpty (AdelicRankSurvivalLevel F S α g₀ U) 0 := by
  intro U hmono
  have _ : ∀ m, Finite (AdelicRankSurvivalLevel F S α g₀ U m) := fun m => by
    unfold AdelicRankSurvivalLevel; infer_instance
  obtain ⟨_, hor⟩ := complete_survival.{0, 0} (adelicRankSurvivalDown F S α g₀ U hmono)
  obtain ⟨meas, borel, μ, haar, hmemU0⟩ := hcusp
  let _ : CompactSpace (AdeleClass ℚ) := compactAdele
  let _ := meas
  let _ := borel
  let _ := haar
  have hconst (i : Fin N) (x : Fin n → Fin n → 𝔸[ℚ]) :
      glAdelicExtend (F i) (unipotent k x * g₀) = glAdelicExtend (F i) g₀ := by
    have hq_ex (a b : Fin n) : ∃ q : ℚ, algebraMap ℚ 𝔸ᶠ[ℚ] q + (x a b).2 ∈ intSubring ℚ := by
      obtain ⟨r, hr⟩ := exists_rat_sub_mem_intSubring (-(x a b).2)
      refine ⟨r, ?_⟩
      have hneg := (intSubring ℚ).neg_mem hr
      convert hneg using 1
      abel
    choose q hq using hq_ex
    let η : GL (Fin n) ℚ := unipotent k q
    let yFin : Fin n → Fin n → 𝔸ᶠ[ℚ] := fun a b => algebraMap ℚ 𝔸ᶠ[ℚ] (q a b) + (x a b).2
    have hmap_u (R' S' : Type) [CommRing R'] [CommRing S'] (r : R' →+* S')
        (y : Fin n → Fin n → R') :
        GeneralLinearGroup.map r (unipotent k y) = unipotent k (fun a b => r (y a b)) := by
      apply Units.ext; apply Matrix.ext; intro a b
      change r ((unipotent k y).val a b) = _
      unfold RamanujanBound.Statement.unipotent
      simp only [Matrix.add_apply, map_add, Matrix.one_apply, Matrix.of_apply, apply_ite r,
        map_one, map_zero]
    have hfin_eq : ratFinite n η * finite n (unipotent k x) = unipotent k yFin := by
      have hratF : ratFinite n η = unipotent k (fun a b => algebraMap ℚ 𝔸ᶠ[ℚ] (q a b)) :=
        hmap_u ℚ 𝔸ᶠ[ℚ] _ q
      have hfinU : finite n (unipotent k x) = unipotent k (fun a b => (x a b).2) :=
        hmap_u 𝔸[ℚ] 𝔸ᶠ[ℚ] _ x
      rw [hratF, hfinU, ← unipotent_add_mat]
    have hclear_u : unipotent k yFin ∈ integralLevelGL n := by
      rw [mem_integralLevelGL_iff]
      intro w
      refine ⟨fun a b => ?_, fun a b => ?_⟩
      · change ((unipotent k yFin).val a b) w ∈ LocalInt w
        unfold RamanujanBound.Statement.unipotent
        simp only [Matrix.add_apply, Matrix.one_apply, Matrix.of_apply]
        by_cases hij : a = b
        · subst hij
          have hno : ¬(a.val < k ∧ k ≤ a.val) := by omega
          simp only [hno, ↓reduceIte, add_zero]
          exact (LocalInt w).one_mem
        · simp only [hij, ↓reduceIte, zero_add]
          split_ifs
          · exact hq a b w
          · exact (LocalInt w).zero_mem
      · change ((unipotent k yFin).inv a b) w ∈ LocalInt w
        unfold RamanujanBound.Statement.unipotent
        simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.of_apply]
        by_cases hij : a = b
        · subst hij
          have hno : ¬(a.val < k ∧ k ≤ a.val) := by omega
          simp only [hno, ↓reduceIte, sub_zero]
          exact (LocalInt w).one_mem
        · simp only [hij, ↓reduceIte, zero_sub]
          split_ifs
          · exact neg_mem (hq a b w)
          · rw [neg_zero]; exact zero_mem _
    have hclear : ratFinite n η * finite n (unipotent k x * g₀) ∈ integralLevelGL n := by
      rw [map_mul (finite n), ← mul_assoc, hfin_eq]
      exact (integralLevelGL n).mul_mem hclear_u hg₀
    have hclear0 : ratFinite n 1 * finite n g₀ ∈ integralLevelGL n := by
      rw [map_one, one_mul]; exact hg₀
    have hfin_sub :
        (⟨ratFinite n η * finite n (unipotent k x * g₀), hclear⟩ : integralLevelGL n) =
        ⟨unipotent k yFin, hclear_u⟩ * ⟨finite n g₀, hg₀⟩ := by
      apply Subtype.ext
      change ratFinite n η * finite n (unipotent k x * g₀) = unipotent k yFin * finite n g₀
      rw [map_mul (finite n), ← mul_assoc, hfin_eq]
    have hfin0_sub :
        (⟨ratFinite n 1 * finite n g₀, hclear0⟩ : integralLevelGL n) = ⟨finite n g₀, hg₀⟩ := by
      apply Subtype.ext
      change ratFinite n 1 * finite n g₀ = finite n g₀
      rw [map_one, one_mul]
    rw [glAdelicExtend_eq_of_clear (hZ i) hclear, glAdelicExtend_eq_of_clear (hZ i) hclear0,
      map_one, one_mul, map_mul (arch n), ← mul_assoc, hfin_sub, hfin0_sub]
    have hmap_uA : arch n (unipotent k x) = unipotent k (fun a b => Cusp.ratInfRingEquiv (x a b).1) := by
      apply Units.ext; apply Matrix.ext; intro a b
      change Cusp.ratInfRingEquiv (fstAdeleR ((unipotent k x).val a b)) = _
      unfold RamanujanBound.Statement.unipotent
      simp only [Matrix.add_apply, map_add, Matrix.one_apply, Matrix.of_apply,
        apply_ite fstAdeleR, map_one, map_zero]
      split_ifs <;> simp only [map_one, map_zero, add_zero, zero_add] <;> rfl
    have hmap_uQ : ratArch n η = unipotent k (fun a b => (q a b : ℝ)) := by
      apply Units.ext; apply Matrix.ext; intro a b
      change ((unipotent k q).val a b : ℝ) = _
      unfold RamanujanBound.Statement.unipotent
      simp only [Matrix.add_apply, Rat.cast_add, Matrix.one_apply, Matrix.of_apply]
      split_ifs <;> simp
    rw [hmap_uQ, hmap_uA, ← unipotent_add_mat]
    exact hunip i _ yFin hclear_u (arch n g₀) ⟨finite n g₀, hg₀⟩
  have hrow_eq : adelicRowVec F S α (.cusp k lo hi g₀ meas borel μ haar) =
      (μ.real Set.univ : ℂ) • adelicEv F g₀ := by
    ext i
    dsimp [adelicRowVec, cuspIntegral, adelicEv]
    simp_rw [hconst i]
    simp [integral_const, Complex.real_smul]
  have hpos : (μ.real Set.univ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr measureReal_univ_pos.ne'
  have hU0_eq : U 0 = U₀ := rfl
  have hmem : adelicEv F g₀ ∈
      Submodule.span ℂ (adelicRowVec F S α '' ↑(U 0)) := by
    have hr : adelicRowVec F S α (.cusp k lo hi g₀ meas borel μ haar) ∈
        Submodule.span ℂ (adelicRowVec F S α '' ↑(U 0)) :=
      Submodule.subset_span ⟨_, Finset.mem_coe.mpr (hU0_eq ▸ hmemU0), rfl⟩
    rw [hrow_eq] at hr
    have hr2 := Submodule.smul_mem (Submodule.span ℂ (adelicRowVec F S α '' ↑(U 0)))
      ((μ.real Set.univ : ℂ)⁻¹) hr
    rwa [smul_smul, inv_mul_cancel₀ hpos, one_smul] at hr2
  have hempty0 : IsEmpty (AdelicRankSurvivalLevel F S α g₀ U 0) := ⟨fun x => x.property hmem⟩
  have hfirst0 : FirstEmpty (AdelicRankSurvivalLevel F S α g₀ U) 0 :=
    ⟨fun m hm => (Nat.not_lt_zero m hm).elim, fun m _ =>
      ⟨fun x => hempty0.false (project (adelicRankSurvivalDown F S α g₀ U hmono) (Nat.zero_le m) x)⟩⟩
  rcases hor with ⟨⟨t⟩⟩ | ⟨huniq, _⟩
  · exact (hempty0.false (t.val 0)).elim
  · exact ⟨huniq, hfirst0⟩

/-- **Unified Exclusion of Joint `unipotent`-Invariant Joint Adelic-Archimedean Families**. -/
theorem adelic_non_unipotent_necessary_for_eigenform {n N : ℕ}
    (F : Fin N → GL (Fin n) ℝ → integralLevelGL n → ℂ)
    (hZ : ∀ i (γ : GL (Fin n) ℚ) (hγ : ratFinite n γ ∈ integralLevelGL n)
      (a : GL (Fin n) ℝ) (f : integralLevelGL n),
      F i (ratArch n γ * a) (⟨ratFinite n γ, hγ⟩ * f) = F i a f)
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)))
    (α : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ) → Fin n → ℂ)
    (g₀ : GL (Fin n) 𝔸[ℚ]) (hg₀ : finite n g₀ ∈ integralLevelGL n)
    (U₀ : Finset (EigenConstraint n S))
    (hsurv : Nonempty (AdelicRankSurvivalLevel F S α g₀ (adelicRankAscent F S α U₀) N)) :
    ∀ k (lo : 0 < k) (hi : k < n),
      (∃ (meas : MeasurableSpace (AdeleClass ℚ)) (borel : @BorelSpace (AdeleClass ℚ) _ meas)
        (μ : @MeasureTheory.Measure (Fin n → Fin n → AdeleClass ℚ)
          (@MeasurableSpace.pi _ _ (fun _ => @MeasurableSpace.pi _ _ (fun _ => meas))))
        (haar : @MeasureTheory.Measure.IsAddHaarMeasure (Fin n → Fin n → AdeleClass ℚ) _ _
          (@MeasurableSpace.pi _ _ (fun _ => @MeasurableSpace.pi _ _ (fun _ => meas))) μ),
        EigenConstraint.cusp k lo hi g₀ meas borel μ haar ∈ U₀) →
      ¬ ∀ i (x : Fin n → Fin n → ℝ) (y : Fin n → Fin n → 𝔸ᶠ[ℚ])
        (hy : unipotent k y ∈ integralLevelGL n) (a : GL (Fin n) ℝ) (f : integralLevelGL n),
        F i (unipotent k x * a) (⟨unipotent k y, hy⟩ * f) = F i a f := by
  intro k lo hi hcusp hunip
  have hmem : EigenConstraint.cusp k lo hi g₀ hcusp.choose hcusp.choose_spec.choose
      hcusp.choose_spec.choose_spec.choose hcusp.choose_spec.choose_spec.choose_spec.choose ∈
      U₀ := hcusp.choose_spec.choose_spec.choose_spec.choose_spec
  have hfail := adelic_unipotent_invariant_survival_empty lo hi F hZ hunip S α g₀ hg₀ U₀
    ⟨_, _, _, _, hmem⟩
  exact (hfail.2.2 N (Nat.zero_le N)).false hsurv.some

/-- **General Exclusion of Singular (`unipotent k`-Invariant / `det`-Factored) Archimedean
Families**: any family `F` admitting a survivor at `RankSurvivalLevel _ N` with `g₀` at
integral level must break `unipotent k`-left-invariance for every `0 < k < n` carrying a
cuspidal constraint in `U₀`, and cannot factor through `det` (`1 < n`). -/
theorem non_unipotent_necessary_for_eigenform {n N : ℕ}
    (F : Fin N → GL (Fin n) ℝ → ℂ)
    (hZ : ∀ i (γ : GL (Fin n) ℚ), ratFinite n γ ∈ integralLevelGL n →
      ∀ a : GL (Fin n) ℝ, F i (ratArch n γ * a) = F i a)
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)))
    (α : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ) → Fin n → ℂ)
    (g₀ : GL (Fin n) 𝔸[ℚ]) (hg₀ : finite n g₀ ∈ integralLevelGL n)
    (U₀ : Finset (EigenConstraint n S))
    (hsurv : Nonempty (RankSurvivalLevel F S α g₀ (rankAscent F S α U₀) N)) :
    (∀ k (lo : 0 < k) (hi : k < n),
      (∃ (meas : MeasurableSpace (AdeleClass ℚ)) (borel : @BorelSpace (AdeleClass ℚ) _ meas)
        (μ : @MeasureTheory.Measure (Fin n → Fin n → AdeleClass ℚ)
          (@MeasurableSpace.pi _ _ (fun _ => @MeasurableSpace.pi _ _ (fun _ => meas))))
        (haar : @MeasureTheory.Measure.IsAddHaarMeasure (Fin n → Fin n → AdeleClass ℚ) _ _
          (@MeasurableSpace.pi _ _ (fun _ => @MeasurableSpace.pi _ _ (fun _ => meas))) μ),
        EigenConstraint.cusp k lo hi g₀ meas borel μ haar ∈ U₀) →
      ¬ ∀ i (x : Fin n → Fin n → ℝ) (a : GL (Fin n) ℝ), F i (unipotent k x * a) = F i a) ∧
    (∀ (hn : 1 < n),
      (∃ (meas : MeasurableSpace (AdeleClass ℚ)) (borel : @BorelSpace (AdeleClass ℚ) _ meas)
        (μ : @MeasureTheory.Measure (Fin n → Fin n → AdeleClass ℚ)
          (@MeasurableSpace.pi _ _ (fun _ => @MeasurableSpace.pi _ _ (fun _ => meas))))
        (haar : @MeasureTheory.Measure.IsAddHaarMeasure (Fin n → Fin n → AdeleClass ℚ) _ _
          (@MeasurableSpace.pi _ _ (fun _ => @MeasurableSpace.pi _ _ (fun _ => meas))) μ),
        EigenConstraint.cusp 1 zero_lt_one hn g₀ meas borel μ haar ∈ U₀) →
      ¬ ∀ i, ∃ f : ℝˣ → ℂ, ∀ a : GL (Fin n) ℝ, F i a = f a.det) := by
  refine ⟨fun k lo hi hcusp hunip => ?_, fun hn hcusp hdet => ?_⟩
  · have hmem : EigenConstraint.cusp k lo hi g₀ hcusp.choose hcusp.choose_spec.choose
        hcusp.choose_spec.choose_spec.choose hcusp.choose_spec.choose_spec.choose_spec.choose ∈
        U₀ := hcusp.choose_spec.choose_spec.choose_spec.choose_spec
    have hfail := unipotent_invariant_survival_empty lo hi F hZ hunip S α g₀ hg₀ U₀
      ⟨_, _, _, _, hmem⟩
    exact (hfail.2.2 N (Nat.zero_le N)).false hsurv.some
  · have hmem : EigenConstraint.cusp 1 zero_lt_one hn g₀ hcusp.choose hcusp.choose_spec.choose
        hcusp.choose_spec.choose_spec.choose hcusp.choose_spec.choose_spec.choose_spec.choose ∈
        rankAscent F S α U₀ 0 := hcusp.choose_spec.choose_spec.choose_spec.choose_spec
    have hfail := det_factor_survival_empty hn F hZ hdet S α g₀
      (rankAscent F S α U₀) (rankAscent_mono F S α U₀) ⟨_, _, _, _, hmem⟩
    exact (hfail.2.2 N (Nat.zero_le N)).false hsurv.some

section SplitAndNoncoincidenceFilter

/-- Finite survival witness for all ranks `n ≤ 1` (covering both `n = 0` and `n = 1`),
uniformly under `eigenform_nonempty_iff_finite_survival`. -/
theorem rank_le_one_finite_survival {n : ℕ} (hn : n ≤ 1) :
    ∃ (N : ℕ) (F : Fin N → GL (Fin n) ℝ → integralLevelGL n → ℂ)
      (_hZ : ∀ i (γ : GL (Fin n) ℚ) (hγ : ratFinite n γ ∈ integralLevelGL n)
        (a : GL (Fin n) ℝ) (k : integralLevelGL n),
        F i (ratArch n γ * a) (⟨ratFinite n γ, hγ⟩ * k) = F i a k)
      (_hcont : ∀ i, Continuous (fun p : GL (Fin n) ℝ × integralLevelGL n => F i p.1 p.2))
      (_hbd : ∀ i, ∃ C, ∀ (a : GL (Fin n) ℝ) (k : integralLevelGL n), ‖F i a k‖ ≤ C)
      (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)))
      (_hunr : ∀ i, ∀ p ∉ S, ∀ (u : glK p n) (a : GL (Fin n) ℝ) (k : integralLevelGL n),
        F i a (k * embedIntegralGL n p u) = F i a k)
      (α : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ) → Fin n → ℂ)
      (g₀ : GL (Fin n) 𝔸[ℚ]) (U₀ : Finset (EigenConstraint n S)),
      Nonempty (AdelicRankSurvivalLevel F S α g₀ (adelicRankAscent F S α U₀) N) :=
  (eigenform_nonempty_iff_finite_survival n).1.mp (CuspidalSurvival.eigenform_le_one hn)

/-- Unfiltered `HasSatake` / `IsCuspidal` constraint row vector summing over the full
`maximalCompact n p` Hecke coset orbit (before filtering through `HeckeCoincidence.exits`). -/
noncomputable def rawAdelicRowVec {n N : ℕ}
    (F : Fin N → GL (Fin n) ℝ → integralLevelGL n → ℂ)
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)))
    (α : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ) → Fin n → ℂ) :
    EigenConstraint n S → Fin N → ℂ
  | .hecke p _ ϖ _ j _ hj g =>
    let _ : Fintype (Sheets (glK p n) (glHecke p n j)) := localSheetsGLFintype p n j hj
    (fun i => ∑ᶠ x ∈ MulAction.orbit (maximalCompact n p)
        (QuotientGroup.mk (heckeMatrix (n := n) ϖ j) : LocalGL p n ⧸ maximalCompact n p),
      glAdelicExtend (F i) (g * matrixAt p x.out)) -
    ((√(p.asIdeal.absNorm : ℝ) : ℝ) ^ (j * (n - j)) *
      (∑ s ∈ Finset.univ.powersetCard j, ∏ i ∈ s, α p i)) • adelicEv F g
  | .cusp k _ _ g meas _ μ _ =>
    fun i => cuspIntegral (glAdelicExtend (F i)) k g meas μ

/-- **Noncoincidence Filter Exactness**: for any unramified `glAdelicExtend` family `F`, the
noncoincidence-filtered constraint vector `adelicRowVec` (using `HeckeCoincidence.exits`,
excluding every noncoincident coset pair `p : NC`) agrees identically with the unfiltered
`rawAdelicRowVec` across all `.hecke` and `.cusp` constraints. -/
theorem adelicRowVec_eq_raw {n N : ℕ}
    (F : Fin N → GL (Fin n) ℝ → integralLevelGL n → ℂ)
    (hZ : ∀ i (γ : GL (Fin n) ℚ) (hγ : ratFinite n γ ∈ integralLevelGL n)
      (a : GL (Fin n) ℝ) (k : integralLevelGL n),
      F i (ratArch n γ * a) (⟨ratFinite n γ, hγ⟩ * k) = F i a k)
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)))
    (hunr : ∀ i, ∀ p ∉ S, ∀ (u : glK p n) (a : GL (Fin n) ℝ) (k : integralLevelGL n),
      F i a (k * embedIntegralGL n p u) = F i a k)
    (α : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ) → Fin n → ℂ)
    (r : EigenConstraint n S) :
    adelicRowVec F S α r = rawAdelicRowVec F S α r := by
  cases r with
  | cusp k lo hi g meas borel μ haar => rfl
  | hecke p hp ϖ hϖ j lo hj g =>
    ext i
    let _ : Fintype (Sheets (glK p n) (glHecke p n j)) := localSheetsGLFintype p n j hj
    dsimp only [adelicRowVec, rawAdelicRowVec, Pi.sub_apply]
    have hright : ∀ x k : LocalGL p n, k ∈ glK p n →
        glAdelicExtend (F i) (g * matrixAt p (x * k)) =
        glAdelicExtend (F i) (g * matrixAt p x) := by
      intro x k hk
      rw [_root_.map_mul (matrixAt p), ← mul_assoc]
      exact glAdelicExtend_unramified_at (hZ i) p (hunr i p hp) k
        ((SetLike.ext_iff.mp (compact_eq p n) k).mpr hk) (g * matrixAt p x)
    have horb := (hecke_orbit_eq_exits p j hj ϖ hϖ
      (fun y => glAdelicExtend (F i) (g * matrixAt p y)) hright).1
    exact congrArg (· - _) horb.symm

/-- Every Hecke constraint `(p, j)` carries a noncoincidence-filtered `LevelCarrier` packet
geometry whose noncoincident classes never close and whose depth-1 capacity matrix is strictly
positive definite (`det ≠ 0`, `PosDef`). -/
theorem hecke_constraint_packet_posDef {n : ℕ}
    (p : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)) (j : ℕ) (hj : j ≤ n)
    [Fintype (Sheets (glK p n) (glHecke p n j))]
    (R : Finset (Fin (Fintype.card (Sheets (glK p n) (glHecke p n j))) ×
      Fin (Fintype.card (Sheets (glK p n) (glHecke p n j)))))
    (Rnc : ∀ i ∈ R, (HeckeCoincidence.packet
      (Fintype.card (Sheets (glK p n) (glHecke p n j))) Fintype.card_pos).coincidence i = false) :
    let d := Fintype.card (Sheets (glK p n) (glHecke p n j))
    let C := HeckeCoincidence.packet d Fintype.card_pos
    let P := Ravel.LevelCarrier.PacketTree.stationary C R Rnc
    (¬ ∃ T, Ravel.LevelCarrier.PacketTree.ClosedClass C T ∧ ∃ i ∈ R, i ∈ T) ∧
    (¬ ∀ k, (P.geometry.capacity k).det = 0) ∧
    (∀ i, 0 < (P.geometry.capacity 1) i i) ∧
    (P.geometry.capacity 1).det ≠ 0 ∧
    (P.geometry.capacity 1).PosDef :=
  gl_hecke_packet_posDef n p j hj R Rnc

/-- Equivalent Finite Survival system using raw unfiltered Hecke rows, matching the
noncoincidence-filtered `AdelicRankSurvivalLevel` identically at every depth. -/
def RawAdelicRankSurvivalLevel {n N : ℕ}
    (F : Fin N → GL (Fin n) ℝ → integralLevelGL n → ℂ)
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)))
    (α : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ) → Fin n → ℂ)
    (g₀ : GL (Fin n) 𝔸[ℚ])
    (U : ℕ → Finset (EigenConstraint n S)) (k : ℕ) : Type :=
  { _u : Unit // adelicEv F g₀ ∉ Submodule.span ℂ (rawAdelicRowVec F S α '' ↑(U k)) }

theorem adelic_rank_survival_noncoincidence_equiv {n N : ℕ}
    (F : Fin N → GL (Fin n) ℝ → integralLevelGL n → ℂ)
    (hZ : ∀ i (γ : GL (Fin n) ℚ) (hγ : ratFinite n γ ∈ integralLevelGL n)
      (a : GL (Fin n) ℝ) (k : integralLevelGL n),
      F i (ratArch n γ * a) (⟨ratFinite n γ, hγ⟩ * k) = F i a k)
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)))
    (hunr : ∀ i, ∀ p ∉ S, ∀ (u : glK p n) (a : GL (Fin n) ℝ) (k : integralLevelGL n),
      F i a (k * embedIntegralGL n p u) = F i a k)
    (α : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ) → Fin n → ℂ)
    (g₀ : GL (Fin n) 𝔸[ℚ]) (U : ℕ → Finset (EigenConstraint n S)) (k : ℕ) :
    Nonempty (AdelicRankSurvivalLevel F S α g₀ U k) ↔
      Nonempty (RawAdelicRankSurvivalLevel F S α g₀ U k) := by
  have heq : adelicRowVec F S α '' ↑(U k) = rawAdelicRowVec F S α '' ↑(U k) := by
    ext v
    simp only [Set.mem_image, Finset.mem_coe]
    constructor <;> rintro ⟨r, hr, rfl⟩
    · exact ⟨r, hr, (adelicRowVec_eq_raw F hZ S hunr α r).symm⟩
    · exact ⟨r, hr, adelicRowVec_eq_raw F hZ S hunr α r⟩
  simp only [AdelicRankSurvivalLevel, RawAdelicRankSurvivalLevel, heq, nonempty_subtype]

/-- Parabolic/cusp constraint data split out from `EigenConstraint n S`.
Empty for `n ≤ 1`, single-parabolic (`k = 1`) for `n = 2`, and multi-parabolic (`1 ≤ k < n`)
for `n > 2`. -/
structure CuspConstraint (n : ℕ) : Type 1 where
  k : ℕ
  lo : 0 < k
  hi : k < n
  g : GL (Fin n) 𝔸[ℚ]
  meas : MeasurableSpace (AdeleClass ℚ)
  borel : @BorelSpace (AdeleClass ℚ) _ meas
  μ : @MeasureTheory.Measure (Fin n → Fin n → AdeleClass ℚ)
    (@MeasurableSpace.pi _ _ (fun _ => @MeasurableSpace.pi _ _ (fun _ => meas)))
  haar : @MeasureTheory.Measure.IsAddHaarMeasure (Fin n → Fin n → AdeleClass ℚ) _ _
    (@MeasurableSpace.pi _ _ (fun _ => @MeasurableSpace.pi _ _ (fun _ => meas))) μ

/-- Hecke constraint data split out from `EigenConstraint n S`, carrying the noncoincidence
filtered `HeckeCoincidence.exits` operator at `p ∉ S`. -/
structure HeckeConstraint (n : ℕ)
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ))) : Type where
  p : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)
  hp : p ∉ S
  ϖ : (LocalField p)ˣ
  hϖ : Valued.v ϖ.1 = WithZero.exp (-1 : ℤ)
  j : ℕ
  lo : 1 ≤ j
  hj : j ≤ n
  g : GL (Fin n) 𝔸[ℚ]

def CuspConstraint.toEigen {n : ℕ}
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)))
    (c : CuspConstraint n) : EigenConstraint n S :=
  .cusp c.k c.lo c.hi c.g c.meas c.borel c.μ c.haar

def HeckeConstraint.toEigen {n : ℕ}
    {S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ))}
    (h : HeckeConstraint n S) : EigenConstraint n S :=
  .hecke h.p h.hp h.ϖ h.hϖ h.j h.lo h.hj h.g

noncomputable def heckeRowVec {n N : ℕ}
    (F : Fin N → GL (Fin n) ℝ → integralLevelGL n → ℂ)
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)))
    (α : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ) → Fin n → ℂ)
    (h : HeckeConstraint n S) : Fin N → ℂ :=
  adelicRowVec F S α h.toEigen

noncomputable def cuspRowVec {n N : ℕ}
    (F : Fin N → GL (Fin n) ℝ → integralLevelGL n → ℂ)
    (c : CuspConstraint n) : Fin N → ℂ :=
  fun i => cuspIntegral (glAdelicExtend (F i)) c.k c.g c.meas c.μ

/-- Full parabolic/unipotent kernel spanned by all `.cusp` constraints (`0 < k < n`). -/
noncomputable def cuspKernel {n N : ℕ}
    (F : Fin N → GL (Fin n) ℝ → integralLevelGL n → ℂ) : Submodule ℂ (Fin N → ℂ) :=
  Submodule.span ℂ (Set.range (cuspRowVec F))

/-- Nested parabolic kernel generated by unipotent radicals up to cutoff `m` (`k ≤ m`),
indexing the `n - 1` parabolic layers for `n > 2` (`m = 0, 1, ..., n - 1`). -/
noncomputable def parabolicKernelUp {n N : ℕ}
    (F : Fin N → GL (Fin n) ℝ → integralLevelGL n → ℂ) (m : ℕ) : Submodule ℂ (Fin N → ℂ) :=
  Submodule.span ℂ { v | ∃ c : CuspConstraint n, c.k ≤ m ∧ cuspRowVec F c = v }

theorem parabolicKernelUp_zero {n N : ℕ}
    (F : Fin N → GL (Fin n) ℝ → integralLevelGL n → ℂ) :
    parabolicKernelUp F 0 = ⊥ := by
  rw [parabolicKernelUp, Submodule.span_eq_bot]
  rintro v ⟨c, hc0, _⟩
  exact absurd hc0 (Nat.not_le_of_gt c.lo)

theorem parabolicKernelUp_mono {n N : ℕ}
    (F : Fin N → GL (Fin n) ℝ → integralLevelGL n → ℂ) :
    Monotone (parabolicKernelUp F) := by
  intro m₁ m₂ hm
  exact Submodule.span_mono fun v ⟨c, hc, hv⟩ => ⟨c, hc.trans hm, hv⟩

theorem parabolicKernelUp_top {n N : ℕ}
    (F : Fin N → GL (Fin n) ℝ → integralLevelGL n → ℂ) (m : ℕ) (hm : n - 1 ≤ m) :
    parabolicKernelUp F m = cuspKernel F := by
  apply le_antisymm
  · exact Submodule.span_mono fun v ⟨c, _, hv⟩ => ⟨c, hv⟩
  · refine Submodule.span_mono ?_
    rintro v ⟨c, rfl⟩
    exact ⟨c, by have := c.hi; omega, rfl⟩

theorem cuspKernel_eq_bot_of_le_one {n N : ℕ} (hn : n ≤ 1)
    (F : Fin N → GL (Fin n) ℝ → integralLevelGL n → ℂ) :
    cuspKernel F = ⊥ := by
  rw [← parabolicKernelUp_top F 0 (by omega), parabolicKernelUp_zero]

/-- Projected Hecke rank ascent under an arbitrary `ℂ`-linear cusp-splitting map `P`. -/
noncomputable def splitHeckeAscent {n N : ℕ} {W : Type*} [AddCommGroup W] [Module ℂ W]
    (F : Fin N → GL (Fin n) ℝ → integralLevelGL n → ℂ)
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)))
    (α : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ) → Fin n → ℂ)
    (P : (Fin N → ℂ) →ₗ[ℂ] W)
    (U₀ : Finset (HeckeConstraint n S)) : ℕ → Finset (HeckeConstraint n S)
  | 0 => U₀
  | k + 1 =>
    let U := splitHeckeAscent F S α P U₀ k
    if h : ∃ r : HeckeConstraint n S,
        P (heckeRowVec F S α r) ∉ Submodule.span ℂ ((fun r => P (heckeRowVec F S α r)) '' ↑U)
    then insert h.choose U else U

theorem splitHeckeAscent_mono {n N : ℕ} {W : Type*} [AddCommGroup W] [Module ℂ W]
    (F : Fin N → GL (Fin n) ℝ → integralLevelGL n → ℂ)
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)))
    (α : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ) → Fin n → ℂ)
    (P : (Fin N → ℂ) →ₗ[ℂ] W)
    (U₀ : Finset (HeckeConstraint n S)) (k : ℕ) :
    splitHeckeAscent F S α P U₀ k ⊆ splitHeckeAscent F S α P U₀ (k + 1) := by
  dsimp [splitHeckeAscent]
  split_ifs
  · exact Finset.subset_insert _ _
  · exact Finset.Subset.rfl

theorem splitHeckeAscent_stabilizes {n N : ℕ} {W : Type*} [AddCommGroup W] [Module ℂ W]
    (F : Fin N → GL (Fin n) ℝ → integralLevelGL n → ℂ)
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)))
    (α : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ) → Fin n → ℂ)
    (P : (Fin N → ℂ) →ₗ[ℂ] W)
    (U₀ : Finset (HeckeConstraint n S)) (k : ℕ) (hk : N ≤ k) :
    Submodule.span ℂ ((fun r => P (heckeRowVec F S α r)) '' ↑(splitHeckeAscent F S α P U₀ k)) =
      Submodule.span ℂ (Set.range fun r => P (heckeRowVec F S α r)) := by
  let row := fun r : HeckeConstraint n S => P (heckeRowVec F S α r)
  let RowSpace := Submodule.span ℂ (Set.range row)
  let V (m : ℕ) := Submodule.span ℂ (row '' ↑(splitHeckeAscent F S α P U₀ m))
  let rowIn := fun r : HeckeConstraint n S => P.rangeRestrict (heckeRowVec F S α r)
  let RowIn := Submodule.span ℂ (Set.range rowIn)
  let VIn (m : ℕ) := Submodule.span ℂ (rowIn '' ↑(splitHeckeAscent F S α P U₀ m))
  have _ : Module.Finite ℂ (LinearMap.range P) :=
    Module.Finite.of_surjective P.rangeRestrict P.surjective_rangeRestrict
  have hmap_V (m : ℕ) : Submodule.map (LinearMap.range P).subtype (VIn m) = V m := by
    simp [VIn, V, Submodule.map_span, Set.image_image, rowIn, row]
  have hmap_Row : Submodule.map (LinearMap.range P).subtype RowIn = RowSpace := by
    simp [RowIn, RowSpace, Submodule.map_span, ← Set.range_comp, Function.comp_def, rowIn, row]
  have hle_rowIn (m : ℕ) : VIn m ≤ RowIn := Submodule.span_mono (Set.image_subset_range _ _)
  have hle_row (m : ℕ) : V m ≤ RowSpace := Submodule.span_mono (Set.image_subset_range _ _)
  have hlt_bound : ∀ m, V m < RowSpace → m ≤ Module.finrank ℂ (VIn m) := by
    intro m
    induction m with
    | zero => intro _; exact Nat.zero_le _
    | succ m ih =>
      intro hlt_succ
      have hm_le : V m ≤ V (m + 1) :=
        Submodule.span_mono
          (Set.image_mono (Finset.coe_subset.mpr (splitHeckeAscent_mono F S α P U₀ m)))
      have hmIn_le : VIn m ≤ VIn (m + 1) :=
        Submodule.span_mono
          (Set.image_mono (Finset.coe_subset.mpr (splitHeckeAscent_mono F S α P U₀ m)))
      have hm_lt : V m < RowSpace := lt_of_le_of_lt hm_le hlt_succ
      have ih_m := ih hm_lt
      have hex : ∃ r : HeckeConstraint n S, row r ∉ V m := by
        by_contra hnone
        push Not at hnone
        exact (not_le_of_gt hm_lt) (Submodule.span_le.mpr (by rintro _ ⟨r, rfl⟩; exact hnone r))
      have hV_succ : V (m + 1) =
          Submodule.span ℂ (row '' ↑(insert hex.choose (splitHeckeAscent F S α P U₀ m))) := by
        dsimp [V, splitHeckeAscent]
        split_ifs with h'
        · rfl
        · exact (h' hex).elim
      have hstrict : VIn m < VIn (m + 1) := by
        refine lt_of_le_not_ge hmIn_le ?_
        intro hrev
        have hV_rev : V (m + 1) ≤ V m := by
          rw [← hmap_V (m + 1), ← hmap_V m]
          exact Submodule.map_mono hrev
        have hmem : row hex.choose ∈ V (m + 1) := by
          rw [hV_succ]
          exact Submodule.subset_span ⟨hex.choose, Finset.mem_coe.mpr (Finset.mem_insert_self _ _), rfl⟩
        exact hex.choose_spec (hV_rev hmem)
      have hfin_lt : Module.finrank ℂ (VIn m) < Module.finrank ℂ (VIn (m + 1)) :=
        Submodule.finrank_lt_finrank_of_lt hstrict
      omega
  refine le_antisymm (hle_row k) ?_
  by_contra hnot
  have hlt : V k < RowSpace := lt_of_le_of_ne (hle_row k) (fun heq => hnot heq.ge)
  have hlow := hlt_bound k hlt
  have hltIn : VIn k < RowIn := by
    refine lt_of_le_not_ge (hle_rowIn k) ?_
    intro hrev
    have hV_rev : RowSpace ≤ V k := by
      rw [← hmap_Row, ← hmap_V k]
      exact Submodule.map_mono hrev
    exact (not_le_of_gt hlt) hV_rev
  have hfin_range : Module.finrank ℂ (LinearMap.range P) ≤ N := by
    have hle := LinearMap.finrank_range_le (f := P)
    simpa [Module.finrank_fin_fun ℂ] using hle
  have hfin_row : Module.finrank ℂ RowIn ≤ N :=
    (Submodule.finrank_le RowIn).trans hfin_range
  have hfin_lt : Module.finrank ℂ (VIn k) < Module.finrank ℂ RowIn :=
    Submodule.finrank_lt_finrank_of_lt hltIn
  omega

/-- Finite survival carrier for noncoincidence-filtered Hecke rows under a cusp-splitting map `P`. -/
def SplitHeckeSurvivalLevel {n N : ℕ} {W : Type*} [AddCommGroup W] [Module ℂ W]
    (F : Fin N → GL (Fin n) ℝ → integralLevelGL n → ℂ)
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)))
    (α : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ) → Fin n → ℂ)
    (g₀ : GL (Fin n) 𝔸[ℚ])
    (P : (Fin N → ℂ) →ₗ[ℂ] W)
    (U : ℕ → Finset (HeckeConstraint n S)) (k : ℕ) : Type _ :=
  { _u : Unit // P (adelicEv F g₀) ∉ Submodule.span ℂ ((fun r => P (heckeRowVec F S α r)) '' ↑(U k)) }

def splitHeckeSurvivalDown {n N : ℕ} {W : Type*} [AddCommGroup W] [Module ℂ W]
    (F : Fin N → GL (Fin n) ℝ → integralLevelGL n → ℂ)
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)))
    (α : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ) → Fin n → ℂ)
    (g₀ : GL (Fin n) 𝔸[ℚ])
    (P : (Fin N → ℂ) →ₗ[ℂ] W)
    (U : ℕ → Finset (HeckeConstraint n S))
    (hmono : ∀ k, U k ⊆ U (k + 1)) (k : ℕ) :
    SplitHeckeSurvivalLevel F S α g₀ P U (k + 1) → SplitHeckeSurvivalLevel F S α g₀ P U k :=
  fun x => ⟨(), fun hm => x.property (Submodule.span_mono (Set.image_mono (hmono k)) hm)⟩

private lemma splitHecke_span_cusp_le {n N : ℕ} {W : Type*} [AddCommGroup W] [Module ℂ W]
    (F : Fin N → GL (Fin n) ℝ → integralLevelGL n → ℂ)
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)))
    (α : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ) → Fin n → ℂ)
    (P : (Fin N → ℂ) →ₗ[ℂ] W)
    (hcusp : cuspKernel F ≤ LinearMap.ker P) :
    Submodule.map P (Submodule.span ℂ (Set.range (adelicRowVec F S α))) =
      Submodule.span ℂ (Set.range fun r : HeckeConstraint n S => P (heckeRowVec F S α r)) := by
  rw [LinearMap.map_span]
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨_, ⟨r, rfl⟩, rfl⟩
    cases r with
    | hecke p hp ϖ hϖ j lo hj g =>
      exact Submodule.subset_span ⟨⟨p, hp, ϖ, hϖ, j, lo, hj, g⟩, rfl⟩
    | cusp k lo hi g meas borel μ haar =>
      have hmem : adelicRowVec F S α (.cusp k lo hi g meas borel μ haar) ∈ cuspKernel F :=
        Submodule.subset_span ⟨⟨k, lo, hi, g, meas, borel, μ, haar⟩, rfl⟩
      rw [LinearMap.mem_ker.mp (hcusp hmem)]
      exact Submodule.zero_mem _
  · rw [Submodule.span_le]
    rintro _ ⟨r, rfl⟩
    exact Submodule.subset_span ⟨adelicRowVec F S α r.toEigen, ⟨r.toEigen, rfl⟩, rfl⟩

/-- **Split Kernel-Projection Criterion (`SplitData` analogue for `Eigenform n ℚ`)**:
whenever a `ℂ`-linear map `P` kills every parabolic unipotent constraint row
(`cuspKernel F ≤ ker P`, all `0 < k < n`, unit and non-unit uniformly) and the projected mark
`P (adelicEv F g₀)` survives the noncoincidence-filtered Hecke ascent at cutoff `N`, the full
`AdelicRankSurvivalLevel` tower survives unconditionally and yields `Nonempty (Eigenform n ℚ)`. -/
theorem adelic_split_projection_criterion {n N : ℕ} {W : Type*} [AddCommGroup W] [Module ℂ W]
    (F : Fin N → GL (Fin n) ℝ → integralLevelGL n → ℂ)
    (hZ : ∀ i (γ : GL (Fin n) ℚ) (hγ : ratFinite n γ ∈ integralLevelGL n)
      (a : GL (Fin n) ℝ) (k : integralLevelGL n),
      F i (ratArch n γ * a) (⟨ratFinite n γ, hγ⟩ * k) = F i a k)
    (hcont : ∀ i, Continuous (fun p : GL (Fin n) ℝ × integralLevelGL n => F i p.1 p.2))
    (hbd : ∀ i, ∃ C, ∀ (a : GL (Fin n) ℝ) (k : integralLevelGL n), ‖F i a k‖ ≤ C)
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)))
    (hunr : ∀ i, ∀ p ∉ S, ∀ (u : glK p n) (a : GL (Fin n) ℝ) (k : integralLevelGL n),
      F i a (k * embedIntegralGL n p u) = F i a k)
    (α : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ) → Fin n → ℂ)
    (g₀ : GL (Fin n) 𝔸[ℚ])
    (P : (Fin N → ℂ) →ₗ[ℂ] W)
    (hcusp : cuspKernel F ≤ LinearMap.ker P)
    (U₀ : Finset (HeckeConstraint n S))
    (U₀' : Finset (EigenConstraint n S))
    (hsurv : Nonempty (SplitHeckeSurvivalLevel F S α g₀ P (splitHeckeAscent F S α P U₀) N)) :
    Nonempty (AdelicRankSurvivalLevel F S α g₀ (adelicRankAscent F S α U₀') N) ∧
      Nonempty (FormsOfAllRanks.Statement.Eigenform n ℚ) := by
  have hfull : Nonempty (AdelicRankSurvivalLevel F S α g₀ (adelicRankAscent F S α U₀') N) := by
    refine ⟨⟨(), fun hmem => hsurv.some.property ?_⟩⟩
    rw [adelicRankAscent_stabilizes F S α U₀' N le_rfl] at hmem
    have hP : P (adelicEv F g₀) ∈
        Submodule.map P (Submodule.span ℂ (Set.range (adelicRowVec F S α))) :=
      Submodule.mem_map_of_mem hmem
    rw [splitHecke_span_cusp_le F S α P hcusp,
      ← splitHeckeAscent_stabilizes F S α P U₀ N le_rfl] at hP
    exact hP
  exact ⟨hfull,
    (adelic_rank_survival_closure F hZ hcont hbd S hunr α g₀ U₀').2.2.1
      ((adelic_rank_cutoff_survival_iff F S α g₀ U₀').2.1.mpr hfull)⟩

/-- **Unified Cusp-Split Equivalence (`n = 2` and `n > 2`, unit and non-unit)**:
Taking the canonical quotient projection `P = (cuspKernel F).mkQ` splitting off all parabolic
constant-term rows (`0 < k < n`), `AdelicRankSurvivalLevel` survives at `N` if and only if the
noncoincidence-filtered `SplitHeckeSurvivalLevel` survives at `N` (equivalently, `CompleteSurvival`
gives an infinite surviving thread). -/
theorem adelic_cusp_split_survival_iff {n N : ℕ}
    (F : Fin N → GL (Fin n) ℝ → integralLevelGL n → ℂ)
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)))
    (α : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ) → Fin n → ℂ)
    (g₀ : GL (Fin n) 𝔸[ℚ])
    (U₀ : Finset (EigenConstraint n S))
    (U_H₀ : Finset (HeckeConstraint n S)) :
    let P := (cuspKernel F).mkQ
    let U := adelicRankAscent F S α U₀
    let U_H := splitHeckeAscent F S α P U_H₀
    let _hmono := splitHeckeAscent_mono F S α P U_H₀
    (Nonempty (AdelicRankSurvivalLevel F S α g₀ U N) ↔
      Nonempty (SplitHeckeSurvivalLevel F S α g₀ P U_H N)) ∧
    (Nonempty (SplitHeckeSurvivalLevel F S α g₀ P U_H N) ↔
      ∀ k, Nonempty (SplitHeckeSurvivalLevel F S α g₀ P U_H k)) ∧
    (Nonempty (SplitHeckeSurvivalLevel F S α g₀ P U_H N) ↔
      Nonempty (Thread (splitHeckeSurvivalDown F S α g₀ P U_H _hmono))) := by
  intro P U U_H hmono
  have hker : cuspKernel F ≤ LinearMap.ker P := by rw [Submodule.ker_mkQ]
  have _ : ∀ k, Finite (SplitHeckeSurvivalLevel F S α g₀ P U_H k) := fun k => by
    unfold SplitHeckeSurvivalLevel; infer_instance
  obtain ⟨hsurv, _⟩ := complete_survival.{0, 0} (splitHeckeSurvivalDown F S α g₀ P U_H hmono)
  have hiffN : Nonempty (AdelicRankSurvivalLevel F S α g₀ U N) ↔
      Nonempty (SplitHeckeSurvivalLevel F S α g₀ P U_H N) := by
    constructor
    · intro ⟨x⟩
      refine ⟨⟨(), fun hmem => x.property ?_⟩⟩
      rw [adelicRankAscent_stabilizes F S α U₀ N le_rfl]
      rw [splitHeckeAscent_stabilizes F S α P U_H₀ N le_rfl,
        ← splitHecke_span_cusp_le F S α P hker, Submodule.mem_map] at hmem
      obtain ⟨v, hv_mem, hv_eq⟩ := hmem
      have hdiff : adelicEv F g₀ - v ∈ LinearMap.ker P :=
        (LinearMap.mem_ker).mpr (by rw [map_sub, hv_eq, sub_self])
      rw [Submodule.ker_mkQ] at hdiff
      have hcusp_sub : cuspKernel F ≤ Submodule.span ℂ (Set.range (adelicRowVec F S α)) :=
        Submodule.span_le.mpr (by
          rintro _ ⟨c, rfl⟩
          exact Submodule.subset_span ⟨CuspConstraint.toEigen S c, rfl⟩)
      have hadd := (Submodule.span ℂ (Set.range (adelicRowVec F S α))).add_mem
        (hcusp_sub hdiff) hv_mem
      rwa [sub_add_cancel] at hadd
    · intro ⟨x⟩
      refine ⟨⟨(), fun hmem => x.property ?_⟩⟩
      rw [adelicRankAscent_stabilizes F S α U₀ N le_rfl] at hmem
      have hP : P (adelicEv F g₀) ∈
          Submodule.map P (Submodule.span ℂ (Set.range (adelicRowVec F S α))) :=
        Submodule.mem_map_of_mem hmem
      rw [splitHecke_span_cusp_le F S α P hker,
        ← splitHeckeAscent_stabilizes F S α P U_H₀ N le_rfl] at hP
      exact hP
  have hcutoff : Nonempty (SplitHeckeSurvivalLevel F S α g₀ P U_H N) ↔
      ∀ k, Nonempty (SplitHeckeSurvivalLevel F S α g₀ P U_H k) := by
    constructor
    · intro ⟨x⟩ k
      by_cases hkn : k ≤ N
      · exact ⟨project (splitHeckeSurvivalDown F S α g₀ P U_H hmono) hkn x⟩
      · have hNk : N ≤ k := by omega
        refine ⟨⟨(), fun hmem => x.property ?_⟩⟩
        rw [splitHeckeAscent_stabilizes F S α P U_H₀ N le_rfl]
        rw [splitHeckeAscent_stabilizes F S α P U_H₀ k hNk] at hmem
        exact hmem
    · intro hall; exact hall N
  exact ⟨hiffN, hcutoff, hcutoff.trans hsurv.existence.symm⟩

/-- **Rank-`n` Eigenforms via Cusp-Split Noncoincidence-Filtered Hecke Survival** (all ranks `n`,
unit and non-unit uniformly, with `n ≤ 1` giving `cuspKernel F = ⊥` and `n > 2` splitting
through all `n - 1` parabolic layers `parabolicKernelUp F (n - 1)`). -/
theorem eigenform_iff_cusp_split_hecke_survival (n : ℕ) :
    Nonempty (FormsOfAllRanks.Statement.Eigenform n ℚ) ↔
    ∃ (N : ℕ) (F : Fin N → GL (Fin n) ℝ → integralLevelGL n → ℂ)
      (_hZ : ∀ i (γ : GL (Fin n) ℚ) (hγ : ratFinite n γ ∈ integralLevelGL n)
        (a : GL (Fin n) ℝ) (k : integralLevelGL n),
        F i (ratArch n γ * a) (⟨ratFinite n γ, hγ⟩ * k) = F i a k)
      (_hcont : ∀ i, Continuous (fun p : GL (Fin n) ℝ × integralLevelGL n => F i p.1 p.2))
      (_hbd : ∀ i, ∃ C, ∀ (a : GL (Fin n) ℝ) (k : integralLevelGL n), ‖F i a k‖ ≤ C)
      (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)))
      (_hunr : ∀ i, ∀ p ∉ S, ∀ (u : glK p n) (a : GL (Fin n) ℝ) (k : integralLevelGL n),
        F i a (k * embedIntegralGL n p u) = F i a k)
      (α : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ) → Fin n → ℂ)
      (g₀ : GL (Fin n) 𝔸[ℚ]) (U₀ : Finset (HeckeConstraint n S)),
      Nonempty (SplitHeckeSurvivalLevel F S α g₀ (cuspKernel F).mkQ
        (splitHeckeAscent F S α (cuspKernel F).mkQ U₀) N) := by
  rw [(eigenform_nonempty_iff_finite_survival n).1]
  constructor
  · rintro ⟨N, F, hZ, hcont, hbd, S, hunr, α, g₀, U₀, hne⟩
    refine ⟨N, F, hZ, hcont, hbd, S, hunr, α, g₀, ∅, ?_⟩
    exact (adelic_cusp_split_survival_iff F S α g₀ U₀ ∅).1.mp hne
  · rintro ⟨N, F, hZ, hcont, hbd, S, hunr, α, g₀, U₀, hne⟩
    refine ⟨N, F, hZ, hcont, hbd, S, hunr, α, g₀, ∅, ?_⟩
    exact (adelic_cusp_split_survival_iff F S α g₀ ∅ U₀).1.mpr hne

/-- Single parabolic unipotent layer (`c.k = k`) for `0 < k < n`. -/
noncomputable def parabolicLayer {n N : ℕ}
    (F : Fin N → GL (Fin n) ℝ → integralLevelGL n → ℂ) (k : ℕ) : Submodule ℂ (Fin N → ℂ) :=
  Submodule.span ℂ { v | ∃ c : CuspConstraint n, c.k = k ∧ cuspRowVec F c = v }

theorem parabolicKernelUp_succ {n N : ℕ}
    (F : Fin N → GL (Fin n) ℝ → integralLevelGL n → ℂ) (k : ℕ) :
    parabolicKernelUp F (k + 1) = parabolicKernelUp F k ⊔ parabolicLayer F (k + 1) := by
  apply le_antisymm
  · rw [parabolicKernelUp, Submodule.span_le]
    rintro v ⟨c, hc, rfl⟩
    rcases lt_or_eq_of_le hc with hlt | heq
    · exact Submodule.mem_sup_left
        (Submodule.subset_span ⟨c, Nat.lt_succ_iff.mp hlt, rfl⟩)
    · exact Submodule.mem_sup_right (Submodule.subset_span ⟨c, heq, rfl⟩)
  · refine sup_le (parabolicKernelUp_mono F (Nat.le_succ k)) ?_
    rw [parabolicLayer, Submodule.span_le]
    rintro v ⟨c, hc, rfl⟩
    exact Submodule.subset_span ⟨c, hc.le, rfl⟩

theorem cuspKernel_eq_iSup_layers {n N : ℕ}
    (F : Fin N → GL (Fin n) ℝ → integralLevelGL n → ℂ) :
    cuspKernel F = ⨆ k ∈ Finset.Ico 1 n, parabolicLayer F k := by
  apply le_antisymm
  · rw [cuspKernel, Submodule.span_le]
    rintro v ⟨c, rfl⟩
    have hc : c.k ∈ Finset.Ico 1 n := Finset.mem_Ico.mpr ⟨c.lo, c.hi⟩
    exact le_biSup (parabolicLayer F) hc (Submodule.subset_span ⟨c, rfl, rfl⟩)
  · refine iSup₂_le fun k _ => ?_
    rw [parabolicLayer, Submodule.span_le]
    rintro v ⟨c, _, rfl⟩
    exact Submodule.subset_span ⟨c, rfl⟩

/-- **Idempotent Parabolic Split (`SplitSlow.SplitData` analogue)**: for every rank `n`
(uniformly across `n ≤ 1`, `n = 2`, and `n > 2`, unit and non-unit), `Fin N → ℂ` splits as
`cuspKernel F ⊕ LinearMap.range P` via an explicit idempotent `P ∘ₗ P = P` with `ker P = cuspKernel F`
and `P = id` when `n ≤ 1`. -/
theorem exists_cusp_split_idempotent {n N : ℕ}
    (F : Fin N → GL (Fin n) ℝ → integralLevelGL n → ℂ) :
    ∃ P : (Fin N → ℂ) →ₗ[ℂ] (Fin N → ℂ),
      P.comp P = P ∧
      LinearMap.ker P = cuspKernel F ∧
      IsCompl (cuspKernel F) (LinearMap.range P) ∧
      (n ≤ 1 → P = LinearMap.id) := by
  by_cases hn : n ≤ 1
  · refine ⟨LinearMap.id, rfl, ?_, ?_, fun _ => rfl⟩
    · rw [LinearMap.ker_id, cuspKernel_eq_bot_of_le_one hn F]
    · rw [cuspKernel_eq_bot_of_le_one hn F, LinearMap.range_id]
      exact isCompl_bot_top
  · obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl (cuspKernel F)
    let P : (Fin N → ℂ) →ₗ[ℂ] (Fin N → ℂ) := Q.projection (cuspKernel F) hQ.symm
    refine ⟨P, ?_, Submodule.ker_projection hQ.symm, ?_, fun hle => (hn hle).elim⟩
    · apply LinearMap.ext; intro x
      exact Submodule.projection_apply_left hQ.symm
        ⟨P x, (Submodule.range_projection hQ.symm) ▸ LinearMap.mem_range_self P x⟩
    · rw [Submodule.range_projection hQ.symm]; exact hQ

/-- Equivalent Finite Survival characterization via the idempotent `SplitData` endomorphism `P`
splitting `Fin N → ℂ = cuspKernel F ⊕ range P`. -/
theorem adelic_idempotent_split_survival_iff {n N : ℕ}
    (F : Fin N → GL (Fin n) ℝ → integralLevelGL n → ℂ)
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)))
    (α : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ) → Fin n → ℂ)
    (g₀ : GL (Fin n) 𝔸[ℚ])
    (P : (Fin N → ℂ) →ₗ[ℂ] (Fin N → ℂ))
    (hker : LinearMap.ker P = cuspKernel F)
    (_hcompl : IsCompl (cuspKernel F) (LinearMap.range P))
    (U₀ : Finset (EigenConstraint n S))
    (U_H₀ : Finset (HeckeConstraint n S)) :
    let U := adelicRankAscent F S α U₀
    let U_H := splitHeckeAscent F S α P U_H₀
    let _hmono := splitHeckeAscent_mono F S α P U_H₀
    (Nonempty (AdelicRankSurvivalLevel F S α g₀ U N) ↔
      Nonempty (SplitHeckeSurvivalLevel F S α g₀ P U_H N)) ∧
    (Nonempty (SplitHeckeSurvivalLevel F S α g₀ P U_H N) ↔
      Nonempty (Thread (splitHeckeSurvivalDown F S α g₀ P U_H _hmono))) := by
  intro U U_H hmono
  have _ : ∀ k, Finite (SplitHeckeSurvivalLevel F S α g₀ P U_H k) := fun k => by
    unfold SplitHeckeSurvivalLevel; infer_instance
  obtain ⟨hsurv, _⟩ := complete_survival.{0, 0} (splitHeckeSurvivalDown F S α g₀ P U_H hmono)
  have hiffN : Nonempty (AdelicRankSurvivalLevel F S α g₀ U N) ↔
      Nonempty (SplitHeckeSurvivalLevel F S α g₀ P U_H N) := by
    constructor
    · intro ⟨x⟩
      refine ⟨⟨(), fun hmem => x.property ?_⟩⟩
      rw [adelicRankAscent_stabilizes F S α U₀ N le_rfl]
      rw [splitHeckeAscent_stabilizes F S α P U_H₀ N le_rfl,
        ← splitHecke_span_cusp_le F S α P hker.ge, Submodule.mem_map] at hmem
      obtain ⟨v, hv_mem, hv_eq⟩ := hmem
      have hdiff : adelicEv F g₀ - v ∈ cuspKernel F := by
        rw [← hker, LinearMap.mem_ker, map_sub, hv_eq, sub_self]
      have hcusp_sub : cuspKernel F ≤ Submodule.span ℂ (Set.range (adelicRowVec F S α)) :=
        Submodule.span_le.mpr (by
          rintro _ ⟨c, rfl⟩
          exact Submodule.subset_span ⟨CuspConstraint.toEigen S c, rfl⟩)
      have hadd := (Submodule.span ℂ (Set.range (adelicRowVec F S α))).add_mem
        (hcusp_sub hdiff) hv_mem
      rwa [sub_add_cancel] at hadd
    · intro ⟨x⟩
      refine ⟨⟨(), fun hmem => x.property ?_⟩⟩
      rw [adelicRankAscent_stabilizes F S α U₀ N le_rfl] at hmem
      have hP : P (adelicEv F g₀) ∈
          Submodule.map P (Submodule.span ℂ (Set.range (adelicRowVec F S α))) :=
        Submodule.mem_map_of_mem hmem
      rw [splitHecke_span_cusp_le F S α P hker.ge,
        ← splitHeckeAscent_stabilizes F S α P U_H₀ N le_rfl] at hP
      exact hP
  have hcutoff : Nonempty (SplitHeckeSurvivalLevel F S α g₀ P U_H N) ↔
      ∀ k, Nonempty (SplitHeckeSurvivalLevel F S α g₀ P U_H k) := by
    constructor
    · intro ⟨x⟩ k
      by_cases hkn : k ≤ N
      · exact ⟨project (splitHeckeSurvivalDown F S α g₀ P U_H hmono) hkn x⟩
      · have hNk : N ≤ k := by omega
        refine ⟨⟨(), fun hmem => x.property ?_⟩⟩
        rw [splitHeckeAscent_stabilizes F S α P U_H₀ N le_rfl]
        rw [splitHeckeAscent_stabilizes F S α P U_H₀ k hNk] at hmem
        exact hmem
    · intro hall; exact hall N
  exact ⟨hiffN, hcutoff.trans hsurv.existence.symm⟩

/-- Every noncoincidence-filtered local Hecke packet `(p, j)` gives a depth-1 `LevelCarrier`
capacity matrix with linearly independent rows (full row rank, zero closed-class traps). -/
theorem hecke_exit_packet_posDef_full_rank {n : ℕ}
    (p : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)) (j : ℕ) (hj : j ≤ n)
    [Fintype (Sheets (glK p n) (glHecke p n j))]
    (R : Finset (Fin (Fintype.card (Sheets (glK p n) (glHecke p n j))) ×
      Fin (Fintype.card (Sheets (glK p n) (glHecke p n j)))))
    (Rnc : ∀ i ∈ R, (HeckeCoincidence.packet
      (Fintype.card (Sheets (glK p n) (glHecke p n j))) Fintype.card_pos).coincidence i = false) :
    let d := Fintype.card (Sheets (glK p n) (glHecke p n j))
    let C := HeckeCoincidence.packet d Fintype.card_pos
    let P := Ravel.LevelCarrier.PacketTree.stationary C R Rnc
    LinearIndependent ℝ (fun i j => P.geometry.capacity 1 i j) := by
  intro d C P
  have hpos := (hecke_constraint_packet_posDef p j hj R Rnc).2.2.2.2
  rw [Fintype.linearIndependent_iff]
  intro c hsum
  by_contra hnz
  have hne0 : c ≠ 0 := fun h0 => hnz fun i => congrFun h0 i
  have hherm : (P.geometry.capacity 1)ᴴ = P.geometry.capacity 1 := hpos.1.eq
  have hmulvec : (P.geometry.capacity 1).mulVec c = 0 := by
    ext j'
    have hj' := congrFun hsum j'
    have htr : (fun i => P.geometry.capacity 1 j' i) = fun i => P.geometry.capacity 1 i j' := by
      funext i
      exact congrFun (congrFun hherm i) j'
    simpa [Matrix.mulVec, dotProduct, smul_eq_mul, htr, mul_comm] using hj'
  have hgt := hpos.dotProduct_mulVec_pos hne0
  rw [hmulvec, dotProduct_zero] at hgt
  exact lt_irrefl 0 hgt

/-- **Multi-Layer Parabolic Idempotent Filtration (`n > 2`, generalizing `n = 2` and `n ≤ 1`)**:
constructs an idempotent chain `P : ℕ → (Fin N → ℂ) →ₗ[ℂ] (Fin N → ℂ)` splitting each
parabolic cutoff `parabolicKernelUp F m` (`P 0 = LinearMap.id`, stabilizing at `m = n - 1` with
`ker (P m) = cuspKernel F`), uniformly for unit and non-unit finite levels. -/
theorem exists_parabolic_split_chain {n N : ℕ}
    (F : Fin N → GL (Fin n) ℝ → integralLevelGL n → ℂ) :
    ∃ P : ℕ → (Fin N → ℂ) →ₗ[ℂ] (Fin N → ℂ),
      (∀ m, (P m).comp (P m) = P m) ∧
      (∀ m, LinearMap.ker (P m) = parabolicKernelUp F m) ∧
      (∀ m, IsCompl (parabolicKernelUp F m) (LinearMap.range (P m))) ∧
      P 0 = LinearMap.id ∧
      ∀ m, n - 1 ≤ m → LinearMap.ker (P m) = cuspKernel F := by
  have hex : ∀ m : ℕ, ∃ Q : (Fin N → ℂ) →ₗ[ℂ] (Fin N → ℂ),
      Q.comp Q = Q ∧
      LinearMap.ker Q = parabolicKernelUp F m ∧
      IsCompl (parabolicKernelUp F m) (LinearMap.range Q) ∧
      (m = 0 → Q = LinearMap.id) := by
    intro m
    cases m with
    | zero =>
      refine ⟨LinearMap.id, rfl, ?_, ?_, fun _ => rfl⟩
      · rw [LinearMap.ker_id, parabolicKernelUp_zero]
      · rw [parabolicKernelUp_zero, LinearMap.range_id]
        exact isCompl_bot_top
    | succ m =>
      obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl (parabolicKernelUp F (m + 1))
      let Pm : (Fin N → ℂ) →ₗ[ℂ] (Fin N → ℂ) :=
        Q.projection (parabolicKernelUp F (m + 1)) hQ.symm
      refine ⟨Pm, ?_, Submodule.ker_projection hQ.symm, ?_, fun hm => (Nat.succ_ne_zero m hm).elim⟩
      · apply LinearMap.ext; intro x
        exact Submodule.projection_apply_left hQ.symm
          ⟨Pm x, (Submodule.range_projection hQ.symm) ▸ LinearMap.mem_range_self Pm x⟩
      · rw [Submodule.range_projection hQ.symm]; exact hQ
  choose P hP using hex
  refine ⟨P, fun m => (hP m).1, fun m => (hP m).2.1, fun m => (hP m).2.2.1,
    (hP 0).2.2.2 rfl, fun m hm => ?_⟩
  rw [(hP m).2.1, parabolicKernelUp_top F m hm]

/-- **Idempotent Split + Noncoincidence-Filter Characterization of `Eigenform n ℚ`**:
exact equivalence across all ranks `n` (`n ≤ 1`, `n = 2`, `n > 2`), unit and non-unit finite
levels, and arbitrary determinants via an explicit cusp-splitting idempotent `P ∘ₗ P = P`. -/
theorem eigenform_iff_idempotent_split_hecke_survival (n : ℕ) :
    Nonempty (FormsOfAllRanks.Statement.Eigenform n ℚ) ↔
    ∃ (N : ℕ) (F : Fin N → GL (Fin n) ℝ → integralLevelGL n → ℂ)
      (_hZ : ∀ i (γ : GL (Fin n) ℚ) (hγ : ratFinite n γ ∈ integralLevelGL n)
        (a : GL (Fin n) ℝ) (k : integralLevelGL n),
        F i (ratArch n γ * a) (⟨ratFinite n γ, hγ⟩ * k) = F i a k)
      (_hcont : ∀ i, Continuous (fun p : GL (Fin n) ℝ × integralLevelGL n => F i p.1 p.2))
      (_hbd : ∀ i, ∃ C, ∀ (a : GL (Fin n) ℝ) (k : integralLevelGL n), ‖F i a k‖ ≤ C)
      (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)))
      (_hunr : ∀ i, ∀ p ∉ S, ∀ (u : glK p n) (a : GL (Fin n) ℝ) (k : integralLevelGL n),
        F i a (k * embedIntegralGL n p u) = F i a k)
      (α : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ) → Fin n → ℂ)
      (g₀ : GL (Fin n) 𝔸[ℚ]) (U₀ : Finset (HeckeConstraint n S))
      (P : (Fin N → ℂ) →ₗ[ℂ] (Fin N → ℂ)),
      P.comp P = P ∧
      LinearMap.ker P = cuspKernel F ∧
      IsCompl (cuspKernel F) (LinearMap.range P) ∧
      (n ≤ 1 → P = LinearMap.id) ∧
      Nonempty (SplitHeckeSurvivalLevel F S α g₀ P (splitHeckeAscent F S α P U₀) N) := by
  rw [eigenform_iff_cusp_split_hecke_survival n]
  constructor
  · rintro ⟨N, F, hZ, hcont, hbd, S, hunr, α, g₀, U₀, hne⟩
    have hfull := ((adelic_cusp_split_survival_iff F S α g₀ ∅ U₀).1.mpr hne)
    obtain ⟨P, hPid, hker, hcompl, hle1⟩ := exists_cusp_split_idempotent F
    exact ⟨N, F, hZ, hcont, hbd, S, hunr, α, g₀, ∅, P, hPid, hker, hcompl, hle1,
      ((adelic_idempotent_split_survival_iff F S α g₀ P hker hcompl ∅ ∅).1.mp hfull)⟩
  · rintro ⟨N, F, hZ, hcont, hbd, S, hunr, α, g₀, U₀, P, _hPid, hker, hcompl, _hle1, hne⟩
    have hfull := (adelic_idempotent_split_survival_iff F S α g₀ P hker hcompl ∅ U₀).1.mpr hne
    exact ⟨N, F, hZ, hcont, hbd, S, hunr, α, g₀, ∅,
      ((adelic_cusp_split_survival_iff F S α g₀ ∅ ∅).1.mp hfull)⟩

end SplitAndNoncoincidenceFilter

end ExactValueClosure

#print axioms glLeftExtend_one
#print axioms glLeftExtend_left
#print axioms glLeftExtend_unramified
#print axioms glLeftExtend_hasSatake
#print axioms glLeftExtend_finiteWave_bounded
#print axioms glLeftExtend_surface_left_satake
#print axioms keepGL_one
#print axioms keepGL_right_integral
#print axioms glLeftExtend_marked_one
#print axioms glLeftExtend_marked_left
#print axioms glLeftExtend_marked_hasSatake
#print axioms glLeftExtend_marked_exits_satake
#print axioms glLeftExtend_marked_shear_zero
#print axioms glLeftExtend_marked_shear_half
#print axioms glLeftExtend_marked_surface
#print axioms glLeftExtend_marked_realizes
#print axioms glLeftExtend_marked_surface_realizes
#print axioms finite_clear_integral
#print axioms glIntExtend_ne_zero
#print axioms glIntExtend_left
#print axioms glIntExtend_unramified
#print axioms glIntExtend_continuous
#print axioms glIntExtend_bounded
#print axioms unbounded_hecke_move_survival
#print axioms gl_eigenform_rank_criterion
#print axioms eigenRowSpace_finite_cover
#print axioms rankAscent_stabilizes
#print axioms rank_survival_closure
#print axioms exact_dim_survival
#print axioms exact_value_closure_of_thread
#print axioms unbounded_hecke_word_exact_closure
#print axioms det_factor_survival_empty
#print axioms unipotent_invariant_survival_empty
#print axioms unramified_eq_glIntExtend
#print axioms unramified_eigenform_iff_rank_thread
#print axioms rank_cutoff_survival_iff
#print axioms unramified_eigenform_nonempty_iff_finite_survival
#print axioms rank_one_finite_survival
#print axioms hecke_packet_posDef_excludes_nc
#print axioms gl_hecke_packet_posDef
#print axioms arch_span_eigenform_iff_rank_survival
#print axioms non_unipotent_necessary_for_eigenform
#print axioms glAdelicExtend_automorphic
#print axioms gl_adelic_eigenform_rank_criterion
#print axioms adelic_rank_survival_closure
#print axioms adelic_eq_glAdelicExtend
#print axioms eigenform_iff_adelic_rank_thread
#print axioms adelic_rank_cutoff_survival_iff
#print axioms eigenform_nonempty_iff_finite_survival
#print axioms adelic_span_eigenform_iff_rank_survival
#print axioms adelic_unipotent_invariant_survival_empty
#print axioms adelic_non_unipotent_necessary_for_eigenform
#print axioms rank_le_one_finite_survival
#print axioms adelicRowVec_eq_raw
#print axioms hecke_constraint_packet_posDef
#print axioms adelic_rank_survival_noncoincidence_equiv
#print axioms parabolicKernelUp_zero
#print axioms parabolicKernelUp_mono
#print axioms parabolicKernelUp_top
#print axioms cuspKernel_eq_bot_of_le_one
#print axioms splitHeckeAscent_stabilizes
#print axioms adelic_split_projection_criterion
#print axioms adelic_cusp_split_survival_iff
#print axioms eigenform_iff_cusp_split_hecke_survival
#print axioms parabolicKernelUp_succ
#print axioms cuspKernel_eq_iSup_layers
#print axioms exists_cusp_split_idempotent
#print axioms adelic_idempotent_split_survival_iff
#print axioms hecke_exit_packet_posDef_full_rank
#print axioms exists_parabolic_split_chain
#print axioms eigenform_iff_idempotent_split_hecke_survival

end
end Foundations.NumberTheory.AbelianSurfaces.PointCounts.GLOrbitTransport

namespace GLOrbitAudit
open Lean Foundations.NumberTheory.AbelianSurfaces

private partial def deps (env : Environment) (n : Name) : StateM NameSet Unit := do
  if (← get).contains n then return
  modify (·.insert n)
  if let some c := env.find? n then
    for d in c.getUsedConstantsAsSet do
      if d.toString.contains "Foundations." ∨ d.toString.contains "MeasureTheory." then deps env d

set_option maxHeartbeats 5000000 in
run_cmd do
  let env ← getEnv
  let names := ((deps env ``PointCounts.GLOrbitTransport.glLeftExtend_marked_surface_realizes).run {}).2.toList
  let hits := names.filter fun n =>
    ["Galois", "Faltings", "Surface.action", "Surface.placesFrob", "Surface.chosenFrob",
      "Surface.spinFactor", "Surface.integralFactor", "Surface.FirstLevel", "integralReading",
      "cyclotomic", "analyticSections", "MeasureTheory"].any fun t => n.toString.contains t
  unless hits.isEmpty do throwError "Unexpected dependencies {hits}"
  for root in [``Foundations.Logic.Survival.complete_survival,
      ``PointCounts.GlobalGLn.allDownGL_survival,
      ``PointCounts.HeckeCoincidence.strict_sum,
      ``PointCounts.HeckeCoincidence.exits_iff,
      ``Foundations.Substitutions.Model.CompletePacket.coincidenceSupport,
      ``Scalar.Betti.simple_quotient,
      ``PointCounts.GlobalGLn.surfaceEulerPoly,
      ``PointCounts.GlobalGLn.surfaceEulerPoly_pointCounts,
      ``PointCounts.GLOrbitTransport.glLeftExtend_marked_hasSatake,
      ``PointCounts.GLOrbitTransport.glLeftExtend_marked_exits_satake,
      ``PointCounts.GLOrbitTransport.glLeftExtend_marked_shear_zero,
      ``PointCounts.GLOrbitTransport.glLeftExtend_marked_realizes] do
    unless names.contains root do throwError "Missing dependency {root}"
  logInfo m!"Audited {names.length} declarations for GL_4 marked orbit transport and simple quotient."
end GLOrbitAudit