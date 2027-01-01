import Foundations.NumberTheory.AbelianSurfaces.PointCounts.CyclicRadial

namespace Foundations.NumberTheory.AbelianSurfaces.CyclicCut
open LocalHecke Matrix PointCounts.GlobalGLn PointCounts.GLOrbitTransport
open PointCounts.GlobalGLn.Challenge ATG ATG.Phase Scalar.Places Scalar.Betti.Central
open NumberField RamanujanBound.Statement Rat.HeightOneSpectrum
open scoped Classical NumberField.AdeleRing
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
variable {n : ℕ}
local notation "P" => LocalHecke.Prime
local notation "G" => GL (Fin n) 𝔸[ℚ]

def primeAt (p q : P) := Units.map (algebraMap ℚ (LocalField q)).toMonoidHom (globalPrime p)
def primeReal (p : P) := Units.map (algebraMap ℚ ℝ).toMonoidHom (globalPrime p)
def primeRat (n : ℕ) (p : P) := GeneralLinearGroup.scalar (Fin n) (globalPrime p)
def centralStep (n : ℕ) (p : P) := matrixAt p (glHecke p n n)

theorem primeReal_pos (p : P) : 0 < (primeReal p).val := by
  change 0 < algebraMap ℚ ℝ (natGenerator p)
  rw [map_natCast]
  exact Nat.cast_pos.mpr (prime_natGenerator p).pos

theorem rational_at (p q : P) :
    projGLAt n q (ratFinite n (primeRat n p)) =
      GeneralLinearGroup.scalar (Fin n) (primeAt p q) := by
  have map : projGLAt n q (ratFinite n (primeRat n p)) =
      GeneralLinearGroup.map (algebraMap ℚ (LocalField q)) (primeRat n p) := by
    apply Units.ext
    apply Matrix.ext
    intro i j
    rfl
  rw [map,primeRat,GeneralLinearGroup.map_scalar]
  rfl

theorem local_unit (q : P) (a : (LocalField q)ˣ) (h : Valued.v a.val = 1) :
    ∃ u : (LocalInt q)ˣ, GeneralLinearGroup.scalar (Fin n) a = unitAt q n u := by
  have mem := (unit_mem_int_iff q (u:=a)).mpr ((val_eq_one_iff_ord_zero q a.ne_zero).mp h)
  let u : (LocalInt q)ˣ := ⟨⟨a.val,mem.1⟩,⟨a.inv,mem.2⟩,
    Subtype.ext a.val_inv,Subtype.ext a.inv_val⟩
  refine ⟨u,?_⟩
  change _ = GeneralLinearGroup.map (algebraMap (LocalInt q) (LocalField q))
    (GeneralLinearGroup.scalar (Fin n) u)
  rw [GeneralLinearGroup.map_scalar]
  exact congrArg (GeneralLinearGroup.scalar (Fin n)) (Units.ext rfl)

theorem top_scalar (n : ℕ) (p : P) :
    glHecke p n n = GeneralLinearGroup.scalar (Fin n) (localPi p) := by
  apply Units.ext
  change (Matrix.diagonal fun i : Fin n => (if i.val < n then localPi p else 1).val) =
    Matrix.diagonal (fun _ : Fin n => (localPi p).val)
  simp only [Fin.isLt,if_true]

def residualUnit (n : ℕ) (p : P) : GL (Fin n) 𝔸[ℚ] :=
  ratAdele n (primeRat n p)⁻¹ * centralStep n p * dilation n (primeReal p)

open private archEmbed arch_archEmbed finite_archEmbed from Foundations.NumberTheory.AbelianSurfaces.PointCounts.GLOrbitTransport

theorem residual_real (n : ℕ) (p : P) : arch n (residualUnit n p) = 1 := by
  rw [residualUnit,map_mul,map_mul,arch_ratAdele,map_inv,centralStep,arch_one,mul_one,
    dilation,arch_archEmbed,ratArch,primeRat,GeneralLinearGroup.map_scalar]
  exact inv_mul_cancel _

theorem residual_at (n : ℕ) (p q : P) :
    ∃ u : (LocalInt q)ˣ, pr q (residualUnit n p) = unitAt q n u := by
  unfold pr residualUnit centralStep dilation
  rw [map_mul (finite n),finite_archEmbed,mul_one,map_mul (finite n),finite_ratAdele,
    map_inv,matrix_at,map_mul,map_inv,rational_at]
  have e : (primeAt p q).val = (natGenerator p : LocalField q) := by
    change algebraMap ℚ (LocalField q) (natGenerator p) = _
    rw [map_natCast]
  by_cases eq : q = p
  · subst q
    rw [projGLAt_embedGLAt_same,top_scalar,← map_inv,← map_mul]
    apply local_unit
    rw [Units.val_mul,Units.val_inv_eq_inv_val,e,map_mul,map_inv₀,gen_val,val_localPi,
      inv_mul_cancel₀ (WithZero.exp_ne_zero)]
  rw [projGLAt_embedGLAt_ne n eq,mul_one,← map_inv]
  apply local_unit
  rw [Units.val_inv_eq_inv_val,e,map_inv₀,gen_else p q eq,inv_one]

theorem residual_integral (n : ℕ) (p : P) : finite n (residualUnit n p) ∈ integralLevelGL n := by
  intro q
  obtain ⟨u,eq⟩ := residual_at n p q
  change pr q (residualUnit n p) ∈ glK q n
  rw [eq]
  exact unitAt_mem q u

variable [NeZero n] (w : P)
def centred (hn : 1 < n) := radial (packet w hn)

theorem centred_one (hn : 1 < n) : (centred w hn).val 1 = 1 :=
  (radial_one _).trans (packet_one w hn)

theorem centred_cusp (hn : 1 < n) : IsCuspForm (centred w hn).val := by
  obtain ⟨cont,bd,left,cusp⟩ := (centred w hn).property
  exact ⟨fun zero => one_ne_zero ((centred_one w hn).symm.trans (congrFun zero 1)),
    cont,bd,left,cusp⟩

theorem centred_good (hn : 1 < n) (p : P) (ne : p ≠ w) :
    IsUnramified p (centred w hn).val := by
  intro k hk g
  exact radial_unit _ _ (ht_away p k hk) (packet_away w hn p ne k hk) g

theorem centred_global (hn : 1 < n) (p : P) (g : G) :
    (centred w hn).val (g * centralStep n p) = (centred w hn).val g := by
  have int := residual_integral n p
  have real := residual_real n p
  obtain ⟨u,loc⟩ := residual_at n p w
  have ht1 : ht (residualUnit n p) = 1 := by
    rw [ht_compact _ int,real,map_one,Units.val_one,abs_one]
  have h := radial_unit _ _ ht1 (packet_integral w hn _ real int u loc) g
  have comm : g * ratAdele n (primeRat n p)⁻¹ = ratAdele n (primeRat n p)⁻¹ * g := by
    rw [ratAdele,primeRat,← map_inv,GeneralLinearGroup.map_scalar]
    exact (GeneralLinearGroup.scalar_commute _ _).symm
  unfold residualUnit at h
  rw [← mul_assoc,radial_scale (NeZero.pos n) _ _ _ (primeReal_pos p),
    ← mul_assoc,comm,mul_assoc,(radial (packet w hn)).property.2.2.1] at h
  exact h

theorem global_top (hn : 1 < n) :
    ∃ φ : G → ℂ, IsCuspForm φ ∧ φ 1 = 1 ∧ ∀ p : P, p ≠ w →
      IsUnramified p φ ∧
      ∀ ϖ : (LocalField p)ˣ, Valued.v ϖ.val = WithZero.exp (-1:ℤ) → ∀ g : G,
      ∑ᶠ y ∈ MulAction.orbit (maximalCompact n p)
        (QuotientGroup.mk (heckeMatrix ϖ n) : LocalGL p n ⧸ maximalCompact n p),
        φ (g * matrixAt p y.out) = φ g := by
  refine ⟨_,centred_cusp w hn,centred_one w hn,fun p hp => ⟨centred_good w hn p hp,?_⟩⟩
  intro ϖ hϖ g
  let r : HeckeConstraint n {w} := ⟨p,by simpa only [Finset.mem_singleton] using hp,
    ϖ,hϖ,n,NeZero.pos n,le_rfl,g⟩
  have good := centred_good w hn p hp
  exact (as_sum r _ good g).trans ((central_action r rfl _ good g).trans (centred_global w hn p g))

#print axioms global_top
end
end Foundations.NumberTheory.AbelianSurfaces.CyclicCut
