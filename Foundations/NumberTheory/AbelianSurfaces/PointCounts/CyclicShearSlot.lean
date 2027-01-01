import Foundations.NumberTheory.AbelianSurfaces.PointCounts.CyclicReturnCount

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
open Filter Topology
open private archEmbed arch_archEmbed finite_archEmbed finiteEmbed finite_finiteEmbed
  arch_finiteEmbed finiteEmbed_mul continuous_archEmbed continuous_finiteEmbed
  from Foundations.NumberTheory.AbelianSurfaces.PointCounts.GLOrbitTransport

local notation "A" => GL (Fin n) ℝ


open private secondCountableAdele from Foundations.NumberTheory.AbelianSurfaces.PointCounts.GLOrbitTransport
namespace Individual
local notation "P" => LocalHecke.Prime
open Rat.HeightOneSpectrum Scalar.Betti.Central
open private unipotent_add_mat from Foundations.NumberTheory.AbelianSurfaces.PointCounts.GLOrbitTransport
variable (p : P)
local notation "L" => LocalField p
local notation "K" => glK p n
local notation "X" => glHecke p n 1
local notation "Y" => glHecke p n (n-1)
local notation "C" => glHecke p n n
local notation "B" => Fin n → Fin n → LocalField p

omit [NeZero n] in
theorem unip_sum {R : Type} [CommRing R] (k : ℕ)
    (x : Fin n → Fin n → R) (m : ℕ) :
    unipotent k (m • x) = (unipotent k x)^m := by
  induction m with
  | zero =>
    rw [zero_smul,pow_zero]
    apply Units.ext
    apply Matrix.ext
    intro i j
    simp [unipotent]
  | succ m ih =>
    rw [succ_nsmul,pow_succ,← ih]
    exact unipotent_add_mat k _ _

omit [NeZero n] in
theorem integral_unip (x : B) (h : ∀ i j, x i j ∈ LocalInt p) :
    unipotent (n-1) x ∈ K := by
  rw [← compact_eq]
  exact ⟨unipotent (n-1) (fun i j => (⟨_,h i j⟩ : LocalInt p)),unip_map _ _ _⟩

omit [NeZero n] in
theorem shear_conjugate (x : B) :
    Y * unipotent (n-1) x = unipotent (n-1) (fun i j => (localPi p).val * x i j) * Y := by
  apply Units.ext
  apply Matrix.ext
  intro i j
  let D := diagonal (fun i : Fin n => (if i.val < n-1 then localPi p else 1).val)
  change (D * (unipotent (n-1) x).val) i j =
    ((unipotent (n-1) (fun i j => (localPi p).val * x i j)).val * D) i j
  unfold D
  rw [Matrix.diagonal_mul,Matrix.mul_diagonal]
  by_cases eq : i = j
  · subst j
    simp only [unipotent,Matrix.add_apply,Matrix.of_apply,if_neg (show ¬ (i.val < n-1 ∧ n-1 ≤ i.val) from fun h => h.1.not_ge h.2),add_zero,Matrix.one_apply_eq,one_mul,mul_one]
  by_cases live : i.val < n-1 ∧ n-1 ≤ j.val
  · simp [unipotent,eq,live,not_lt.mpr live.2]
  simp only [unipotent,Matrix.add_apply,Matrix.of_apply,if_neg live,Matrix.one_apply_ne eq,
    add_zero,zero_mul,mul_zero]

omit [NeZero n] in
theorem compact_shear (x : B) (hx : ∀ i j, (natGenerator p : L)*x i j ∈ LocalInt p) :
    ∃ k : K, Y * unipotent (n-1) x = k.val * Y := by
  have unit : (localPi p).val / (natGenerator p : L) ∈ LocalInt p := by
    change Valued.v ((localPi p).val / (natGenerator p : L)) ≤ 1
    rw [map_div₀,val_localPi,gen_val,div_self WithZero.exp_ne_zero]
  have h (i j) : (localPi p).val * x i j ∈ LocalInt p := by
    have e := mul_mem unit (hx i j)
    have nz : (natGenerator p : L) ≠ 0 := by
      intro eq
      have bad := gen_val p
      rw [eq,map_zero] at bad
      exact WithZero.exp_ne_zero bad.symm
    rwa [← mul_assoc,div_mul_cancel₀ _ nz] at e
  exact ⟨⟨_,integral_unip p _ h⟩,shear_conjugate p x⟩

theorem shear_slot (hp : p ∉ S) (hn : 1 < n)
    (x : B) (hx : ∀ i j, (natGenerator p : L)*x i j ∈ LocalInt p) :
    let r : Rows := ⟨p,hp,localPi p,val_localPi p,1,le_rfl,NeZero.pos n,1⟩
    let t : Rows := ⟨p,hp,localPi p,val_localPi p,n-1,Nat.le_sub_one_of_lt hn,Nat.sub_le _ _,1⟩
    ∃ (s : r.Sheet) (a : t.Sheet) (k : K),
      matrixAt p (unipotent (n-1) x) * centralStep n p =
        point r s * point t a * matrixAt p k.val := by
  intro r t
  obtain ⟨u,hu⟩ := compact_shear p x hx
  obtain ⟨a,b,e⟩ := reverse_local (n:=n) p
  have back : C = b.val * X * a.val * Y := by
    have eq : C * X⁻¹ = a.val * Y * b.val := eq_inv_mul_iff_mul_eq.mp e
    have comm : b.val * C = C * b.val := Subgroup.mem_center_iff.mp (central_matrix p n) _
    apply mul_right_cancel (b:=b.val)
    have step : X * (a.val * Y * b.val) = C := by
      rw [← eq,← mul_assoc,show X * C = C * X from Subgroup.mem_center_iff.mp (central_matrix p n) _,mul_inv_cancel_right]
    rw [← comm,← step]
    simp only [mul_assoc]
  let s : r.Sheet := QuotientGroup.mk b
  let M := s.out.val * X
  have mem : M⁻¹ * (b.val * X) ∈ K := QuotientGroup.eq.mp (column_eq _ _ b)
  let l : K := ⟨_,mem⟩
  let z := l * a * u
  let j : t.Sheet := QuotientGroup.mk z
  let N := j.out.val * Y
  have lastMem : N⁻¹ * (z.val * Y) ∈ K := QuotientGroup.eq.mp (column_eq _ _ z)
  refine ⟨s,j,⟨_,lastMem⟩,?_⟩
  change matrixAt p (unipotent (n-1) x) * matrixAt p C =
    matrixAt p M * matrixAt p N * matrixAt p (N⁻¹ * (z.val * Y))
  rw [← map_mul,← map_mul,← map_mul,mul_assoc M,mul_inv_cancel_left,
    show unipotent (n-1) x * C = C * unipotent (n-1) x from
      Subgroup.mem_center_iff.mp (central_matrix p n) _,back,mul_assoc _ Y,hu]
  have eq : M * l.val = b.val * X := mul_inv_cancel_left _ _
  unfold z
  rw [Subgroup.coe_mul,Subgroup.coe_mul,← mul_assoc M,← mul_assoc M,← mul_assoc M,eq,mul_assoc _ u.val]

#print axioms shear_slot
end Individual
end
end Foundations.NumberTheory.AbelianSurfaces.CyclicCut
