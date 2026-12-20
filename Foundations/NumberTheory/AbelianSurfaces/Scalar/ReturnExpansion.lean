/- Ravel Project, various models
Read one signed chain with both ancestor and child coordinates available.
Eliminating the ancestor first gives the ordinary Pisot inflation. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.ReturnPhase
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open PisotSpec PisotSpec.Subst PisotSpec.TileChains PisotSpec.SlowSpan Matrix
noncomputable section
variable {n : ℕ} (sigma : Subst n) {ell : Fin n → ℝ} {beta : ℝ}
local notation "Pos" => Fin n → ℤ

def expansionRead (ell : Fin n → ℝ) (X : Fin n → Lau n) (k : ℕ)
    (h : Fin n → (Pos) → Fin n → (Pos) → ℝ) : ℝ :=
  ∑ i, ev (fun v => ∑ c, ell c * ev (h i v c)
    (chain (sigma.iter k i) ((sigma.mat^k) *ᵥ v) c)) (X i)

theorem expansion_parent (len : sigma.LengthVec beta ell) (X : Fin n → Lau n)
    (k : ℕ) (h : (Pos) → ℝ) :
    expansionRead sigma ell X k (fun _ v _ _ => h v) =
      beta^k * ∑ i, ell i * ev h (X i) := by
  have each (u : List (Fin n)) (D : Pos) (c : Fin n) (s : ℝ) :
      ev (fun _ => s) (chain u D c) = s * (ab u c : ℝ) := by
    rw [← NoRealTrap.ev_chain_one]
    unfold ev
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have row (i : Fin n) (v : Pos) :
      (∑ c, ell c * ev (fun _ => h v) (chain (sigma.iter k i) ((sigma.mat^k) *ᵥ v) c))
      = beta^k * ell i * h v := by
    rw [← sigma.len_iter len k i,Subst.len,sum_map_eq_ab,Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [each]; ring
  rw [expansionRead,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [row]
  simp only [ev,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem child_term (i c : Fin n) (k : ℕ) (f : Lau n) (h : (Pos) → ℝ) :
    ev h ((mu sigma k f • chain (sigma.iter k i) 0) c) =
    ev (fun v => ev h (chain (sigma.iter k i) ((sigma.mat^k) *ᵥ v) c)) f := by
  conv_lhs => rw [expand f,map_sum,Finset.sum_smul,Finset.sum_apply,ev_sum]
  conv_rhs => rw [expand f,ev_sum]
  apply Finset.sum_congr rfl
  intro v _
  rw [ev_single,mu_single]
  let D := (sigma.mat^k) *ᵥ v
  have t : AddMonoidAlgebra.single D (f.coeff v) = (f.coeff v) • mon D := by
    simp [mon,AddMonoidAlgebra.smul_single]
  rw [t,smul_assoc,mon_chain,add_zero,Pi.smul_apply]
  generalize chain (sigma.iter k i) D c = g
  change ev h (f.coeff v • g) = _ * ev h g
  conv_lhs => rw [expand g,Finset.smul_sum,ev_sum]
  conv_rhs => rw [expand g,ev_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  rw [AddMonoidAlgebra.smul_single,ev_single,ev_single]
  simp [mul_assoc]

theorem expansion_child (ell : Fin n → ℝ) (X : Fin n → Lau n) (k : ℕ)
    (h : Fin n → (Pos) → ℝ) :
    expansionRead sigma ell X k (fun _ _ => h) =
      ∑ c, ell c * ev (h c) (infl sigma k X c) := by
  simp only [expansionRead,infl,Finset.sum_apply,ev_sum,child_term,Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun c i =>
    ell c * ev (fun v => ev (h c) (chain (sigma.iter k i) ((sigma.mat^k) *ᵥ v) c)) (X i))]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [ev,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem child_cap (len : sigma.LengthVec beta ell) (X : Fin n → Lau n) (k : ℕ)
    (h : Fin n → (Pos) → ℝ) (bound : ∀ i v, |h i v| ≤ 1) :
    |expansionRead sigma ell X k (fun _ _ => h)| ≤
      (∑ c, ell c) * nrm (infl sigma k X) := by
  rw [expansion_child,nrm,Finset.mul_sum]
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  refine Finset.sum_le_sum fun c _ => ?_
  rw [abs_mul,abs_of_pos (len.1 c)]
  refine mul_le_mul (Finset.single_le_sum (f := ell) (fun i _ => (len.1 i).le)
    (Finset.mem_univ c)) ?_ (abs_nonneg _) (Finset.sum_nonneg fun i _ => (len.1 i).le)
  unfold wt ev
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  exact Finset.sum_le_sum fun v _ => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (bound c v) (abs_nonneg _)
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
