/- Ravel Project, various models
One fixed family, packet, matched pair and collection of arithmetic lifts.
Compare the full arithmetic sum and its propagation under the NC kernel. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.PrefixSurvival
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open PisotSpec PisotSpec.AdelicSadic Matrix Betti CategoryTheory AlgebraicGeometry
open Foundations.Substitutions.Model PisotMassGap
open scoped CategoryTheory.MonObj
noncomputable section
variable {n p : ℕ} [Fact p.Prime] (F : AdelicSadic.Family n) (a : F.ι) (i : Fin n)
variable (A : Variety) [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
  (d : FirstLevel A p)
local notation "Q" => projectOrbit A d.basis (principalFrame A d.basis)
local notation "U" => Index → Integral A p
local notation "O" => ℤ_[p]

theorem joint_prefix_gap (hn : 2 ≤ n) (bad : (p : ℤ) ∣ F.mat.det) :
    ∃ (P : LatticePool F) (_ : Nonempty (P.packet a).NC),
    let C := P.packet a
    ∃ (N M r s D : ℕ) (c : O) (ρ : ℝ),
      (r = 0 ↔ uniformFrames A d.basis) ∧ (r = 0 ∨ 3 ≤ r) ∧ r ≤ 15 ∧
      0 < D ∧ 0 ≤ ρ ∧ ρ < 1 ∧ 0 < massGap C ∧
      (F.mat.det : O)*c = (p:O)^s ∧
      ∀ w : List F.ι, N ≤ w.length →
      ∃ (b : Fin n) (pair : matchingIndices ((F.block w).img i))
        (l : ℕ → ℕ) (B : ℕ → ℤ) (h : ℕ → (Fin n → ℤ) → ℤ),
        placedPair F i w pair ∧ ∀ m ≥ M, ∀ k : ℕ,
        letI := @Fintype.ofFinite (lost A d m k) (lost_finite A d m k)
        ∀ T : lost A d m k → (U), (∀ x, (Q) (m+k) (strand A (T x) k) = x.val) →
        let f := fun x => P.signal a (fun _ =>
          prefixRow F a A d s c (m+k) (l k) w b (B k) (T x))
        let E := ∑ x, P.defect a (f x)
        (∀ x, B k • prefixTable F a i A d s c (m+k) (l k) w (T x) b pair = x.val) ∧
        E = ∑ j ∈ Finset.range k, ((p:ℝ)^(r*(j+1)) - (p:ℝ)^(r*j)) *
          P.defect a (orderSignal F a P p (h k) (j+1)) ∧
        ((p:ℝ)^(r*k)-1)*(massGap C * speedSquared C) ≤ E ∧
        E ≤ ((p:ℝ)^(r*k)-1)*Fintype.card C.NC ∧
        ∑ x, P.defect a ((C.ncKernel.transfer ())^[D*k] (f x)) ≤
          Fintype.card C.NC * ρ^k := by
  classical
  obtain ⟨P,small,gen⟩ := LatticePool.spanning F hn a i
  obtain ⟨ne,mass⟩ := P.positive_mass a hn small
  obtain ⟨N,dec⟩ := stationary_factorization F a i hn
  obtain ⟨s,c,scale,get⟩ := dec p bad
  obtain ⟨M,r,hr,g⟩ := exact_growth A d
  obtain ⟨_,alt,cap⟩ := exponent_balance A d M r g
  obtain ⟨L,D,dpos,ρ,lo,lt,propagate⟩ := joint_survival P a A d hn
  refine ⟨P,ne,N,M+L,r,s,D,c,ρ,hr,alt,cap,dpos,lo,lt,mass,scale,fun w hw => ?_⟩
  obtain ⟨b,pair,l,B,h,placed,eq⟩ := get w hw
  refine ⟨b,pair,l,B,h,placed,fun m hm k => ?_⟩
  let := @Fintype.ofFinite (lost A d m k) (lost_finite A d m k)
  intro T rep f E
  have hM : M ≤ m := by omega
  have matched := fun u => ((eq k).2 A d (m+k) u).1
  have formula := exact_energy_sum F a A d P g m k hM s c (l k) w b (B k) (h k)
    (fun u => ((eq k).2 A d (m+k) u).2) T rep
  refine ⟨fun x => (matched _).trans (rep x),formula,?_,formula.le.trans
    (order_budget P a p r k (Fact.out : p.Prime).one_lt.le (h k)),?_⟩
  · have low := total_reading_cost F a i A d P hn gen s c m k (l k) w b (B k)
      pair placed matched T rep
    rw [g m hM k,Nat.cast_pow] at low
    rw [P.exact_energy a small]
    exact low
  · apply propagate m (by omega) k f
    intro x j
    unfold f LatticePool.signal
    split <;> norm_num
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
