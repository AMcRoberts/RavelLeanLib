/- Ravel Project, various models
The rank of the observed history module, with the original Galois
action and the comparison to the saturated arithmetic algebra. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.CarrierRank
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open PisotSpec PisotSpec.AdelicSadic Matrix Betti TraceComparison Spin CategoryTheory AlgebraicGeometry
open PisotSpec.NonunitReturnSeparation
open Filter
open scoped CategoryTheory.MonObj
noncomputable section
variable {n p : ℕ} [Fact p.Prime]
variable (F : AdelicSadic.Family n) (a : F.ι) (i : Fin n)
variable (A : Variety) [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
  (d : FirstLevel A p)
local notation "O" => ℤ_[p]
local notation "V" => Fin n → ℤ
local notation "U" => Index → Integral A p
local notation "J" => principalFrame A d.basis
local notation "D" => deepAlgebra (integralDual d.basis (action A)) (J)

def stableHistory (H : (V) →+ O) (l : ℕ) :
    StableTate A d →ₗ[O] (ExitSpace F l →+ StableTate A d) where
  toFun y := {
    toFun := fun z => H z.val.1 • y
    map_zero' := by change H 0 • y = 0; rw [map_zero]; exact zero_smul (O) y
    map_add' := by
      intro x z
      change H (x.val.1+z.val.1) • y = _
      rw [map_add]; exact add_smul _ _ y }
  map_add' x y := AddMonoidHom.ext fun z => smul_add (H z.val.1) x y
  map_smul' r x := AddMonoidHom.ext fun z => smul_comm (H z.val.1) r x

theorem stable_recovery (H : (V) →+ O) (l : ℕ) (v : V) (unit : H v = 1)
    (x : StableTate A d) :
    stableHistory F A d H l x (exitEquiv F l v) = x := by
  change H v • x = _
  rw [unit]; exact one_smul (O) x

theorem stable_injective (H : (V) →+ O) (l : ℕ) (v : V) (unit : H v = 1) :
    Function.Injective (stableHistory F A d H l) := by
  intro x y e
  exact (stable_recovery F A d H l v unit x).symm.trans
    ((DFunLike.congr_fun e _).trans (stable_recovery F A d H l v unit y))

def matrixHistory (H : (V) →+ O) (l : ℕ) :=
  (stableHistory F A d H l).comp (carrierMatrix A d)

theorem observed_kernel (H : (V) →+ O) (l : ℕ) (v : V) (unit : H v = 1) :
    (matrixHistory F A d H l).ker = (inside (D)).toSubmodule := by
  rw [← carrier_kernel]
  ext X
  rw [LinearMap.mem_ker,LinearMap.mem_ker,matrixHistory,LinearMap.comp_apply,
    map_eq_zero_iff _ (stable_injective F A d H l v unit)]

def projectedReading (H : (V) →+ O) (l m : ℕ) (u : U) : ExitSpace F l →+ StableTate A d :=
  (Tate.map p (stableProjection A d m)).toAddMonoidHom.comp (limitReading F A d H l m u)

theorem projected_matrix (H : (V) →+ O) (l m : ℕ) (X : Four O) :
    projectedReading F A d H l m (fun i => Tate.synth d.basis (X i)) =
      matrixHistory F A d H l X := by
  apply AddMonoidHom.ext
  intro z
  change Tate.map p (stableProjection A d m)
      (H z.val.1 • quotientThread A d m (fun i => Tate.synth d.basis (X i))) =
    H z.val.1 • carrierMatrix A d X
  rw [map_smul]; rfl

theorem projected_range (H : (V) →+ O) (l m : ℕ) :
    Set.range (projectedReading F A d H l m) =
      (LinearMap.range (stableHistory F A d H l) : Set _) := by
  ext y
  constructor
  · rintro ⟨u,rfl⟩
    let X : Four O := Matrix.of fun i j => d.basis.repr (u i) j
    have e : (fun i => Tate.synth d.basis (X i)) = u :=
      funext fun i => d.basis.sum_repr (u i)
    exact ⟨carrierMatrix A d X,(projected_matrix F A d H l m X).symm.trans
      (congrArg (projectedReading F A d H l m) e)⟩
  · rintro ⟨x,rfl⟩
    obtain ⟨X,rfl⟩ := carrier_onto A d x
    exact ⟨_,projected_matrix F A d H l m X⟩

theorem exit_equivariant (H : (V) →+ O) (l m : ℕ) (g : J)
    (u : U) (z : ExitSpace F l) :
    limitReading F A d H l m (fun i => integralAction A p g.val (u i)) z =
      Tate.map p (quotientAction A d.basis (J) m g) (limitReading F A d H l m u z) := by
  change H z.val.1 • quotientThread A d m (fun i => integralAction A p g.val (u i)) =
    Tate.map p (quotientAction A d.basis (J) m g) (H z.val.1 • quotientThread A d m u)
  rw [map_smul]; rfl

theorem rank_lifted_LCP (hn : 2 ≤ n) (bad : (p:ℤ) ∣ F.mat.det) :
    ∃ (P : LatticePool F) (v : V) (H : (V) →+ O) (M r : ℕ),
      H v = 1 ∧ (r = 0 ↔ uniformFrames A d.basis) ∧ (r = 0 ∨ 3 ≤ r) ∧ r ≤ 15 ∧
      (∀ m ≥ M, ∀ k, lossCount A d m k = p^(r*k)) ∧
      ∀ α : F.ι, ∃ j : (P.packet α).NC, j.val.val = (i,i,observedLength F.ell v) ∧
        (∃ l u, P.FirstExit α j l u) ∧
        ∀ l u, P.FirstExit α j l u →
          (exitEquiv F l v).val = (v,-u) ∧ HasCarrier (historyLength F.ell F.beta l) ∧
          ¬ HasCarrier F.ell ∧
          (∃ (s : ℕ) (c : O) (b : Fin n) (t : ℕ → ℕ) (B : ℕ → ℤ) (φ : ℕ → ℕ),
            StrictMono φ ∧ (F.mat.det : O)*c = (p:O)^s ∧
            ∀ (z : ExitSpace F l) k, ∀ᶠ j in atTop, k ≤ φ j ∧
              ∀ m w, p^(φ j-k) • exitReading F a A d s c m (t (φ j)) b (B (φ j)) l w z =
                (limitReading F A d H l m w z).val k) ∧
          (matrixHistory F A d H l).ker = (inside (D)).toSubmodule ∧
          (∀ m, Set.range (projectedReading F A d H l m) =
            (LinearMap.range (stableHistory F A d H l) : Set _)) ∧
          Nonempty (Module.Basis (Fin r) O (LinearMap.range (stableHistory F A d H l))) ∧
          (r ≠ 0 ↔ ∃ w : U, ∀ m k, addOrderOf
            ((limitReading F A d H l m w (exitEquiv F l v)).val (k+1)) = p^(k+1)) := by
  obtain ⟨P,v,H,s,c,b₀,t,B,φ,mono,unit,scale,seeds⟩ := coherent_exit_LCP F a i A d hn bad
  obtain ⟨M,r,hr,alt,cap,g,_,⟨b⟩,_⟩ := carrier_rank A d
  refine ⟨P,v,H,M,r,unit,hr,alt,cap,g,fun α => ?_⟩
  obtain ⟨j,eq,path,all⟩ := seeds α
  refine ⟨j,eq,path,fun l u hit => ?_⟩
  obtain ⟨pair,carrier,orig,_,lim⟩ := all l u hit
  exact ⟨pair,carrier,orig,⟨s,c,b₀,t,B,φ,mono,scale,lim⟩,observed_kernel F A d H l v unit,projected_range F A d H l,
    ⟨b.map (LinearEquiv.ofInjective _ (stable_injective F A d H l v unit))⟩,
    (not_congr hr).trans (limit_persistence_iff F A d H v unit l)⟩
/-- A matrix multiplication descends to the observed history precisely
when it preserves the saturated kernel. Testing the identity suffices,
since the kernel is the integral part of an algebra. -/
theorem history_multiplication_iff (H : (V) →+ O) (l : ℕ) (v : V) (unit : H v = 1)
    (T : Four O) :
    (∃ f : (ExitSpace F l →+ StableTate A d) → (ExitSpace F l →+ StableTate A d),
      ∀ X, f (matrixHistory F A d H l X) = matrixHistory F A d H l (T * X)) ↔
      T ∈ inside (D) := by
  classical
  let R := matrixHistory F A d H l
  have ker := observed_kernel F A d H l v unit
  have one : R 1 = 0 := by
    apply LinearMap.mem_ker.mp
    change (1 : Four O) ∈ (matrixHistory F A d H l).ker
    rw [ker]
    change integralCast p 1 ∈ D
    rw [map_one]
    exact (D).one_mem
  constructor
  · rintro ⟨f,hf⟩
    have eq := (hf 1).symm.trans (congrArg f (one.trans (map_zero R).symm))
    have z : R T = 0 := by simpa only [mul_one,mul_zero,map_zero] using eq.trans (hf 0)
    have hk := LinearMap.mem_ker.mpr z
    change T ∈ (matrixHistory F A d H l).ker at hk
    rwa [ker] at hk
  · intro ht
    have respect (X Y : Four O) (e : R X = R Y) : R (T * X) = R (T * Y) := by
      apply sub_eq_zero.mp
      rw [← map_sub R,← mul_sub]
      apply LinearMap.mem_ker.mp
      change T * (X-Y) ∈ (matrixHistory F A d H l).ker
      rw [ker]
      change integralCast p (T * (X-Y)) ∈ D
      rw [map_mul]
      have hz : X-Y ∈ (matrixHistory F A d H l).ker :=
        LinearMap.mem_ker.mpr (by change R (X-Y) = 0; rw [map_sub,e,sub_self])
      rw [ker] at hz
      exact (D).mul_mem ht hz
    let f (y : ExitSpace F l →+ StableTate A d) :=
      if h : ∃ X, R X = y then R (T * h.choose) else 0
    refine ⟨f,fun X => ?_⟩
    have h : ∃ Y, R Y = R X := ⟨X,rfl⟩
    unfold f
    rw [dif_pos h]
    exact respect _ _ h.choose_spec

/-- The two Pisot actions together descend exactly in the return case. -/
theorem paired_history_iff (H : (V) →+ O) (l : ℕ) (v : V) (unit : H v = 1)
    (σ : PisotSpec.Subst 4) (pisot : σ.InvertiblePisot) (e : Fin 4 ≃ Index) (i j : Index) :
    let T := placedIncidence σ e
    let R := matrixHistory F A d H l
    uniformFrames A d.basis ↔ ∀ Z ∈ ({T,T + Matrix.single i j 1} : Set (Four ℤ)),
      ∃ f : (ExitSpace F l →+ StableTate A d) → (ExitSpace F l →+ StableTate A d),
        ∀ X, f (R X) = R (Z.map (Int.castRingHom O) * X) := by
  intro T R
  have each (Z : Four ℤ) :
      (∃ f : (ExitSpace F l →+ StableTate A d) → (ExitSpace F l →+ StableTate A d),
        ∀ X, f (R X) = R (Z.map (Int.castRingHom O) * X)) ↔
      Z.map (Int.castRingHom ℚ_[p]) ∈ spinSpan A d.basis (J) := by
    rw [history_multiplication_iff F A d H l v unit]
    change integralCast p (Z.map (Int.castRingHom O)) ∈ (D).toSubmodule ↔ _
    rw [action_span]
    have eq : integralCast p (Z.map (Int.castRingHom O)) = Z.map (Int.castRingHom ℚ_[p]) := by
      ext u w
      exact map_intCast (algebraMap O ℚ_[p]) (Z u w)
    rw [eq]
  refine (paired_incidence_iff A d.basis σ pisot e i j).trans ?_
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
  refine ⟨?_,fun h => ⟨(each _).mp (h _ (Or.inl rfl)),(each _).mp (h _ (Or.inr rfl))⟩⟩
  rintro ⟨h,k⟩ Z (rfl | rfl)
  · exact (each _).mpr h
  · exact (each _).mpr k

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
