/- Ravel Project, various models
Recover the same spherical function from smooth representations with
the same unaveraged double-coset eigenvalues. Only scalar-valued
locally constant functions on the compact subgroup are integrated. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.BettiReturn

namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Betti
open MeasureTheory Topology
noncomputable section
variable {B V : Type} [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
    [AddCommGroup V] [Module ℂ V] (π : B →* Module.End ℂ V) (K : Subgroup B)

theorem local_orbit (x : V) (sm : x ∈ smooth π) :
    IsLocallyConstant (fun k : K => π (k.val⁻¹) x) := by
  obtain ⟨H,op,fix⟩ := sm
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro k
  have cont : Continuous (fun l : K => l.val*k.val⁻¹) := by fun_prop
  have ev : ∀ᶠ l : K in 𝓝 k, l.val*k.val⁻¹ ∈ H :=
    (cont.tendsto k).eventually (op.eventually_mem (by simp))
  filter_upwards [ev] with l hl
  have e := congrArg (fun v => π (l.val⁻¹) v) (fix (l.val*k.val⁻¹) hl)
  simpa only [← Module.End.mul_apply,← map_mul,inv_mul_cancel_left] using e.symm

theorem invariant_form (compact : IsCompact (K : Set B))
    (sm : ∀ x, x ∈ smooth π) (v : V) (live : v ≠ 0) (fix : v ∈ fixed π K) :
    ∃ L : V →ₗ[ℂ] ℂ, L v = 1 ∧ ∀ k : K, ∀ x, L (π k.val x) = L x := by
  obtain ⟨l,hl⟩ := Module.Projective.exists_dual_eq_one ℂ live
  let : CompactSpace K := isCompact_iff_compactSpace.mp compact
  let : MeasurableSpace K := borel K
  have : BorelSpace K := ⟨rfl⟩
  let C : TopologicalSpace.PositiveCompacts K := ⟨⟨Set.univ,isCompact_univ⟩,by simp⟩
  let μ := Measure.haarMeasure C
  have mass : μ Set.univ = 1 := Measure.haarMeasure_self (K₀ := C)
  let f (x : V) (k : K) := l (π k.val⁻¹ x)
  have integ (x) : Integrable (f x) μ := by
    have lc : IsLocallyConstant (f x) := (local_orbit π K x (sm x)).comp l
    exact lc.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let L : V →ₗ[ℂ] ℂ := {
    toFun := fun x => ∫ k, f x k ∂μ
    map_add' := by
      intro x y
      have e : f (x+y) = f x + f y := funext fun k => by simp [f]
      rw [e]; exact integral_add (integ x) (integ y)
    map_smul' := by
      intro r x
      simp only [f,map_smul,RingHom.id_apply,smul_eq_mul,integral_const_mul] }
  refine ⟨L,?_,?_⟩
  · have e : f v = fun _ => 1 := funext fun k => by
      dsimp [f]
      rw [fix _ (K.inv_mem k.property),hl]
    change (∫ k, f v k ∂μ) = 1
    rw [e,integral_const]
    simp [Measure.real,mass]
  · intro k x
    have e : f (π k.val x) = fun u => f x (k⁻¹*u) := by
      funext u
      simp only [f,← Module.End.mul_apply,← map_mul,Subgroup.coe_mul,Subgroup.coe_inv,
        mul_inv_rev,inv_inv]
    change (∫ u, f (π k.val x) u ∂μ) = ∫ u, f x u ∂μ
    rw [e]
    exact integral_mul_left_eq_self (μ := μ) (f x) k⁻¹

def coefficient (L : V →ₗ[ℂ] ℂ) : V →ₗ[ℂ] B → ℂ where
  toFun x g := L (π g x)
  map_add' := by intros; funext g; simp
  map_smul' := by intros; funext g; simp

omit [TopologicalSpace B] [IsTopologicalGroup B] in
theorem coefficient_intertwines (L : V →ₗ[ℂ] ℂ) (g : B) (x : V) :
    coefficient π L (π g x) = rightRegular B g (coefficient π L x) := by
  funext h
  change L (π h (π g x)) = L (π (h*g) x)
  rw [map_mul,Module.End.mul_apply]

omit [TopologicalSpace B] [IsTopologicalGroup B] in
theorem coefficient_at (L : V →ₗ[ℂ] ℂ) (v : V) (one : L v = 1)
    (inv : ∀ k : K, ∀ x, L (π k.val x) = L x)
    (t : B) {I : Type} [Fintype I] [Nonempty I] (rep : I → K)
    (c : ℂ) (eig : ∑ i, π ((rep i).val*t) v = c • v) :
    coefficient π L v t = c / Fintype.card I := by
  have e := congrArg L eig
  simp only [map_sum,map_smul,one,smul_eq_mul,mul_one,map_mul,Module.End.mul_apply,inv,
    Finset.sum_const,Finset.card_univ] at e
  rw [eq_div_iff (by exact_mod_cast Fintype.card_ne_zero (α := I)),mul_comm]
  rw [← Nat.cast_smul_eq_nsmul ℂ,smul_eq_mul] at e
  exact e


variable {W : Type} [AddCommGroup W] [Module ℂ W]

/-- Both embeddings of the cyclic vectors give the same function on
the places where the eigenvalues match. The linear maps themselves
need not be injective on unrelated summands. -/
theorem match_functions (σ : B →* Module.End ℂ W) (compact : IsCompact (K : Set B))
    (sp : ∀ x, x ∈ smooth π) (ss : ∀ y, y ∈ smooth σ)
    (x : V) (y : W) (nx : x ≠ 0) (ny : y ≠ 0)
    (fx : x ∈ fixed π K) (fy : y ∈ fixed σ K) :
    ∃ (P : V →ₗ[ℂ] B → ℂ) (Q : W →ₗ[ℂ] B → ℂ),
      P x 1 = 1 ∧ Q y 1 = 1 ∧
      (∀ b v, P (π b v) = rightRegular B b (P v)) ∧
      (∀ b w, Q (σ b w) = rightRegular B b (Q w)) ∧
      ∀ (t : B) {I : Type} [Fintype I] [Nonempty I] (rep : I → K) (c : ℂ),
        (∑ i, π ((rep i).val*t) x) = c • x →
        (∑ i, σ ((rep i).val*t) y) = c • y →
        P x t = Q y t ∧ P x t = c / Fintype.card I := by
  obtain ⟨l,hl,il⟩ := invariant_form π K compact sp x nx fx
  obtain ⟨m,hm,im⟩ := invariant_form σ K compact ss y ny fy
  refine ⟨coefficient π l,coefficient σ m,?_,?_,coefficient_intertwines π l,
    coefficient_intertwines σ m,?_⟩
  · change l (π 1 x) = 1; rw [map_one,Module.End.one_apply,hl]
  · change m (σ 1 y) = 1; rw [map_one,Module.End.one_apply,hm]
  · intro t I _ _ rep c a b
    have p := coefficient_at π K l x hl il t rep c a
    have q := coefficient_at σ K m y hm im t rep c b
    exact ⟨p.trans q.symm,p⟩

def smoothAction : B →* Module.End ℂ (smooth π) where
  toFun b := (π b).restrict (smooth_translate π b)
  map_one' := by
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    change π 1 v.val = _
    rw [map_one,Module.End.one_apply]
    rfl
  map_mul' g h := by
    apply LinearMap.ext
    intro v
    exact Subtype.ext (LinearMap.congr_fun (map_mul π g h) v.val)

theorem smoothAction_all (x : smooth π) : x ∈ smooth (smoothAction π) := by
  obtain ⟨H,op,h⟩ := x.property
  exact ⟨H,op,fun k hk => Subtype.ext (h k hk)⟩

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Betti
