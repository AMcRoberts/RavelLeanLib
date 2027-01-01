import Foundations.NumberTheory.AbelianSurfaces.PointCounts.CyclicSource

namespace Foundations.NumberTheory.AbelianSurfaces.CyclicCut
open LocalHecke Matrix ATG PointCounts.GlobalGLn PointCounts.GLOrbitTransport
open Cardinal
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 350000

variable {n : ℕ} [NeZero n] (w : LocalHecke.Prime) {S : Finset LocalHecke.Prime}

def action (r : HeckeConstraint n S) : Module.End ℂ ↥(sourceOrbit (n:=n) w S) :=
  (sheets r).restrict (source_preserve w r)

theorem action_comm (hw : w ∈ S) :
    ∀ a ∈ Set.range (action (n:=n) (S:=S) w),
      ∀ b ∈ Set.range (action (n:=n) (S:=S) w), a*b = b*a := by
  rintro _ ⟨r,rfl⟩ _ ⟨t,rfl⟩
  apply LinearMap.ext
  intro φ
  exact Subtype.ext (source_comm w hw r t φ.val φ.property)

theorem action_countable : (Set.range (action (n:=n) (S:=S) w)).Countable := by
  rw [Set.countable_coe_iff.symm]
  let _ : Countable LocalHecke.Prime := Scalar.Places.count_places ℚ
  let T := Set.range (action (n:=n) (S:=S) w)
  let code (x : T) := (x.property.choose.p,x.property.choose.j)
  apply Function.Injective.countable (f:=code)
  intro a b eq
  apply Subtype.ext
  have same (r t : HeckeConstraint n S) (h : (r.p,r.j) = (t.p,t.j)) :
      action w r = action w t := by
    obtain ⟨p,hp,π,hπ,i,li,hi,g⟩ := r
    obtain ⟨q,hq,ρ,hρ,j,lj,hj,z⟩ := t
    change (p,i) = (q,j) at h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    rfl
  exact a.property.choose_spec.symm.trans ((same _ _ eq).trans b.property.choose_spec)

def start (S : Finset LocalHecke.Prime) : ↥(sourceOrbit (n:=n) w S) :=
  ⟨source w n,Submodule.subset_span ⟨[],rfl⟩⟩

abbrev operators (S : Finset LocalHecke.Prime) :=
  Algebra.adjoin ℂ (Set.range (action (n:=n) (S:=S) w))

def readStart : ↥(operators (n:=n) w S) →ₗ[ℂ] ↥(sourceOrbit (n:=n) w S) where
  toFun a := a.val (start w S)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

set_option maxHeartbeats 2400000 in
theorem read_onto : Function.Surjective (readStart (n:=n) (S:=S) w) := by
  have reach (φ : space n) (h : φ ∈ sourceOrbit w S) :
      ∃ a : operators (n:=n) w S, (readStart w a).val = φ := by
    change φ ∈ Submodule.span ℂ _ at h
    induction h using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨rs,rfl⟩ := hx
      induction rs with
      | nil => exact ⟨1,rfl⟩
      | cons r rs ih =>
        obtain ⟨a,ha⟩ := ih
        let t : operators (n:=n) w S := ⟨action w r,Algebra.subset_adjoin ⟨r,rfl⟩⟩
        exact ⟨t*a,congrArg (sheets r) ha⟩
    | zero => exact ⟨0,rfl⟩
    | add x y _ _ hx hy =>
      obtain ⟨a,rfl⟩ := hx
      obtain ⟨b,rfl⟩ := hy
      exact ⟨a+b,rfl⟩
    | smul c x _ hx =>
      obtain ⟨a,rfl⟩ := hx
      exact ⟨c • a,rfl⟩
  intro φ
  obtain ⟨a,h⟩ := reach φ.val φ.property
  exact ⟨a,Subtype.ext h⟩

open scoped IsMulCommutative in
theorem cyclic_readout {V : Type} [AddCommGroup V] [Module ℂ V]
    (A : Subalgebra ℂ (Module.End ℂ V)) (comm : IsMulCommutative A)
    (size : Module.rank ℂ A ≤ ℵ₀) (v : V) (nz : v ≠ 0)
    (gen : ∀ x : V, ∃ a : A, a.val v = x)
    :
    ∃ L : Module.Dual ℂ V, L v = 1 ∧
      ∀ a : A, ∀ x, L (a.val x) = L (a.val v) * L x := by
  let _ : Nontrivial V := ⟨_,_,nz⟩
  let ev : A →ₗ[ℂ] V := ⟨⟨fun a => a.val v,fun _ _ => rfl⟩,fun _ _ => rfl⟩
  have inj : Function.Injective ev := by
    intro a b eq
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    obtain ⟨t,rfl⟩ := gen x
    calc
      _ = ev (a*t) := rfl
      _ = ev (t*a) := congrArg ev (mul_comm a t)
      _ = t.val (ev a) := rfl
      _ = t.val (ev b) := congrArg t.val eq
      _ = ev (t*b) := rfl
      _ = ev (b*t) := congrArg ev (mul_comm t b)
      _ = _ := rfl
  let e := LinearEquiv.ofBijective ev ⟨inj,gen⟩
  obtain ⟨χ⟩ := residue_character A size
  let L := χ.toLinearMap.comp e.symm.toLinearMap
  have val (a : A) : L (ev a) = χ a := congrArg χ (e.symm_apply_apply a)
  refine ⟨L,(val 1).trans (map_one χ),fun t x => ?_⟩
  obtain ⟨a,rfl⟩ := gen x
  change L (ev (t*a)) = L (ev t) * L (ev a)
  rw [val,val,val,map_mul]

theorem small_algebra {V : Type} [AddCommGroup V] [Module ℂ V]
    (s : Set (Module.End ℂ V)) (h : s.Countable) :
    Module.rank ℂ (Algebra.adjoin ℂ s) ≤ ℵ₀ :=
  (Algebra.rank_adjoin_le (R:=ℂ) s).trans
    (max_le (Cardinal.le_aleph0_iff_set_countable.mpr h) le_rfl)

theorem simultaneous_dual (hw : w ∈ S) :
    ∃ L : Module.Dual ℂ ↥(sourceOrbit (n:=n) w S), L (start w S) = 1 ∧
      (∀ r : HeckeConstraint n S, r.j = n → L (action w r (start w S)) = 1) ∧
      ∀ r : HeckeConstraint n S, ∀ x, L (action w r x) =
        L (action w r (start w S)) * L x := by
  have nz : start (n:=n) w S ≠ 0 := by
    intro eq
    exact one_ne_zero ((source_one w (n:=n)).symm.trans (congrArg (fun x => x.val.val 1) eq))
  let _ : AddCommGroup ↥(space n) := Submodule.addCommGroup _
  let _ : AddCommGroup ↥(sourceOrbit (n:=n) w S) := Submodule.addCommGroup _
  obtain ⟨L,h1,law⟩ := cyclic_readout (operators (n:=n) w S)
    (Algebra.isMulCommutative_adjoin ℂ (action_comm w hw))
    (small_algebra _ (action_countable (n:=n) (S:=S) w)) (start w S) nz (read_onto w)
  refine ⟨L,h1,fun r hr => ?_,fun r => law ⟨action w r,Algebra.subset_adjoin ⟨r,rfl⟩⟩⟩
  have top : action w r (start w S) = start w S := Subtype.ext (source_top w hw r hr)
  rw [top,h1]

#print axioms simultaneous_dual
open private rootsOf prod_X_sub_rootsOf from Foundations.NumberTheory.AbelianSurfaces.PointCounts.GlobalGLnModularity

open Polynomial in
theorem normalize_values (n : ℕ) (p : LocalHecke.Prime) (d : ℕ → ℂ) :
    ∃ α : Fin n → ℂ, ∀ j, 1 ≤ j → j ≤ n →
      d j = (Real.sqrt (p.asIdeal.absNorm : ℝ) : ℂ) ^ (j*(n-j)) *
        ∑ s ∈ Finset.univ.powersetCard j, ∏ i ∈ s, α i := by
  let r := (Real.sqrt (p.asIdeal.absNorm : ℝ) : ℂ)
  have nz : r ≠ 0 := Complex.ofReal_ne_zero.mpr
    (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (qNorm_pos p))).ne'
  let c (i : Fin n) := (-1 : ℂ)^(n-i.val) * (d (n-i.val) / r^((n-i.val)*i.val))
  let P := X^n + ∑ i : Fin n, C (c i) * X^i.val
  have mon : P.Monic := monic_X_pow_add (degree_sum_fin_lt c)
  have deg : P.natDegree = n := by
    unfold P
    rw [natDegree_add_eq_left_of_degree_lt (by rw [degree_X_pow]; exact degree_sum_fin_lt c),
      natDegree_X_pow]
  let a := rootsOf P mon deg
  refine ⟨a,fun j lo hi => ?_⟩
  let b : Fin n := ⟨n-j,by omega⟩
  have coeffP : P.coeff (n-j) = c b := by
    unfold P
    rw [coeff_add,coeff_X_pow,if_neg (by omega),zero_add,finsetSum_coeff,
      Finset.sum_eq_single b]
    · rw [coeff_C_mul_X_pow,if_pos rfl]
    · intro i _ ne
      rw [coeff_C_mul_X_pow,if_neg (fun eq => ne (Fin.ext eq.symm))]
    · simp
  have eq := vieta_prod_X_sub_C a j hi
  have hp : ∏ i, (X - C (a i)) = P := prod_X_sub_rootsOf P mon deg
  rw [hp,coeffP] at eq
  let e : SubsetCard n j ≃ ↥((Finset.univ : Finset (Fin n)).powersetCard j) :=
    ⟨fun I => ⟨I.val,Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,I.property⟩⟩,
     fun I => ⟨I.val,(Finset.mem_powersetCard.mp I.property).2⟩,fun _ => rfl,fun _ => rfl⟩
  rw [← Finset.sum_coe_sort ((Finset.univ : Finset (Fin n)).powersetCard j),
    ← Equiv.sum_comp e (fun I => ∏ i ∈ I.val, a i)]
  unfold c at eq
  rw [show n - b.val = j by change n - (n-j) = j; omega] at eq
  change d j = r^(j*b.val) * ∑ I : SubsetCard n j, ∏ i ∈ I.val, a i
  exact (div_eq_iff (pow_ne_zero _ nz)).mp
    (mul_left_cancel₀ (pow_ne_zero j (neg_ne_zero.mpr one_ne_zero)) eq) |>.trans (mul_comm _ _)

theorem dual_satake (hw : w ∈ S) :
    ∃ (L : Module.Dual ℂ ↥(sourceOrbit (n:=n) w S)) (α : LocalHecke.Prime → Fin n → ℂ),
      (∀ r : HeckeConstraint n S, r.j = n → r.expected α = 1) ∧
      L (start w S) = 1 ∧ ∀ r : HeckeConstraint n S, ∀ x,
        L (action w r x) = r.expected α * L x := by
  obtain ⟨L,norm,nz,law⟩ := simultaneous_dual (n:=n) w hw
  let d (p : LocalHecke.Prime) (j : ℕ) :=
    if h : p ∉ S ∧ 1 ≤ j ∧ j ≤ n then
      L (action w ⟨p,h.1,localPi p,val_localPi p,j,h.2.1,h.2.2,1⟩ (start w S))
    else 0
  choose α eq using fun p => normalize_values n p (d p)
  have value (r : HeckeConstraint n S) : L (action w r (start w S)) = r.expected α := by
    have h := eq r.p r.j r.lo r.hj
    unfold d at h
    rw [dif_pos ⟨r.hp,r.lo,r.hj⟩] at h
    exact h
  exact ⟨L,α,fun r hr => (value r).symm.trans (nz r hr),norm,
    fun r x => (law r x).trans (congrArg (· * L x) (value r))⟩

open NumberField
open scoped NumberField.AdeleRing

theorem finite_readout (L : Module.Dual ℂ ↥(sourceOrbit (n:=n) w S))
    (F : Finset ↥(sourceOrbit (n:=n) w S)) :
    ∃ c : GL (Fin n) 𝔸[ℚ] →₀ ℂ, ∀ x ∈ F,
      c.sum (fun g a => a * x.val.val g) = L x := by
  let _ : AddCommGroup ↥(space n) := Submodule.addCommGroup _
  let _ : AddCommGroup ↥(sourceOrbit (n:=n) w S) := Submodule.addCommGroup _
  let W := Submodule.span ℂ (↑F : Set ↥(sourceOrbit (n:=n) w S))
  let _ : AddCommGroup W := Submodule.addCommGroup _
  let _ : FiniteDimensional ℂ W := FiniteDimensional.span_of_finite ℂ F.finite_toSet
  let ev (g : GL (Fin n) 𝔸[ℚ]) : Module.Dual ℂ W :=
    { toFun := fun x => x.val.val.val g
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have h : ⨅ g, LinearMap.ker (ev g) ≤ LinearMap.ker (L.domRestrict W) := by
    intro x hx
    have zero : x = 0 := by
      apply Subtype.ext
      apply Subtype.ext
      apply Subtype.ext
      funext g
      exact LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp hx g)
    rw [zero]
    exact Submodule.zero_mem _
  have mem := FiniteDimensional.mem_span_of_iInf_ker_le_ker (L:=ev) (K:=L.domRestrict W) h
  obtain ⟨c,hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp mem
  refine ⟨c,fun x hx => ?_⟩
  have eq := LinearMap.congr_fun hc (⟨x,Submodule.subset_span hx⟩ : W)
  simp only [Finsupp.sum,LinearMap.sum_apply,LinearMap.smul_apply] at eq
  exact eq

open RamanujanBound.Statement

/-- One parameter family across all finite lists. The sampling weights
can depend on the list. They integrate both sides of each challenge row. -/
theorem finite_challenge (hw : w ∈ S) :
    ∃ α : LocalHecke.Prime → Fin n → ℂ,
    ∀ T : Finset (HeckeConstraint n S × ↥(sourceOrbit (n:=n) w S)),
    ∃ c : GL (Fin n) 𝔸[ℚ] →₀ ℂ,
      c.sum (fun g a => a * (source w n).val g) = 1 ∧
      ∀ z ∈ T, let r := z.1
               let φ := z.2.val.val
               c.sum (fun g a => a *
                 ∑ᶠ y ∈ MulAction.orbit (maximalCompact n r.p)
                   (QuotientGroup.mk (heckeMatrix r.ϖ r.j) : LocalGL r.p n ⧸ maximalCompact n r.p),
                   φ (g * matrixAt r.p y.out)) =
                 r.expected α * c.sum (fun g a => a * φ g) := by
  obtain ⟨L,α,_,norm,law⟩ := dual_satake (n:=n) w hw
  refine ⟨α,fun T => ?_⟩
  let F := insert (start w S) (T.image Prod.snd ∪ T.image (fun z => action w z.1 z.2))
  obtain ⟨c,read⟩ := finite_readout w L F
  refine ⟨c,(read _ (Finset.mem_insert_self _ _)).trans norm,?_⟩
  intro z hz
  have a : z.2 ∈ F := Finset.mem_insert_of_mem (Finset.mem_union_left _
    (Finset.mem_image.mpr ⟨z,hz,rfl⟩))
  have b : action w z.1 z.2 ∈ F := Finset.mem_insert_of_mem (Finset.mem_union_right _
    (Finset.mem_image.mpr ⟨z,hz,rfl⟩))
  dsimp only
  simp_rw [as_sum z.1 z.2.val (source_orbit_good w hw _ z.1.hp z.2.val z.2.property)]
  exact (read _ b).trans ((law z.1 z.2).trans (congrArg (z.1.expected α * ·) (read _ a).symm))

#print axioms finite_challenge

#print axioms dual_satake
#print axioms finite_readout
end
end Foundations.NumberTheory.AbelianSurfaces.CyclicCut
