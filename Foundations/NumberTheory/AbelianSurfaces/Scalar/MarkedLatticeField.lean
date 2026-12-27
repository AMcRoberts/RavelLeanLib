/- Ravel Project, various models
Bounded fields for marked orbit lattices, tested on the original ordered
point tuples at every precision. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.PrimitiveTraceTransverse

namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open AlgebraicGeometry CategoryTheory Matrix Betti Filter Topology
open scoped CategoryTheory.MonObj

noncomputable section

variable {p : ℕ} [Fact p.Prime] (A : Variety) [GrpObj A] [IsProper A.hom]
  [GeometricallyIntegral A.hom] (d : FirstLevel A p)

local notation "O" => ℤ_[p]
local notation "K" => ℚ_[p]
local notation "H" => principalFrame A d.basis
local notation "ρ" => integralDual d.basis (action A)
local notation "S" => Subalgebra.toSubmodule (inside (deepAlgebra ρ H))

private theorem principal_recover_into (D : Subalgebra K (Four K)) (g : H)
    (l : ℕ) (nz : l ≠ 0) (mem : integralCast p (ρ g.val ^ l) ∈ D) :
    integralCast p (ρ g.val) ∈ D := by
  have congr : (PadicInt.toZModPow 2).mapMatrix (ρ g.val) = 1 := by
    have act : stageAction A d.basis 2 g.val = stageAction A d.basis 2 1 :=
      (show stageAction A d.basis 2 g.val = 1 from g.property).trans (map_one _).symm
    have e := (congruence_iff A d.basis 2 g.val 1).mp act
    change (PadicInt.toZModPow 2).mapMatrix (ρ g.val) =
      (PadicInt.toZModPow 2).mapMatrix (ρ 1) at e
    rwa [map_one,map_one] at e
  have div (i j : Index) : (p : O)^2 ∣ (ρ g.val - 1) i j := by
    rw [← Ideal.mem_span_singleton,← PadicInt.ker_toZModPow,RingHom.mem_ker]
    have e : (PadicInt.toZModPow 2).mapMatrix (ρ g.val-1) = 0 := by
      rw [map_sub,congr,map_one,sub_self]
    exact congrFun (congrFun e i) j
  choose X hX using div
  have eq : ρ g.val = 1+(p : O)^2 • Matrix.of X := by
    rw [add_comm,← sub_eq_iff_eq_add]
    exact Matrix.ext hX
  change (ρ g.val)^l ∈ inside D at mem
  rw [eq] at mem ⊢
  exact recover_power D l nz (Matrix.of X) mem

private theorem rational_mem_of_marked_approximations (V : Submodule K (Four K))
    (X : Four O) (approx : ∀ n, ∃ Y : Four O, integralCast p Y ∈ V ∧
      matrixPoints A d.basis n Y = matrixPoints A d.basis n X) :
    integralCast p X ∈ V := by
  choose Y hy ey using approx
  have tend : Tendsto Y atTop (𝓝 X) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    apply Metric.tendsto_atTop.mpr
    intro ε pos
    obtain ⟨m,hm⟩ := PadicInt.exists_pow_neg_lt p pos
    refine ⟨m,fun n hn => ?_⟩
    have e := coord_eq d.basis n (Tate.synth d.basis (Y n i)) (Tate.synth d.basis (X i))
      (congrFun (ey n) i) j
    rw [synth_row,synth_row] at e
    apply lt_of_le_of_lt _ hm
    rw [dist_eq_norm,PadicInt.norm_le_pow_iff_mem_span_pow,← PadicInt.ker_toZModPow,
      RingHom.mem_ker,map_sub,sub_eq_zero]
    rw [← PadicInt.cast_toZModPow m n hn,← PadicInt.cast_toZModPow m n hn,e]
  have cont : Continuous (fun M : Four O => M.map (algebraMap O K)) := by
    apply continuous_matrix
    intro i j
    exact continuous_subtype_val.comp ((continuous_apply j).comp (continuous_apply i))
  exact V.closed_of_finiteDimensional.mem_of_tendsto
    ((cont.tendsto X).comp tend) (Eventually.of_forall hy)

/-- The rational span of the full principal orbit is the least subspace
that can contain the marked conjugates at all precisions over fields of
bounded degree. The stabilizers may vary with precision. The condition
is on original ordered point tuples, before taking a quotient. -/
theorem bounded_marked_fields_iff_principal_span (V : Submodule K (Four K)) :
    (∃ C : ℕ, ∀ n, ∃ J : Subgroup Galois, 0 < J.index ∧ J.index ≤ C ∧
      ∀ g ∈ J, ∃ X : Four O, integralCast p X ∈ V ∧
        matrixPoints A d.basis n X = snapshot A d.basis n g) ↔
      spinSpan A d.basis H ≤ V := by
  constructor
  · rintro ⟨C,marked⟩
    apply Submodule.span_le.mpr
    rintro _ ⟨g,rfl⟩
    let z := integralCast p (ρ g.val ^ C.factorial)
    have powers (l : ℕ) : z^l ∈ V := by
      have value : integralCast p (ρ g.val ^ (C.factorial*l)) ∈ V := by
        apply rational_mem_of_marked_approximations A d
        intro n
        obtain ⟨J,pos,cap,mem⟩ := marked n
        have kill : (g.val⁻¹)^C.factorial ∈ J :=
          J.pow_mem_of_index_ne_zero_of_dvd pos.ne' _ (fun m hm hle => Nat.dvd_factorial hm (hle.trans cap))
        have lift : ((g.val⁻¹)^C.factorial)^l ∈ J := J.pow_mem kill l
        obtain ⟨X,hX,eq⟩ := mem _ lift
        refine ⟨X,hX,?_⟩
        rw [eq,← pow_mul,inv_pow,← matrix_orbit,map_pow]
      simpa only [z,map_pow,pow_mul] using value
    let alg := Algebra.adjoin K ({z} : Set (Four K))
    have subset : alg.toSubmodule ≤ V := by
      rw [show alg.toSubmodule = Submodule.span K (Submonoid.powers z : Set (Four K)) by
        dsimp [alg]
        rw [Algebra.adjoin_eq_span,Submonoid.powers_eq_closure]]
      exact Submodule.span_le.mpr (by rintro _ ⟨l,rfl⟩; exact powers l)
    have result := principal_recover_into A d alg g C.factorial (Nat.factorial_ne_zero _)
      (Algebra.subset_adjoin (Set.mem_singleton z))
    change matrixAction d.basis (action A) g.val ∈ V
    rw [← scalar_extension]
    exact subset result
  · intro h
    refine ⟨(H).index,fun n =>
      ⟨H,Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite,le_rfl,fun g hg => ?_⟩⟩
    refine ⟨ρ g⁻¹,?_ ,matrix_orbit A d.basis n g⁻¹ |>.trans (by rw [inv_inv])⟩
    change (ρ ((⟨g,hg⟩ : H)⁻¹).val).map (algebraMap O K) ∈ V
    rw [scalar_extension]
    exact h (Submodule.subset_span ⟨(⟨g,hg⟩ : H)⁻¹,rfl⟩)

/-- A proper proposed lattice that already supplies the transverse
directions cannot also supply the marked frame over uniformly bounded
fields. This tests the entire principal span, without a rank case. -/
theorem transverse_marked_completion_field_escape (V : Submodule K (Four K))
    (proper : V ≠ ⊤) (transverse : V ⊔ spinSpan A d.basis H = ⊤) (C : ℕ) :
    ∃ n, ∀ J : Subgroup Galois, 0 < J.index → J.index ≤ C →
      ∃ g ∈ J, ∀ X : Four O, integralCast p X ∈ V →
        matrixPoints A d.basis n X ≠ snapshot A d.basis n g := by
  by_contra! bad
  have h := (bounded_marked_fields_iff_principal_span A d V).mp ⟨C,bad⟩
  rw [sup_eq_left.mpr h] at transverse
  exact proper transverse

private def boundedIndexPowers (C : ℕ) : Subgroup Galois :=
  Subgroup.closure (Set.range fun g : H => g.val ^ C.factorial)

private theorem boundedIndexPowers_le (C : ℕ) (J : Subgroup Galois)
    (pos : 0 < J.index) (cap : J.index ≤ C) : boundedIndexPowers A d C ≤ J := by
  rw [boundedIndexPowers,Subgroup.closure_le]
  rintro _ ⟨g,rfl⟩
  exact J.pow_mem_of_index_ne_zero_of_dvd pos.ne' _
    (fun m hm hle => Nat.dvd_factorial hm (hle.trans cap))

private theorem principal_span_le_boundedIndexPowers (C : ℕ) :
    spinSpan A d.basis H ≤ spinSpan A d.basis (boundedIndexPowers A d C) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨g,rfl⟩
  let T := boundedIndexPowers A d C
  have mem : integralCast p (ρ g.val ^ C.factorial) ∈ deepAlgebra ρ T := by
    rw [← map_pow]
    exact Algebra.subset_adjoin (Set.mem_range_self (f := restrictedQ ρ T)
      ⟨g.val ^ C.factorial,Subgroup.subset_closure ⟨g,rfl⟩⟩)
  have e := principal_recover_into A d (deepAlgebra ρ T) g _ (Nat.factorial_ne_zero C) mem
  change matrixAction d.basis (action A) g.val ∈ spinSpan A d.basis T
  rw [← action_span,← scalar_extension]
  exact e

/-- Uniformly in the proposed lattice, deep marked conjugates over a
field of bounded degree already determine the entire saturated
principal lattice to any previously fixed precision. -/
theorem bounded_marked_depth_captures_saturation (C k : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ (V : Submodule K (Four K)) (J : Subgroup Galois),
      0 < J.index → J.index ≤ C →
      (∀ g ∈ J, ∃ X : Four O, integralCast p X ∈ V ∧
        matrixPoints A d.basis n X = snapshot A d.basis n g) →
      S ≤ (V.restrictScalars O).comap (integralCast p).toLinearMap ⊔
        matrixDepthLattice (p := p) k := by
  classical
  let P := boundedIndexPowers A d C
  let b := Module.finBasis O S
  have capture (i : Fin (Module.finrank O S)) :
      ∃ m : ℕ, matrixPoints A d.basis k (b i) ∈ orbitKernel A d.basis P (m+k) := by
    have mem : integralCast p (b i) ∈ spinSpan A d.basis H := by
      rw [← action_span]
      exact (b i).property
    obtain ⟨m,hm⟩ := hits_of_mem A d.basis P (b i)
      (principal_span_le_boundedIndexPowers A d C mem)
    exact ⟨m,hm k⟩
  choose m hm using capture
  refine ⟨Finset.univ.sup (fun i => m i+k) + k,fun n hn V J pos cap marked => ?_⟩
  let U := (V.restrictScalars O).comap (integralCast p).toLinearMap
  have tower : orbitKernel A d.basis P n ≤ U.toAddSubgroup.map (pointsHom A d.basis n) := by
    rw [orbitKernel,AddSubgroup.closure_le]
    rintro _ ⟨g,rfl⟩
    obtain ⟨X,hX,eq⟩ := marked g.val (boundedIndexPowers_le A d C J pos cap g.property)
    exact ⟨X,hX,eq⟩
  have each (i : Fin (Module.finrank O S)) :
      (b i : Four O) ∈ U ⊔ matrixDepthLattice (p := p) k := by
    have eachBound : m i+k ≤ Finset.univ.sup (fun i => m i+k) :=
      Finset.le_sup (f := fun i => m i+k) (Finset.mem_univ i)
    have bound : m i+k ≤ n := by omega
    have le : k ≤ n := by omega
    have idx : n-k+k = n := Nat.sub_add_cancel le
    have hit : matrixPoints A d.basis n ((p : O)^(n-k) • (b i : Four O)) ∈
        orbitKernel A d.basis P n := by
      have sh := shift_points A d.basis (b i : Four O) k (n-k)
      rw [idx] at sh
      rw [sh]
      exact kernel_mono A d.basis P bound (hm i)
    obtain ⟨X,hX,eq⟩ := tower hit
    obtain ⟨Z,e⟩ := matrix_congruence A d.basis eq
    let Y : Four O := (b i : Four O)+(p : O)^k • Z
    have divide : (p : O)^(n-k) • Y = X := by
      dsimp [Y]
      rw [smul_add,smul_smul,← pow_add,idx,← e]
    have mem : Y ∈ U := by
      change integralCast p Y ∈ V
      have scale : (p : K)^(n-k) • integralCast p Y ∈ V := by
        have h : integralCast p ((p : O)^(n-k) • Y) ∈ V := divide.symm ▸ hX
        rwa [map_smul,← IsScalarTower.algebraMap_smul K ((p : O)^(n-k)),map_pow,map_natCast] at h
      have nz : (p : K)^(n-k) ≠ 0 :=
        pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
      simpa only [inv_smul_smul₀ nz] using V.smul_mem (((p : K)^(n-k))⁻¹) scale
    refine Submodule.mem_sup.mpr ⟨Y,mem,(p : O)^k • (-Z),⟨-Z,rfl⟩,?_⟩
    dsimp [Y]
    rw [smul_neg]
    abel
  have incl : (⊤ : Submodule O S) ≤ (U ⊔ matrixDepthLattice (p := p) k).comap (S).subtype := by
    rw [← b.span_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact each i
  intro X hX
  exact incl (show (⟨X,hX⟩ : S) ∈ (⊤ : Submodule O S) by trivial)

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
