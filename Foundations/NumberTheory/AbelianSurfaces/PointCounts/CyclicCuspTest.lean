import Foundations.NumberTheory.AbelianSurfaces.PointCounts.CyclicShear

namespace Foundations.NumberTheory.AbelianSurfaces.CyclicCut
open LocalHecke Matrix PointCounts.GlobalGLn PointCounts.GLOrbitTransport
open PointCounts.GlobalGLn.Challenge ATG ATG.Phase Scalar.Places Scalar.Betti Scalar.Betti.Central
open NumberField RamanujanBound.Statement Rat.HeightOneSpectrum Filter Topology
open scoped Classical NumberField.AdeleRing
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
variable {n : ℕ} {S : Finset LocalHecke.Prime}
local notation "Rows" => HeckeConstraint n S
local notation "G" => GL (Fin n) 𝔸[ℚ]
local notation "P" => LocalHecke.Prime
local notation "Params" => Fin n → Fin n → 𝔸[ℚ]

open Scalar.Cusp
local notation "Af" => 𝔸ᶠ[ℚ]
local notation "Ad" => 𝔸[ℚ]

theorem small_integer (V : Set Af) (hv : V ∈ 𝓝 0) :
    ∃ m : ℕ, 0 < m ∧ (m : Af) ∈ V := by
  let f : ℕ → Af := fun i => i
  have hf (i : ℕ) : f i ∈ intSubring ℚ := by
    intro p
    change (i : LocalField p) ∈ LocalInt p
    simp
  obtain ⟨y,_,hy⟩ := (intSubring_isCompact ℚ).exists_mapClusterPt (f:=atTop) (u:=f)
    (le_principal_iff.mpr (Filter.mem_map.mpr (Eventually.of_forall hf)))
  have event : {z : Af × Af | z.1-z.2 ∈ V} ∈ 𝓝 (y,y) := by
    apply (continuous_fst.sub continuous_snd).continuousAt.preimage_mem_nhds
    change V ∈ 𝓝 (y-y)
    rwa [sub_self]
  rw [nhds_prod_eq] at event
  obtain ⟨U,hU,W,hW,sub⟩ := mem_prod_iff.mp event
  obtain ⟨i,hi⟩ := (mapClusterPt_iff_frequently.mp hy W hW).exists
  obtain ⟨j,hj,lo⟩ := ((mapClusterPt_iff_frequently.mp hy U hU).and_eventually
    (eventually_gt_atTop i)).exists
  exact ⟨j-i,Nat.sub_pos_of_lt lo,by
    rw [Nat.cast_sub lo.le]
    exact sub (show (f j,f i) ∈ U ×ˢ W from ⟨hj,hi⟩)⟩

theorem tube_zero {R : Type} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
    {B V : Set R} (c : IsCompact B) (hv : V ∈ 𝓝 0) :
    ∃ U ∈ 𝓝 (0:R), ∀ a ∈ U, ∀ b ∈ B, a*b ∈ V := by
  let D := {z : R × R | z.1 * z.2 ∈ interior V}
  have op : IsOpen D := isOpen_interior.preimage (continuous_fst.mul continuous_snd)
  have sub : {(0:R)} ×ˢ B ⊆ D := by
    rintro ⟨a,b⟩ ⟨ha,_⟩
    change a*b ∈ interior V
    change a = 0 at ha
    rw [ha,zero_mul]
    exact mem_interior_iff_mem_nhds.mpr hv
  obtain ⟨U,T,hU,_,a,b,all⟩ := generalized_tube_lemma isCompact_singleton c op sub
  exact ⟨U,hU.mem_nhds (a rfl),fun x hx y hy =>
    interior_subset (all (show (x,y) ∈ U ×ˢ T from ⟨hx,b hy⟩))⟩

theorem finite_window (V : Set Af) (hv : V ∈ 𝓝 0) :
    ∃ m : ℕ, 0 < m ∧ ∀ b ∈ intSubring ℚ, (m:Af) * b ∈ V := by
  obtain ⟨U,hU,t⟩ := tube_zero (intSubring_isCompact ℚ) hv
  obtain ⟨m,h,hm⟩ := small_integer U hU
  exact ⟨m,h,t m hm⟩

def scaled (m : ℕ) (p : P) := (m:ℚ) / natGenerator p

theorem finite_part (m : ℕ) (p : P) (b : ↥(intSubring ℚ)) :
    let x := algebraMap ℚ (LocalField p) (scaled m p) * b.val p
    (natGenerator p : LocalField p) * x ∈ LocalInt p ∧
    ∃ d ∈ intSubring ℚ,
      algebraMap ℚ Af (scaled m p) * b.val - (adeleAt p x).2 = (m:Af)*d := by
  intro x
  let t := (natGenerator p : ℚ)⁻¹
  have eq : scaled m p = m*t := div_eq_mul_inv _ _
  have hpos : (natGenerator p : LocalField p) ≠ 0 :=
    fun e => WithZero.exp_ne_zero (gen_val p |>.symm.trans ((congrArg Valued.v e).trans (map_zero _)))
  refine ⟨?_,?_⟩
  · unfold x
    rw [eq,map_mul,map_natCast,← mul_assoc (natGenerator p : LocalField p),mul_left_comm (natGenerator p : LocalField p) (m : LocalField p)]
    unfold t
    rw [map_inv₀,map_natCast,mul_inv_cancel₀ hpos,mul_one]
    exact mul_mem (by simp) (b.property p)
  let d := algebraMap ℚ Af t * b.val -
    (adeleAt p (algebraMap ℚ (LocalField p) t * b.val p)).2
  have dp : d p = 0 := by
    change algebraMap ℚ (LocalField p) t * b.val p -
      (RestrictedProduct.single (fun w : P => LocalInt w) p (algebraMap ℚ (LocalField p) t * b.val p)) p = 0
    rw [RestrictedProduct.single_eq_same,sub_self]
  refine ⟨d,?_,?_⟩
  · intro q
    by_cases h : q = p
    · rw [h,dp]; exact zero_mem _
    change algebraMap ℚ (LocalField q) t * b.val q -
      (RestrictedProduct.single (fun w : P => LocalInt w) p (algebraMap ℚ (LocalField p) t * b.val p)) q ∈ _
    rw [RestrictedProduct.single_eq_of_ne _ _ h,sub_zero]
    apply mul_mem _ (b.property q)
    change Valued.v (algebraMap ℚ (LocalField q) t) ≤ 1
    unfold t
    rw [map_inv₀,map_natCast,map_inv₀,gen_else p q h,inv_one]
  apply Subtype.ext
  funext q
  by_cases h : q = p
  · subst q
    change x - (RestrictedProduct.single (fun w : P => LocalInt w) p x) p = (m : LocalField p) * d p
    rw [RestrictedProduct.single_eq_same,sub_self,dp,mul_zero]
  change algebraMap ℚ (LocalField q) (scaled m p) * b.val q -
    (RestrictedProduct.single (fun w : P => LocalInt w) p x) q = (m : LocalField q) *
      (algebraMap ℚ (LocalField q) t * b.val q -
        (RestrictedProduct.single (fun w : P => LocalInt w) p (algebraMap ℚ (LocalField p) t * b.val p)) q)
  rw [RestrictedProduct.single_eq_of_ne _ _ h,RestrictedProduct.single_eq_of_ne _ _ h,
    sub_zero,sub_zero,eq,map_mul,map_natCast,mul_assoc]


theorem sample_site (x : Ad) (V : Set Ad) (hv : V ∈ 𝓝 x) :
    ∃ N : ℕ, ∀ p : P, N < natGenerator p → ∃ (a : ℚ) (b : LocalField p),
      (natGenerator p : LocalField p)*b ∈ LocalInt p ∧
      algebraMap ℚ Ad a + adeleAt p b ∈ V := by
  have sub : {y : Ad | x - y ∈ V} ∈ 𝓝 (0:Ad) := by
    apply (continuous_const.sub continuous_id : Continuous (fun y : Ad => x-y)).continuousAt.preimage_mem_nhds
    change V ∈ 𝓝 (x - 0)
    rwa [sub_zero]
  let B : Set (InfiniteAdeleRing ℚ × Af) := {y : Ad | x - y ∈ V}
  have bsub : B ∈ 𝓝 ((0 : InfiniteAdeleRing ℚ),(0:Af)) := sub
  rw [nhds_prod_eq] at bsub
  obtain ⟨U,hU,W,hW,inside⟩ := mem_prod_iff.mp bsub
  obtain ⟨m,hm,small⟩ := finite_window W hW
  have hU' : ratInfRingEquiv.symm ⁻¹' U ∈ 𝓝 (0:ℝ) :=
    ratInfRingEquiv_symm_continuous.continuousAt.preimage_mem_nhds (by rwa [map_zero])
  obtain ⟨D,hD,ok⟩ := tube_zero (isCompact_Icc (a:=(0:ℝ)) (b:=1)) hU'
  obtain ⟨N,hN⟩ := eventually_atTop.1
    ((tendsto_const_div_atTop_nhds_zero_nat (m:ℝ)).eventually (eventually_mem_set.mpr hD))
  refine ⟨N,fun p hp => ?_⟩
  let c := scaled m p
  have nc : c ≠ 0 := div_ne_zero (Nat.cast_ne_zero.mpr hm.ne')
    (Nat.cast_ne_zero.mpr (prime_natGenerator p).ne_zero)
  obtain ⟨⟨a,b⟩,eq,_⟩ := ratAdele_decomp (ratDiag c⁻¹ * x)
  change ratDiag c⁻¹ * x = ratDiag a + boxVal b at eq
  have ex : x = ratDiag (c*a) + ratDiag c * boxVal b := by
    rw [map_mul,← mul_add,← eq,← mul_assoc,← map_mul,mul_inv_cancel₀ nc,map_one,one_mul]
  let z := algebraMap ℚ (LocalField p) c * b.2.val p
  obtain ⟨hz,d,hd,fin⟩ := finite_part m p b.2
  refine ⟨c*a,z,hz,?_⟩
  have real : (ratDiag c * boxVal b - adeleAt p z).1 ∈ U := by
    change algebraMap ℚ (InfiniteAdeleRing ℚ) c * ratInfRingEquiv.symm b.1.val - 0 ∈ U
    rw [sub_zero,← ratInfRingEquiv.symm_apply_apply (algebraMap ℚ (InfiniteAdeleRing ℚ) c),
      ratInfRingEquiv_algebraMap,← map_mul]
    have cast : (c : ℝ) = m / (natGenerator p : ℝ) := by simp [c,scaled]
    rw [cast]
    exact ok _ (hN _ hp.le) _ (Set.Ico_subset_Icc_self b.1.property)
  have finitePart : (ratDiag c * boxVal b - adeleAt p z).2 ∈ W := by
    change algebraMap ℚ Af (scaled m p) * b.2.val - (adeleAt p z).2 ∈ W
    rw [fin]
    exact small _ hd
  let d := ratDiag c * boxVal b - adeleAt p z
  have v := inside (show (d.1,d.2) ∈ U ×ˢ W from ⟨real,finitePart⟩)
  change x - (ratDiag c * boxVal b - adeleAt p z) ∈ V at v
  rw [ex,← sub_add,add_sub_cancel_right] at v
  exact v

theorem sample_params (x : Params) (V : Set (Params)) (hv : V ∈ 𝓝 x) :
    ∃ N : ℕ, ∀ p : P, N < natGenerator p →
      ∃ (a : Fin n → Fin n → ℚ) (b : Fin n → Fin n → LocalField p),
        (∀ i j, (natGenerator p : LocalField p) * b i j ∈ LocalInt p) ∧
        (fun i j => algebraMap ℚ Ad (a i j) + adeleAt p (b i j)) ∈ V := by
  rw [nhds_pi] at hv
  obtain ⟨I,_,U,hU,inside⟩ := Filter.mem_pi.mp hv
  have row (i : Fin n) : ∃ N : ℕ, ∀ p : P, N < natGenerator p →
      ∃ (a : Fin n → ℚ) (b : Fin n → LocalField p),
        (∀ j, (natGenerator p : LocalField p) * b j ∈ LocalInt p) ∧
        (fun j => algebraMap ℚ Ad (a j) + adeleAt p (b j)) ∈ U i := by
    have u := hU i
    rw [nhds_pi] at u
    obtain ⟨J,_,W,hW,sub⟩ := Filter.mem_pi.mp u
    choose N H using fun j => sample_site (x i j) (W j) (hW j)
    refine ⟨Finset.univ.sup N,fun p hp => ?_⟩
    choose a b E using fun j => H j p ((Finset.le_sup (Finset.mem_univ j)).trans_lt hp)
    exact ⟨a,b,fun j => (E j).1,sub (fun j _ => (E j).2)⟩
  choose M H using row
  refine ⟨Finset.univ.sup M,fun p hp => ?_⟩
  choose a b E using fun i => H i p ((Finset.le_sup (Finset.mem_univ i)).trans_lt hp)
  exact ⟨a,b,fun i => (E i).1,inside (fun i _ => (E i).2)⟩

#print axioms sample_params
end
end Foundations.NumberTheory.AbelianSurfaces.CyclicCut
