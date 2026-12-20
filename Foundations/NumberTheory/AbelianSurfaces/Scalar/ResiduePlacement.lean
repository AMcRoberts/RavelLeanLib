/- Ravel Project, various models
Every matrix cylinder admits a small positive lattice offset.
Uniformity over the finite quotient precedes the arithmetic data. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.AdelicReadback
import Foundations.Substitutions.AdelicSadic.Uniform
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open PisotSpec PisotSpec.AdelicSadic PisotSpec.Subst PisotSpec.NonunitReturnSeparation
open PisotSpec.ResetBranching PisotSpec.ExposedPairExclusion PisotSpec.OrderedResidueSupport
open Matrix Betti CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
noncomputable section
variable {n : ℕ} (F : AdelicSadic.Family n) (a : F.ι)
local notation "V" => Fin n → ℤ

theorem dense_integer_positions (hn : 2 ≤ n) (f : (V) →+ ℝ)
    (inj : Function.Injective f) : Dense (f.range : Set ℝ) := by
  rcases AddSubgroup.dense_or_cyclic f.range with h|⟨c,hc⟩
  · exact h
  rw [← AddSubgroup.zmultiples_eq_closure] at hc
  have repr (i : Fin n) : ∃ m : ℤ, m • c = f (Pi.single i 1) := by
    change f (Pi.single i 1) ∈ AddSubgroup.zmultiples c
    rw [← hc]
    exact ⟨_,rfl⟩
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨1,by omega⟩
  have ne : i ≠ j := by simp [i,j]
  obtain ⟨u,hu⟩ := repr i
  obtain ⟨v,hv⟩ := repr j
  have e : v • (Pi.single i 1 : V) = u • (Pi.single j 1 : V) := by
    apply inj
    rw [map_zsmul,map_zsmul,← hu,← hv,smul_comm]
  have z : v = 0 := by simpa [Pi.single_apply,ne] using congrFun e i
  have hj : (Pi.single j 1 : V) = 0 := inj (by rw [← hv,z,zero_smul,map_zero])
  simp at hj

include a in
theorem length_faithful {v : V} (e : observedLength F.ell v = 0) : v = 0 := by
  by_contra nz
  exact original_exclusion (sigma := F.subst a) (by rw [F.same_mat]; exact F.pisot)
    (by rw [F.same_mat]; exact F.nonsingular) (F.lengths a) ⟨v,nz,e⟩

include a in
theorem place_residue (hn : 2 ≤ n) (l : ℕ) (z : Residue F.mat l) (i : Fin n) :
    ∃ v : V, residue F.mat l v = z ∧ 0 < observedLength F.ell v ∧
      observedLength F.ell v < F.ell i := by
  let f : (V) →+ ℝ := {
    toFun := fun u => observedLength F.ell (F.mat^l *ᵥ u)
    map_zero' := by simp [observedLength]
    map_add' := by intro x y; rw [mulVec_add,length_add] }
  have inj : Function.Injective f := by
    intro x y e
    apply sub_eq_zero.mp
    apply Matrix.eq_zero_of_mulVec_eq_zero (M := F.mat^l)
      (by rw [det_pow]; exact pow_ne_zero _ F.nonsingular)
    apply length_faithful F a
    exact (map_sub f x y).trans (sub_eq_zero.mpr e)
  obtain ⟨u,rfl⟩ := (level F.mat l).mkQ_surjective z
  let r := observedLength F.ell u
  have lt : -r < F.ell i - r := by linarith [(F.lengths a).1 i]
  obtain ⟨t,⟨ht,ht'⟩,v,rfl⟩ := (dense_integer_positions hn f inj).inter_open_nonempty
    (Set.Ioo (-r) (F.ell i-r)) isOpen_Ioo (Set.nonempty_Ioo.mpr lt)
  refine ⟨u+F.mat^l *ᵥ v,?_,?_⟩
  · have h : residue F.mat l (F.mat^l *ᵥ v) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr ((mem_level F.mat l _).mpr ⟨v,rfl⟩)
    rw [map_add,h,add_zero]; rfl
  rw [length_add]
  change 0 < r + f v ∧ r + f v < F.ell i
  constructor <;> linarith

/- All cylinders at a fixed level, with the common coincidence time
chosen before any surface, torsion point, or directive word. -/
include a in
theorem cylinder_matches (hn : 2 ≤ n) (l : ℕ) (i : Fin n) :
    ∃ N : ℕ, ∀ z : Residue F.mat l, ∃ v : V, residue F.mat l v = z ∧
      0 < observedLength F.ell v ∧ observedLength F.ell v < F.ell i ∧
      ∀ w : List F.ι, N ≤ w.length →
        let W := (F.block w).img i
        ∃ j k : ℕ, ∃ hj : j < W.length, ∃ hk : k < W.length,
        W[j] = W[k] ∧ cut W j - cut W k = F.mat^w.length *ᵥ v := by
  classical
  have fin : Finite (Residue F.mat l) := Nat.finite_of_card_ne_zero
    ((residue_card F.mat F.nonsingular l).symm ▸ pow_ne_zero l (Int.natAbs_ne_zero.mpr F.nonsingular))
  let : Fintype (Residue F.mat l) := Fintype.ofFinite _
  choose v hv using fun z => place_residue F a hn l z i
  obtain ⟨N,hN⟩ := F.uniform_coincidence hn (Finset.univ.image v)
  refine ⟨N,fun z => ⟨v z,(hv z).1,(hv z).2.1,(hv z).2.2,fun w hw => ?_⟩⟩
  have ov : IsOverlap F.ell (i,i,observedLength F.ell (v z)) :=
    ⟨(hv z).2.2,(neg_neg_of_pos ((F.lengths a).1 i)).trans (hv z).2.1⟩
  obtain ⟨_,⟨j,k,hj,hk,rfl,_⟩,eq,zero⟩ := hN w hw i i (v z)
    (Finset.mem_image.mpr ⟨z,Finset.mem_univ z,rfl⟩) ov
  intro W
  refine ⟨j,k,hj,hk,eq,sub_eq_zero.mp (length_faithful F a ?_)⟩
  have expand := length_pow (F.lengths a) w.length (v z)
  rw [F.same_mat] at expand
  rw [length_sub,length_sub,expand,← pos_cut,← pos_cut]
  change F.beta^w.length * observedLength F.ell (v z) + pos F.ell W k - pos F.ell W j = 0 at zero
  linarith

variable {p : ℕ} [Fact p.Prime] (A : Variety) [GrpObj A] [IsProper A.hom]
  [GeometricallyIntegral A.hom] (d : FirstLevel A p)

/-- The same arithmetic distinction occurs as a prefix difference at
a coincidence in every sufficiently long common-matrix product. -/
theorem persistent_prefix_read (hn : 2 ≤ n) (bad : (p : ℤ) ∣ F.mat.det)
    (i : Fin n) :
    ∃ N : ℕ, ¬ uniformFrames A d.basis →
    ∃ (u : Index → Integral A p) (s : ℕ) (c : ℤ_[p])
      (_h : ((F.subst a).mat.det : ℤ_[p])*c = (p:ℤ_[p])^s)
      (b : Fin n) (v : V),
      0 < observedLength F.ell v ∧ observedLength F.ell v < F.ell i ∧
      ∀ w : List F.ι, N ≤ w.length →
        let W := (F.block w).img i
        ∃ j k : ℕ, ∃ hj : j < W.length, ∃ hk : k < W.length,
        W[j] = W[k] ∧ cut W j - cut W k = F.mat^w.length *ᵥ v ∧
        ∀ m : ℕ, positionPhase A d u (F.subst a) b s c m 0 (n+w.length)
          (cut W j - cut W k) ≠ 0 := by
  obtain ⟨N,place⟩ := cylinder_matches F a hn n i
  refine ⟨N,fun fail => ?_⟩
  obtain ⟨u,s,c,h,b,z,live⟩ := persistent_residue A d (F.subst a) (by omega)
    (by rw [F.same_mat]; exact F.nonsingular) (by rw [F.same_mat]; exact bad) fail
  have placed : ∃ v : V, residue (F.subst a).mat n v = read (F.subst a).mat n z ∧
      0 < observedLength F.ell v ∧ observedLength F.ell v < F.ell i ∧
      ∀ w : List F.ι, N ≤ w.length →
        let W := (F.block w).img i
        ∃ j k : ℕ, ∃ hj : j < W.length, ∃ hk : k < W.length,
        W[j] = W[k] ∧ cut W j - cut W k = F.mat^w.length *ᵥ v := by
    generalize read (F.subst a).mat n z = y
    revert y
    rw [F.same_mat]
    exact place
  obtain ⟨v,hv,lo,hi,matches'⟩ := placed
  refine ⟨u,s,c,h,b,v,lo,hi,fun w hw => ?_⟩
  obtain ⟨j,k,hj,hk,e,t⟩ := matches' w hw
  intro W
  refine ⟨j,k,hj,hk,e,t,fun m => ?_⟩
  have live' := live m
  rw [← hv,← read_diag,← residue_transport A d u (F.subst a) b s c h m n w.length,act_diag,
    read_diag] at live'
  dsimp only [W]
  rw [t,← F.same_mat a]
  exact live'
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
