/- Ravel Project, various models
A fixed finite set of placements suffices at every Tate precision.
One row of one coincident pair decodes the entire depth-k reading. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.PrefixGrowth
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open PisotSpec PisotSpec.AdelicSadic PisotSpec.Subst PisotSpec.NonunitReturnSeparation
open PisotSpec.ResetBranching PisotSpec.ExposedPairExclusion PisotSpec.OrderedResidueSupport
open Matrix Betti CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
noncomputable section
variable {n p : ℕ} [Fact p.Prime] (F : AdelicSadic.Family n) (a : F.ι) (i : Fin n)
local notation "V" => Fin n → ℤ

include a in
theorem short_generators (hn : 2 ≤ n) :
    ∃ S : Finset (V), S.Nonempty ∧
      (∀ v ∈ S, 0 ≤ observedLength F.ell v ∧ observedLength F.ell v < F.ell i) ∧
      ∀ j : Fin n, ∃ u ∈ S, ∃ v ∈ S, ∃ t : ℤ, (Pi.single j 1 : V) = u + t • v := by
  classical
  obtain ⟨v,_,pos,lt⟩ := place_residue F a hn 0 0 i
  let r := observedLength F.ell v
  let t (j : Fin n) := ⌊F.ell j / r⌋
  let u (j : Fin n) : V := Pi.single j 1 - t j • v
  refine ⟨insert v (Finset.univ.image u),Finset.insert_nonempty _ _,?_,fun j =>
    ⟨u j,Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _)),
      v,Finset.mem_insert_self _ _,t j,by simp [u]⟩⟩
  intro w hw
  rcases Finset.mem_insert.mp hw with rfl|mem
  · exact ⟨pos.le,lt⟩
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp mem
  have le : (t j : ℝ) * r ≤ F.ell j := (le_div_iff₀ pos).mp (Int.floor_le _)
  have gt : F.ell j < ((t j : ℝ)+1)*r := (div_lt_iff₀ pos).mp (Int.lt_floor_add_one _)
  let f : (V) →+ ℝ := {
    toFun := observedLength F.ell
    map_zero' := by simp [observedLength]
    map_add' := length_add F.ell }
  have e : observedLength F.ell (t j • v) = (t j : ℝ)*r := by
    change f (t j • v) = _
    rw [map_zsmul,zsmul_eq_mul]; rfl
  unfold u
  rw [length_sub,length_single,e]
  change r < F.ell i at lt
  constructor <;> linarith

theorem least_prime_gcd {I : Type} [Finite I] [Nonempty I] (x : I → ℤ) (L : ℕ) :
    ∃ j : I, ∀ i, (Int.gcd (x j) (↑(p^L : ℕ)) : ℤ) ∣ x i := by
  classical
  let := Fintype.ofFinite I
  let g := fun i => Int.gcd (x i) (↑(p^L : ℕ))
  obtain ⟨j,_,hj⟩ := Finset.exists_min_image Finset.univ g Finset.univ_nonempty
  have pow (i : I) : ∃ k ≤ L, g i = p^k :=
    (Nat.dvd_prime_pow (Fact.out : p.Prime)).mp
      (Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right (x i) (↑(p^L : ℕ))))
  refine ⟨j,fun i => dvd_trans (Int.natCast_dvd_natCast.mpr (show g j ∣ g i from ?_))
    (Int.gcd_dvd_left _ _)⟩
  obtain ⟨u,_,e⟩ := pow j
  obtain ⟨v,_,f⟩ := pow i
  have le := hj i (Finset.mem_univ _)
  rw [e,f] at le ⊢
  exact pow_dvd_pow p ((Nat.pow_le_pow_iff_right (Fact.out : p.Prime).one_lt).mp le)

theorem one_entry_complete (M : Matrix (Fin n) (Fin n) ℤ) (hn : 0 < n)
    (S : Finset (V)) (ne : S.Nonempty)
    (gen : ∀ j : Fin n, ∃ u ∈ S, ∃ v ∈ S, ∃ t : ℤ, (Pi.single j 1 : V) = u + t • v)
    (k L : ℕ) :
    ∃ b : Fin n, ∃ v ∈ S, ∃ B C : ℤ,
      M.det^((n-1)*k) = B * ((M.adjugate^(n*k) *ᵥ v) b) + C * (↑(p^L : ℕ)) ∧
      ∀ z : V, ∃ u w : ℤ, ((M.adjugate^(n*k) *ᵥ z) b) =
        u * ((M.adjugate^(n*k) *ᵥ v) b) + w * (↑(p^L : ℕ)) := by
  classical
  let : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  let : Nonempty ↥S := ne.to_subtype
  let T := M.adjugate^(n*k)
  let x (j : Fin n × ↥S) := (T *ᵥ j.2.val) j.1
  obtain ⟨j,hj⟩ := least_prime_gcd (p:=p) x L
  let g := Int.gcd (x j) (↑(p^L : ℕ))
  have each (b t : Fin n) : (g : ℤ) ∣ T b t := by
    obtain ⟨u,hu,v,hv,h,e⟩ := gen t
    have d : (g : ℤ) ∣ (T *ᵥ Pi.single t 1) b := by
      rw [e,mulVec_add,mulVec_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      exact dvd_add (hj (b,⟨u,hu⟩)) (dvd_mul_of_dvd_right (hj (b,⟨v,hv⟩)) h)
    simpa [mulVec_single] using d
  have ann := adjugate_order M hn.ne' k (1 : ZMod g) (by
    intro b v
    rw [zsmul_eq_mul,mul_one,ZMod.intCast_zmod_eq_zero_iff_dvd]
    change (g : ℤ) ∣ ∑ t, T b t * v t
    exact Finset.dvd_sum fun t _ => dvd_mul_of_dvd_left (each b t) (v t))
  rw [zsmul_eq_mul,mul_one,ZMod.intCast_zmod_eq_zero_iff_dvd] at ann
  obtain ⟨w,hw⟩ := ann
  refine ⟨j.1,j.2.val,j.2.property,Int.gcdA (x j) (↑(p^L : ℕ))*w,
    Int.gcdB (x j) (↑(p^L : ℕ))*w,?_⟩
  constructor
  · rw [hw,show (g : ℤ) = _ from Int.gcd_eq_gcd_ab (x j) (↑(p^L : ℕ))]
    change _ = _ * x j + _
    ring
  intro z
  have dv : (g : ℤ) ∣ (T *ᵥ z) j.1 := by
    change (g : ℤ) ∣ ∑ t, T j.1 t * z t
    exact Finset.dvd_sum fun t _ => dvd_mul_of_dvd_left (each j.1 t) (z t)
  obtain ⟨d,hd⟩ := dv
  refine ⟨Int.gcdA (x j) (↑(p^L : ℕ))*d,Int.gcdB (x j) (↑(p^L : ℕ))*d,?_⟩
  change (T *ᵥ z) j.1 = _ * x j + _
  rw [hd,show (g : ℤ) = _ from Int.gcd_eq_gcd_ab (x j) (↑(p^L : ℕ))]
  ring

theorem one_entry_decoder (M : Matrix (Fin n) (Fin n) ℤ) (hn : 0 < n)
    (S : Finset (V)) (ne : S.Nonempty)
    (gen : ∀ j : Fin n, ∃ u ∈ S, ∃ v ∈ S, ∃ t : ℤ, (Pi.single j 1 : V) = u + t • v)
    (k L : ℕ) :
    ∃ b : Fin n, ∃ v ∈ S, ∃ B C : ℤ,
      M.det^((n-1)*k) = B * ((M.adjugate^(n*k) *ᵥ v) b) + C * (↑(p^L : ℕ)) := by
  obtain ⟨b,v,hv,B,C,h,_⟩ := one_entry_complete (p:=p) M hn S ne gen k L
  exact ⟨b,v,hv,B,C,h⟩

local notation "O" => ℤ_[p]
variable (A : Variety) [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
  (d : FirstLevel A p)
local notation "Q" => projectOrbit A d.basis (principalFrame A d.basis)
local notation "U" => Index → Integral A p

theorem decode_scalar (σ : Subst n) (r : ℤ) (s : ℕ) (c : O)
    (hr : σ.mat.det = (p:ℤ)*r) (hc : (r:O)*c = (p:O)^s) (hn : 0 < n)
    (k : ℕ) (b : Fin n) (v : V) (B C : ℤ)
    (bez : σ.mat.det^((n-1)*k) =
      B * ((σ.mat.adjugate^(n*k) *ᵥ v) b) + C * (↑(p^((s+1)*(n*k)) : ℕ)))
    (m : ℕ) (u : U) :
    (r^k*B) • positionPhase A d u σ b (s+1) c m 0 (n*k) v = (Q) m (strand A u k) := by
  have h : (σ.mat.det : O)*c = (p:O)^(s+1) := by
    rw [hr,Int.cast_mul,Int.cast_natCast,mul_assoc,hc,pow_succ']
  let y := liftedDigit A d u (s+1) c m 0 (n*k)
  have kill : (↑(p^((s+1)*(n*k)) : ℕ) : ℤ) • y = 0 := by
    unfold y; rw [natCast_zsmul,liftedDigit,zero_add,← map_nsmul,strand_kill,map_zero]
  have e := digit_many A d u σ (s+1) c h m k ((n-1)*k)
  rw [show k+(n-1)*k = n*k by rw [add_comm,← Nat.succ_mul,show (n-1).succ = n by omega],
    bez,add_smul (_ : ℤ) (_ : ℤ) y,mul_smul C,kill,smul_zero,add_zero,mul_smul] at e
  rw [mul_smul,← recover_digit A d u r s c hc,e.symm]
  rfl

include a in
theorem fixed_matches (hn : 2 ≤ n) :
    ∃ (S : Finset (V)) (N : ℕ), S.Nonempty ∧
      (∀ j : Fin n, ∃ u ∈ S, ∃ v ∈ S, ∃ t : ℤ, (Pi.single j 1 : V) = u + t • v) ∧
      ∀ w : List F.ι, N ≤ w.length → ∀ v ∈ S,
        let W := (F.block w).img i
        ∃ pair : matchingIndices W,
          cut W pair.val.1.val - cut W pair.val.2.val = F.mat^w.length *ᵥ v := by
  obtain ⟨S,ne,small,gen⟩ := short_generators F a i hn
  obtain ⟨N,hit⟩ := F.uniform_coincidence hn S
  refine ⟨S,N,ne,gen,fun w hw v hv => ?_⟩
  have ov : IsOverlap F.ell (i,i,observedLength F.ell v) :=
    ⟨(small v hv).2,(neg_neg_of_pos ((F.lengths a).1 i)).trans_le (small v hv).1⟩
  obtain ⟨_,⟨j,k,hj,hk,rfl,_⟩,eq,zero⟩ := hit w hw i i v hv ov
  intro W
  refine ⟨⟨(⟨j,hj⟩,⟨k,hk⟩),eq⟩,?_⟩
  change cut W j - cut W k = _
  apply sub_eq_zero.mp
  apply length_faithful F a
  have expand := length_pow (F.lengths a) w.length v
  rw [F.same_mat] at expand
  rw [length_sub,length_sub,expand,← pos_cut,← pos_cut]
  change F.beta^w.length * observedLength F.ell v + pos F.ell W k - pos F.ell W j = 0 at zero
  linarith

def placedPair (w : List F.ι) (pair : matchingIndices ((F.block w).img i)) : Prop :=
  let W := (F.block w).img i
  ∃ v : Fin n → ℤ, cut W pair.val.1.val - cut W pair.val.2.val = F.mat^w.length *ᵥ v

/-- The geometry and all decoder coefficients precede the surface.
In particular the coincidence threshold is independent of k and p. -/
theorem fixed_prefix_decoder (hn : 2 ≤ n) :
    ∃ N : ℕ, ∀ (p : ℕ) [Fact p.Prime], (p : ℤ) ∣ F.mat.det →
    ∃ (s : ℕ) (c : ℤ_[p]), (F.mat.det : ℤ_[p])*c = (p:ℤ_[p])^s ∧ ∀ k : ℕ, ∃ (b : Fin n) (D : ℤ),
    ∀ w : List F.ι, N ≤ w.length →
    ∃ pair : matchingIndices ((F.block w).img i),
    placedPair F i w pair ∧
    ∀ (A : Variety) [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
      (d : FirstLevel A p) (m : ℕ) (u : Index → Integral A p),
      D • prefixTable F a i A d s c m k w u b pair =
        projectOrbit A d.basis (principalFrame A d.basis) m (strand A u k) := by
  obtain ⟨S,N,ne,gen,matches'⟩ := fixed_matches F a i hn
  refine ⟨N,?_⟩
  intro p hp bad
  obtain ⟨r,hr⟩ := bad
  have nz : r ≠ 0 := fun e => F.nonsingular (by rw [hr,e,mul_zero])
  obtain ⟨s,c,hc⟩ := clear_multiplier (p:=p) r nz
  have hr' : (F.subst a).mat.det = (p:ℤ)*r := by rw [F.same_mat,hr]
  have h : ((F.subst a).mat.det : ℤ_[p])*c = (p:ℤ_[p])^(s+1) := by
    rw [hr',Int.cast_mul,Int.cast_natCast,mul_assoc,hc,pow_succ']
  refine ⟨s+1,c,by rw [F.same_mat] at h; exact h,fun k => ?_⟩
  obtain ⟨b,v,hv,B,C,bez⟩ := one_entry_decoder (p:=p) (F.subst a).mat (by omega)
    S ne gen k ((s+1)*(n*k))
  refine ⟨b,r^k*B,fun w hw => ?_⟩
  obtain ⟨pair,e⟩ := matches' w hw v hv
  refine ⟨pair,⟨v,e⟩,?_⟩
  intro A _ _ _ d m u
  have shift := residue_transport A d u (F.subst a) b (s+1) c h m (n*k) w.length
    (diagonal (F.subst a).mat v)
  rw [act_diag,read_diag,read_diag] at shift
  unfold prefixTable
  dsimp only
  rw [e,← F.same_mat a]
  exact (congrArg (fun y => (r^k*B) • y) shift).trans
    (decode_scalar A d (F.subst a) r s c hr' hc (by omega) k b v B C bez m u)
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
