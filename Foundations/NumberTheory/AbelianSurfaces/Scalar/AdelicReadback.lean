/- Ravel Project, various models
Tate readings on Dan Rust's common-matrix extension. At a prime of the
determinant, all row characters at level n*k detect depth k. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.IntegralCoercion
import Foundations.Substitutions.AdelicSadic.InternalAction
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open PisotSpec PisotSpec.AdelicSadic Betti CategoryTheory AlgebraicGeometry Matrix
open scoped CategoryTheory.MonObj
noncomputable section
variable {n p : ℕ} [Fact p.Prime]
local notation "V" => Fin n → ℤ
local notation "O" => ℤ_[p]

theorem adjugate_order {G : Type*} [AddCommGroup G] (M : Matrix (Fin n) (Fin n) ℤ)
    (hn : n ≠ 0) (k : ℕ) (y : G)
    (h : ∀ b : Fin n, ∀ v : V, ((M.adjugate ^ (n*k) *ᵥ v) b) • y = 0) :
    M.det ^ ((n-1)*k) • y = 0 := by
  let q : ℤ := addOrderOf y
  have all (i j : Fin n) : q ∣ (M.adjugate ^ (n*k)) i j := by
    apply addOrderOf_dvd_iff_zsmul_eq_zero.mpr
    simpa [Matrix.mulVec_single] using h i (Pi.single j 1)
  choose b hb using all
  let B : Matrix (Fin n) (Fin n) ℤ := Matrix.of b
  have eq : M.adjugate ^ (n*k) = q • B := by
    ext i j
    exact hb i j
  apply addOrderOf_dvd_iff_zsmul_eq_zero.mp
  apply (IsIntegrallyClosed.pow_dvd_pow_iff hn).mp
  have e := congrArg Matrix.det eq
  rw [det_pow,det_adjugate,det_smul,Fintype.card_fin,← pow_mul,
    show (n-1)*(n*k) = (n-1)*k*n by ring,pow_mul] at e
  exact ⟨B.det,e⟩

variable (A : Variety) [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
  (d : FirstLevel A p) (x : Index → Integral A p) (σ : Subst n)
local notation "Q" => projectOrbit A d.basis (principalFrame A d.basis)
local notation "Y" => orbitQuotient A d.basis (principalFrame A d.basis)

def residuePhase (b : Fin n) (s : ℕ) (c : O) (h : (σ.mat.det : O)*c = (p:O)^s)
    (m l : ℕ) : Residue σ.mat l →+ (Y) m :=
  QuotientAddGroup.lift (level σ.mat l).toAddSubgroup
    (positionPhase A d x σ b s c m 0 l) (by
      intro v hv
      obtain ⟨u,rfl⟩ := (mem_level σ.mat l v).mp hv
      rw [AddMonoidHom.mem_ker,phase_iter A d x σ b s c h]
      have z : strand A x 0 = 0 := funext fun i => (x i).property.1
      rw [z,map_zero,smul_zero])

theorem digit_many (s : ℕ) (c : O) (h : (σ.mat.det : O)*c = (p:O)^s)
    (m k j : ℕ) :
    σ.mat.det^j • liftedDigit A d x s c m 0 (k+j) = liftedDigit A d x s c m 0 k := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ,mul_smul,← Nat.add_assoc,digit_step A d x σ s c h,ih]

theorem recover_digit (r : ℤ) (s : ℕ) (c : O) (h : (r:O)*c = (p:O)^s)
    (m k : ℕ) :
    r^k • liftedDigit A d x (s+1) c m 0 k = (Q) m (strand A x k) := by
  rw [liftedDigit,← map_zsmul]
  congr 1
  funext i
  change r^k • (c^k • x i : Integral A p).val (0+(s+1)*k) = (x i).val k
  rw [← eval_integer,Int.cast_pow,← mul_smul,← mul_pow,h,← pow_mul,← Nat.cast_pow,
    Tate.eval_nat,zero_add,Nat.add_mul,one_mul,add_comm (s*k),Tate.drop]

theorem adelic_tate_detection (hn : 0 < n) (det : σ.mat.det ≠ 0)
    (bad : (p : ℤ) ∣ σ.mat.det) :
    ∃ (s : ℕ) (c : O) (h : (σ.mat.det : O)*c = (p:O)^s),
      ∀ (x : Index → Integral A p) (m k : ℕ), (Q) m (strand A x k) ≠ 0 →
      ∃ (b : Fin n) (z : PisotSpec.AdelicSadic.Internal σ.mat),
        residuePhase A d x σ b s c h m (n*k) (read σ.mat (n*k) z) ≠ 0 := by
  obtain ⟨r,hr⟩ := bad
  obtain ⟨s,c,hc⟩ := clear_multiplier (p:=p) r (right_ne_zero_of_mul (hr ▸ det : (p:ℤ)*r ≠ 0))
  have h : (σ.mat.det : O)*c = (p:O)^(s+1) := by
    rw [hr,Int.cast_mul,Int.cast_natCast,mul_assoc,hc,pow_succ']
  refine ⟨s+1,c,h,fun x m k live => ?_⟩
  by_contra! vanish
  have z := adjugate_order σ.mat hn.ne' k (liftedDigit A d x (s+1) c m 0 (n*k))
    (fun b v => vanish b (diagonal σ.mat v))
  have e := digit_many A d x σ (s+1) c h m k ((n-1)*k)
  rw [show k+(n-1)*k = n*k by rw [add_comm,← Nat.succ_mul,show (n-1).succ = n by omega], z] at e
  apply live
  rw [← recover_digit A d x r s c hc,e.symm,smul_zero]

/-- A *single* class of a single matrix residue group, independent of
the isogeny stage. No growth of the reading precision with that stage. -/
theorem persistent_residue (hn : 0 < n) (det : σ.mat.det ≠ 0)
    (bad : (p : ℤ) ∣ σ.mat.det) (fail : ¬ uniformFrames A d.basis) :
    ∃ (u : Index → Integral A p) (s : ℕ) (c : O) (h : (σ.mat.det : O)*c = (p:O)^s)
      (b : Fin n) (z : AdelicSadic.Internal σ.mat), ∀ m,
      residuePhase A d u σ b s c h m n (read σ.mat n z) ≠ 0 := by
  classical
  obtain ⟨u,hu⟩ := strand_order A d fail
  obtain ⟨s,c,h,detect⟩ := adelic_tate_detection A d σ hn det bad
  have fin : Finite (Residue σ.mat n) := Nat.finite_of_card_ne_zero
    ((residue_card σ.mat det n).symm ▸ pow_ne_zero n (Int.natAbs_ne_zero.mpr det))
  let : Fintype (Residue σ.mat n) := Fintype.ofFinite _
  let I := Fin n × Residue σ.mat n
  have existsLive (m : ℕ) : ∃ i : I, residuePhase A d u σ i.1 s c h m n i.2 ≠ 0 := by
    have live : (Q) m (strand A u 1) ≠ 0 := by
      intro e
      have a := hu m 0
      rw [e,addOrderOf_zero,pow_one] at a
      exact (Fact.out : p.Prime).ne_one a.symm
    obtain ⟨b,z,hz⟩ := detect u m 1 live
    rw [mul_one] at hz
    exact ⟨(b,read σ.mat n z),hz⟩
  refine ⟨u,s,c,h,?_⟩
  by_contra! lost
  have dies (i : I) : ∃ m, residuePhase A d u σ i.1 s c h m n i.2 = 0 := by
    obtain ⟨z,hz⟩ := read_onto σ.mat n i.2
    simpa only [hz] using lost i.1 z
  choose time diesAt using dies
  obtain ⟨⟨b,v⟩,live⟩ := existsLive (Finset.univ.sup time)
  apply live
  have zero := diesAt (b,v)
  have le := Finset.le_sup (f:=time) (Finset.mem_univ (b,v))
  obtain ⟨w,rfl⟩ := (level σ.mat n).mkQ_surjective v
  let y := ((σ.mat.adjugate^n *ᵥ w) b) • strand A (fun i => c^n • u i) (0+s*n)
  have step (m : ℕ) : residuePhase A d u σ b s c h m n ((level σ.mat n).mkQ w) =
      (Q) m y := (map_zsmul ((Q) m) _ _).symm
  rw [step]
  apply (project_zero A d.basis _ _ _).mpr
  apply kernel_mono A d.basis _ le
  apply (project_zero A d.basis _ _ _).mp
  exact (step _).symm.trans zero

local notation "K" => AdelicSadic.Internal σ.mat
local notation "R" => residuePhase A d x σ

/-- Intertwining on the completed matrix lattice, including non-diagonal points. -/
theorem residue_transport (b : Fin n) (s : ℕ) (c : O) (h : (σ.mat.det : O)*c = (p:O)^s)
    (m l j : ℕ) (z : K) :
    (R) b s c h m (l+j) (read σ.mat (l+j) (act σ.mat j z)) =
      (R) b s c h m l (read σ.mat l z) := by
  rw [read_act,← reduce_read σ.mat z (Nat.le_add_right l j)]
  obtain ⟨v,hv⟩ := (level σ.mat (l+j)).mkQ_surjective (read σ.mat (l+j) z)
  rw [← hv]
  change positionPhase A d x σ b s c m 0 (l+j) (σ.mat^j *ᵥ v) =
    positionPhase A d x σ b s c m 0 l v
  clear hv
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ',← mulVec_mulVec,← Nat.add_assoc,phase_step A d x σ b s c h,ih]

theorem finite_read_absorbed (hit : uniformFrames A d.basis) :
    ∃ B : ℕ, ∀ (u : Index → Integral A p) (s : ℕ) (c : O)
      (h : (σ.mat.det : O)*c = (p:O)^s) (b : Fin n) (l m : ℕ),
      B+s*l ≤ m → residuePhase A d u σ b s c h m l = 0 := by
  obtain ⟨B,bound⟩ := bounded_delay A d hit
  refine ⟨B,fun u s c h b l m le => ?_⟩
  have z := bound (s*l) m le _ (strand_kill A (fun i => c^l • u i) (s*l))
  rw [AddMonoidHom.mem_ker.symm,exact_kernel] at z
  have kill : liftedDigit A d u s c m 0 l = 0 := by
    rw [liftedDigit,zero_add,project_zero]
    exact z
  ext v
  obtain ⟨w,rfl⟩ := (level σ.mat l).mkQ_surjective v
  change ((σ.mat.adjugate^l *ᵥ w) b) • liftedDigit A d u s c m 0 l = 0
  rw [kill,smul_zero]

/-- Failure of geometric absorption is equivalent to a fixed residue
whose transported readings stay live for every refinement and orbit stage. -/
theorem adelic_persistence_iff (hn : 0 < n) (det : σ.mat.det ≠ 0)
    (bad : (p : ℤ) ∣ σ.mat.det) :
    ¬ uniformFrames A d.basis ↔
    ∃ (u : Index → Integral A p) (s : ℕ) (c : O) (h : (σ.mat.det : O)*c = (p:O)^s)
      (b : Fin n) (z : K), ∀ m j : ℕ,
      residuePhase A d u σ b s c h m (n+j) (read σ.mat (n+j) (act σ.mat j z)) ≠ 0 := by
  constructor
  · intro fail
    obtain ⟨u,s,c,h,b,z,live⟩ := persistent_residue A d σ hn det bad fail
    refine ⟨u,s,c,h,b,z,fun m j => ?_⟩
    rw [residue_transport]
    exact live m
  · rintro ⟨u,s,c,h,b,z,live⟩ hit
    obtain ⟨B,hB⟩ := finite_read_absorbed A d σ hit
    apply live (B+s*(n+0)) 0
    rw [hB u s c h b _ _ le_rfl]
    rfl
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
