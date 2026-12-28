import research.RefinedInteraction
import Foundations.Substitutions.Evolution.OracleCA

/-! The uneliminated shared energy, resolved by history, child and
occurrence number. One root coordinate is shared by all admissible
histories at a level. Different roots are orthogonal summands. -/
namespace Ravel.LevelCarrier.Geometry
open Matrix
open scoped Classical
noncomputable section

variable {D S K : Type*} [DecidableEq D] [DecidableEq S]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K] (G : Geometry D S K)
    (n : ℕ) (i : G.X [])

abbrev Occurrences (n : ℕ) (i : G.X []) :=
  Σ h : G.level n, Σ j : G.X h.val, Fin (G.path h.val i.val j.val)
local notation "Occ" => G.Occurrences n i
local notation "Idx" => Option Occ

def width (a : Occ) : K := G.m a.1.val a.2.1.val

theorem width_pos (a : Occ) : 0 < G.width n i a :=
  G.m_pos a.1.val _ a.2.1.property

def incoming (n : ℕ) (i : G.X []) : K := ∑ h ∈ G.level n, G.B h * G.m [] i.val

theorem sum_occurrences (f : G.Readings i.val) :
    (∑ a : Occ, f a.1.val a.2.1.val a.2.2) =
      ∑ h ∈ G.level n, ∑ j ∈ G.X h, ∑ a, f h j a := by
  simp only [Fintype.sum_sigma]
  rw [← Finset.sum_attach (G.level n) (fun h => ∑ j ∈ G.X h, ∑ a, f h j a)]
  refine Finset.sum_congr rfl fun h _ => ?_
  exact Finset.sum_attach (G.X h.val) (fun j => ∑ a, f h.val j a)

theorem width_sum :
    G.incoming n i - ∑ a : Occ, G.width n i a = G.capacity n i i := by
  rw [incoming,capacity,diagonal_apply_eq]
  rw [show (∑ a : Occ, G.width n i a) = _ from
    G.sum_occurrences n i (fun h j _ => G.m h j)]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [← Finset.sum_sub_distrib]
  rfl

def sharedH : Matrix Idx Idx K := fun a b =>
  match a,b with
  | none, none => G.incoming n i
  | some j, none => -G.width n i j
  | none, some j => -G.width n i j
  | some j, some k => if j = k then G.width n i j else 0

theorem shared_symm : (G.sharedH n i).transpose = G.sharedH n i := by
  ext a b
  rw [transpose_apply]
  cases a <;> cases b
  · rfl
  · rfl
  · rfl
  · rename_i j k
    by_cases h : j = k
    · subst k; rfl
    · simp only [sharedH,if_neg h,if_neg (Ne.symm h)]

theorem root_row (v : Idx → K) :
    (G.sharedH n i *ᵥ v) none =
    G.incoming n i * v none + ∑ a : Occ, -G.width n i a * v (some a) := by
  rw [mulVec,dotProduct,Fintype.sum_option]
  rfl

theorem occurrence_row (v : Idx → K) (a : Occ) :
    (G.sharedH n i *ᵥ v) (some a) =
      G.width n i a * (v (some a) - v none) := by
  rw [mulVec,dotProduct,Fintype.sum_option]
  simp only [sharedH,ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,if_true]
  rw [mul_sub,neg_mul,add_comm,sub_eq_add_neg]

def atLevel (x : K) (y : G.Readings i.val) : Idx → K
  | none => x
  | some a => y a.1.val a.2.1.val a.2.2

theorem shared_quadratic (v : Idx → K) :
    v ⬝ᵥ (G.sharedH n i *ᵥ v) = G.capacity n i i * (v none)^2 +
      ∑ a : Occ, G.width n i a * (v (some a) - v none)^2 := by
  rw [dotProduct,Fintype.sum_option,root_row,← width_sum]
  simp only [occurrence_row, mul_add,Finset.mul_sum,sub_mul,Finset.sum_mul]
  rw [add_assoc,← Finset.sum_add_distrib,sub_add_eq_add_sub,add_sub_assoc,← Finset.sum_sub_distrib]
  apply congrArg₂ (· + ·)
  · ring
  · exact Finset.sum_congr rfl fun _ _ => by ring

theorem energy_identity (x : K) (y : G.Readings i.val) :
    let v := G.atLevel n i x y
    v ⬝ᵥ (G.sharedH n i *ᵥ v) = G.levelEnergy n i.val x y := by
  intro v
  rw [shared_quadratic]
  simp only [v,atLevel,levelEnergy,split_response,Finset.sum_add_distrib,capacity,
    Matrix.diagonal_apply_eq,Finset.sum_mul,variation,width]
  exact congrArg (_ + ·) (G.sum_occurrences n i (fun h j a => G.m h j * (y h j a - x)^2))

theorem kernel_identity (v : Idx → K) :
    G.sharedH n i *ᵥ v = 0 ↔
      (∀ a : Occ, v (some a) = v none) ∧ G.capacity n i i * v none = 0 := by
  have root (same : ∀ a : Occ, v (some a) = v none) :
      (G.sharedH n i *ᵥ v) none = G.capacity n i i * v none := by
    rw [root_row,← width_sum,sub_mul,Finset.sum_mul]
    simp only [same,neg_mul,Finset.sum_neg_distrib,sub_eq_add_neg]
  constructor
  · intro eq
    have same (a : Occ) : v (some a) = v none := by
      have h := congrFun eq (some a)
      rw [occurrence_row,Pi.zero_apply] at h
      exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (G.width_pos n i a).ne')
    exact ⟨same,(root same).symm.trans (congrFun eq none)⟩
  · rintro ⟨same,zero⟩
    funext a
    cases a with
    | none => exact (root same).trans zero
    | some a => rw [occurrence_row,same,sub_self,mul_zero,Pi.zero_apply]


/-- The same commutator rule as for the packet velocity, here for any
diagonal observation on the complete level. -/
def current (x : Idx → K) :=
  G.sharedH n i * Matrix.diagonal x - Matrix.diagonal x * G.sharedH n i

def flux (x : Idx → K) (a : Occ) := G.width n i a * (x (some a) - x none)

def exchange {A : Type*} [CommRing A] (v : Occ → A) : Matrix Idx Idx A := fun a b =>
  match a,b with
  | none, some j => -v j
  | some j, none => v j
  | _,_ => 0

theorem current_eq (x : Idx → K) :
    G.current n i x = G.exchange n i (G.flux n i x) := by
  ext a b
  rw [current,Matrix.sub_apply,Matrix.mul_diagonal,Matrix.diagonal_mul]
  cases a <;> cases b
  · simp only [exchange,mul_comm (x none),sub_self]
  · simp only [sharedH,exchange,flux]; ring
  · simp only [sharedH,exchange,flux]; ring
  · rename_i a b
    by_cases eq : a = b
    · subst b; simp only [exchange,mul_comm (x _),sub_self]
    · simp only [sharedH,exchange,if_neg eq,zero_mul,mul_zero,sub_self]

theorem exchange_mul {A : Type*} [CommRing A] (u v : Occ → A) (a b : Idx) :
    (G.exchange n i u * G.exchange n i v) a b =
      match a,b with
      | none, none => -(∑ j, u j * v j)
      | some j, some k => -(u j * v k)
      | _,_ => 0 := by
  rw [Matrix.mul_apply,Fintype.sum_option]
  cases a <;> cases b <;> simp [exchange,neg_mul,mul_neg]

theorem current_trace (x : Idx → K) :
    ((G.current n i x).transpose * G.current n i x).trace =
       2 * ∑ a, (G.flux n i x a)^2 := by
  rw [current_eq]
  let v := G.flux n i x
  have neg : (G.exchange n i v).transpose = -G.exchange n i v := by
    ext a b
    cases a <;> cases b <;> simp [exchange]
  rw [neg,neg_mul,Matrix.trace_neg,Matrix.trace,Fintype.sum_option]
  simp only [Matrix.diag_apply,exchange_mul,Finset.sum_neg_distrib,neg_add,neg_neg,sq,two_mul]
  ring

theorem exchange_iff {A : Type*} [CommRing A] (u v : Occ → A) :
    Commute (G.exchange n i u) (G.exchange n i v) ↔
      ∀ a b, u a * v b = v a * u b := by
  constructor
  · intro eq a b
    have e := congrArg (fun M : Matrix Idx Idx A => M (some a) (some b)) eq.eq
    simp only [exchange_mul,neg_inj] at e
    exact e
  · intro h
    show _ * _ = _ * _
    ext a b
    rw [exchange_mul,exchange_mul]
    cases a <;> cases b
    · exact congrArg Neg.neg (Finset.sum_congr rfl fun j _ => h j j)
    · rfl
    · rfl
    · exact congrArg Neg.neg (h _ _)


theorem commute_iff (x y : Idx → K) :
    Commute (G.current n i x) (G.current n i y) ↔
      ∀ a b, G.flux n i x a * G.flux n i y b = G.flux n i y a * G.flux n i x b := by
  rw [current_eq,current_eq]
  exact G.exchange_iff n i _ _

theorem carry_singularity (extend : ∀ h, G.Adm h → (G.A h).Nonempty) :
    ((∀ d, (G.capacity d).det = 0) ↔
      ∃ r : G.X [], ∀ d, G.sharedH d r *ᵥ (fun _ => 1) = 0) ∧
    ((∃ r : G.X [], ∀ d, G.sharedH d r *ᵥ (fun _ => 1) = 0) ↔
      ∃ F, G.Closed F) := by
  have e : (∀ d, (G.capacity d).det = 0) ↔
      ∃ r : G.X [], ∀ d, G.sharedH d r *ᵥ (fun _ => 1) = 0 := by
    constructor
    · intro all
      obtain ⟨r,hr,z⟩ := (G.level_carrier extend).1.mp all
      refine ⟨⟨r,hr⟩,fun d => (G.kernel_identity d _ _).mpr ⟨fun _ => rfl,?_⟩⟩
      rw [mul_one,capacity,Matrix.diagonal_apply_eq]
      exact Finset.sum_eq_zero fun h hh => z _ ((G.mem_level d h).mp hh).1
    · rintro ⟨r,hr⟩ d
      have a := ((G.kernel_identity d r _).mp (hr d)).2
      rw [mul_one,capacity,Matrix.diagonal_apply_eq] at a
      exact (G.det_capacity_eq_zero_iff d).mpr ⟨r.val,(G.capacity_entry_zero_iff d r).mp a⟩
  exact ⟨e,e.symm.trans ((G.shared_energy extend).1.trans (G.shared_energy extend).2.1)⟩

theorem response_cubic (x : Idx → K) :
    (G.current n i x)^3 = (-(∑ a, G.flux n i x a ^ 2)) • G.current n i x := by
  rw [current_eq,pow_succ,sq]
  let v := G.flux n i x
  ext a b
  rw [Matrix.mul_apply,Fintype.sum_option]
  cases a <;> cases b <;> simp only [exchange_mul,exchange,Matrix.smul_apply,smul_eq_mul,
    mul_zero,zero_mul,Finset.sum_const_zero,zero_add,add_zero]
  · simp only [sq]
  · simp only [sq,neg_mul,Finset.sum_neg_distrib,Finset.sum_mul]
    exact congrArg Neg.neg (Finset.sum_congr rfl fun _ _ => by ring)

end
end Ravel.LevelCarrier.Geometry

namespace Ravel.LevelCarrier.Geometry
open Matrix Foundations.Substitutions.YangMills.Spectral NativePisotInterface
open scoped Classical Topology
noncomputable section

variable {D S : Type} [DecidableEq D] [DecidableEq S] (G : Geometry D S ℝ)
  (n : ℕ) (i : G.X [])
local notation "Occ" => G.Occurrences n i
local notation "Idx" => Option Occ
local notation "Test" => YangMills.TestFunction

/-- The current smeared on the full list of occurrences. No spacetime
placement is selected by the capacity matrix, so quantify over all of them. -/
def insertion (p : Occ → Momentum) (x : Idx → ℝ) (l : Occ → ℂ) (f : Test) :=
  G.exchange n i fun a => Complex.I * (G.flux n i x a : ℂ) * l a * f (p a)

def CausalSupport (p : Occ → Momentum) (x : Idx → ℝ) :=
  ∀ a b, G.flux n i x a ≠ 0 → G.flux n i x b ≠ 0 → 0 ≤ square (p a - p b)

theorem matrix_locality (p : Occ → Momentum) (x : Idx → ℝ) :
    (∀ l r f g, YangMills.FieldSystem.SpacelikeSeparated f g →
      Commute (G.insertion n i p x l f) (G.insertion n i p x r g)) ↔
      G.CausalSupport n i p x := by
  constructor
  · intro loc a b ha hb
    apply le_of_not_gt
    intro sp
    have cs : Continuous square := (energy_cont.pow 2).sub (space_cont.norm.pow 2)
    have op : IsOpen {q : Momentum × Momentum | square (q.1-q.2) < 0} :=
      isOpen_lt (cs.comp (continuous_fst.sub continuous_snd)) continuous_const
    obtain ⟨U,V,ou,au,ov,bv,sep⟩ := mem_nhds_prod_iff'.mp
      (op.mem_nhds (show (p a,p b) ∈ _ from sp))
    obtain ⟨f,fa,hf,_⟩ := supported_test (p a) (ou.mem_nhds au)
    obtain ⟨g,gb,hg,_⟩ := supported_test (p b) (ov.mem_nhds bv)
    have spaced : YangMills.FieldSystem.SpacelikeSeparated f g := fun s hs t ht =>
      sep (show (s,t) ∈ U ×ˢ V from ⟨hf hs,hg ht⟩)
    have ab : a ≠ b := by
      intro e
      rw [e,sub_self,Singular.JointSpectral.square_zero] at sp
      exact lt_irrefl _ sp
    have e := (G.exchange_iff n i _ _).mp
      (loc (Pi.single a 1) (Pi.single b 1) f g spaced) a b
    simp only [fa,gb,Pi.single_eq_same,Pi.single_eq_of_ne ab,mul_one,mul_zero,zero_mul] at e
    exact mul_ne_zero (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr ha))
      (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hb)) e
  · intro causal l r f g sep
    apply (G.exchange_iff n i _ _).mpr
    intro a b
    by_cases ha : G.flux n i x a = 0
    · simp [ha]
    by_cases hb : G.flux n i x b = 0
    · simp [hb]
    have zero (u v : Occ) (hu : G.flux n i x u ≠ 0) (hv : G.flux n i x v ≠ 0) :
        f (p u) * g (p v) = 0 := by
      by_contra ne
      obtain ⟨fu,gv⟩ := mul_ne_zero_iff.mp ne
      exact (causal u v hu hv).not_gt
        (sep _ (subset_tsupport f fu) _ (subset_tsupport g gv))
    rcases mul_eq_zero.mp (zero a b ha hb) with a0 | b0 <;>
      rcases mul_eq_zero.mp (zero b a hb ha) with b1 | a1 <;>
        simp_all only [mul_zero,zero_mul]


theorem exchange_add (u v : Occ → ℂ) :
    G.exchange n i (u+v) = G.exchange n i u + G.exchange n i v := by
  ext a b
  cases a <;> cases b <;> simp [exchange,add_comm]

theorem exchange_scale (c : ℂ) (v : Occ → ℂ) :
    G.exchange n i (c • v) = c • G.exchange n i v := by
  ext a b
  cases a <;> cases b <;> simp [exchange]

abbrev spaceAt : YangMills.HilbertSpace where
  carrier := EuclideanSpace ℂ Idx

abbrev labelsAt : YangMills.FieldLabels where
  carrier := Occ → ℂ

abbrev Domain := (⊤ : Submodule ℂ (EuclideanSpace ℂ Idx))

def applyAt : Matrix Idx Idx ℂ →ₗ[ℂ] Module.End ℂ (G.Domain n i) where
  toFun M := (Matrix.toEuclideanLin M).restrict (p := G.Domain n i) (q := G.Domain n i)
    (fun _ _ => Submodule.mem_top)
  map_add' A B := by
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    change Matrix.toEuclideanLin (A+B) v.val = _
    rw [map_add]
    rfl
  map_smul' c A := by
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    change Matrix.toEuclideanLin (c • A) v.val = _
    rw [map_smul]
    rfl

theorem apply_product (A B : Matrix Idx Idx ℂ) (v : G.Domain n i) :
    G.applyAt n i (A*B) v = G.applyAt n i A (G.applyAt n i B v) := by
  apply Subtype.ext
  change Matrix.toLpLin 2 2 (A*B) v.val = _
  rw [Matrix.toLpLin_mul_same]
  rfl

theorem apply_injective : Function.Injective (G.applyAt n i) := by
  intro A B eq
  apply Matrix.toEuclideanLin.injective
  apply LinearMap.ext
  intro v
  exact congrArg Subtype.val (DFunLike.congr_fun eq ⟨v,Submodule.mem_top⟩)

def sharedSystem (p : Occ → Momentum) (x : Idx → ℝ)
    (v : EuclideanSpace ℂ Idx) : YangMills.FieldSystem (G.spaceAt n i) (G.labelsAt n i) where
  domain := G.Domain n i
  vacuum := ⟨v,Submodule.mem_top⟩
  field := {
    toFun := fun l => {
      toFun := fun f => G.applyAt n i (G.insertion n i p x l f)
      map_add' := by
        intro f g
        unfold insertion
        simp only [_root_.add_apply,mul_add,← map_add]
        exact congrArg (G.applyAt n i) (G.exchange_add n i _ _)
      map_smul' := by
        intro c f
        unfold insertion
        simp only [_root_.smul_apply,smul_eq_mul,RingHom.id_apply,← map_smul]
        rw [← G.exchange_scale]
        apply congrArg (G.applyAt n i)
        apply congrArg (G.exchange n i)
        funext a
        exact mul_left_comm _ _ _ }
    map_add' := by
      intro l r
      apply LinearMap.ext
      intro f
      change G.applyAt n i (G.insertion n i p x (l+r) f) =
        G.applyAt n i (G.insertion n i p x l f) + G.applyAt n i (G.insertion n i p x r f)
      simp only [insertion,Pi.add_apply,mul_add,add_mul,← map_add]
      exact congrArg (G.applyAt n i) (G.exchange_add n i _ _)
    map_smul' := by
      intro c l
      apply LinearMap.ext
      intro f
      change G.applyAt n i (G.insertion n i p x (c • l) f) = c • G.applyAt n i (G.insertion n i p x l f)
      rw [← map_smul,insertion,insertion,← G.exchange_scale]
      apply congrArg (G.applyAt n i)
      apply congrArg (G.exchange n i)
      funext a
      rw [Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,mul_left_comm _ c,mul_assoc c] }

theorem operator_locality (p : Occ → Momentum) (x : Idx → ℝ) (v : EuclideanSpace ℂ Idx) :
    (G.sharedSystem n i p x v).LocalCommutativity ↔ G.CausalSupport n i p x := by
  rw [← G.matrix_locality n i p x]
  constructor
  · intro loc l r f g sep
    show _ * _ = _ * _
    apply G.apply_injective
    apply LinearMap.ext
    intro u
    rw [apply_product,apply_product]
    exact loc l r f g sep u
  · intro all l r f g sep u
    have e := DFunLike.congr_fun (congrArg (G.applyAt n i) (all l r f g sep).eq) u
    exact (G.apply_product n i (G.insertion n i p x l f) (G.insertion n i p x r g) u).symm.trans
      (e.trans (G.apply_product n i (G.insertion n i p x r g) (G.insertion n i p x l f) u))


/-- Every event on one observer's clock is causal in every inertial frame.
The duration is the occurrence width in the root's time units. -/
def clockTime (a : Occ) := G.width n i a / G.B a.1.val

def site (g : Motion) (a : Occ) : Momentum :=
  g.frame.val.val (Singular.JointSpectral.timeStep (G.clockTime n i a)) + g.shift

theorem clock_locality (g : Motion) (x : Idx → ℝ) (v : EuclideanSpace ℂ Idx) :
    (G.sharedSystem n i (G.site n i g) x v).LocalCommutativity := by
  apply (G.operator_locality n i _ x v).mpr
  intro a b _ _
  rw [site,site,add_sub_add_right_eq_sub,← map_sub,(preserved g.frame _).1]
  have rest (r : ℝ) : space (Singular.JointSpectral.timeStep r) = 0 := by
    ext j
    exact (PiLp.single_apply 2 ℝ (Fin.last 3) r j.castSucc).trans (if_neg (Fin.castSucc_ne_last j))
  have sub (p q : Momentum) : space (p-q) = space p - space q := rfl
  rw [square,sub,rest,rest,sub_self,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),sub_zero]
  exact sq_nonneg _

theorem shared_psd : (G.sharedH n i).PosSemidef := by
  have sym : (G.sharedH n i).IsHermitian := by
    rw [Matrix.IsHermitian,Matrix.conjTranspose_eq_transpose_of_trivial]
    exact G.shared_symm n i
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg sym
  intro v
  rw [star_trivial,shared_quadratic]
  have positive : 0 ≤ G.capacity n i i := by
    rw [capacity,diagonal_apply_eq]
    exact G.capacity_nonneg n i
  exact add_nonneg (mul_nonneg positive (sq_nonneg _))
    (Finset.sum_nonneg fun a _ => mul_nonneg (G.width_pos n i a).le (sq_nonneg _))

def spectrumBasis := Unitary.conjStarAlgAut ℝ _ (star (G.shared_psd n i).isHermitian.eigenvectorUnitary)
def spectralCurrent (x : Idx → ℝ) := G.spectrumBasis n i (G.current n i x)

def power (x : Idx → ℝ) := 2 * ∑ a, G.flux n i x a ^ 2

theorem total_power (x : Idx → ℝ) :
    ∑ j, ∑ k, G.spectralCurrent n i x k j ^ 2 = G.power n i x := by
  let J := G.spectralCurrent n i x
  have gram : (Jᴴ * J).trace = ∑ j, ∑ k, G.spectralCurrent n i x k j ^ 2 := by
    rw [Matrix.trace]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.diag_apply,Matrix.mul_apply]
    exact Finset.sum_congr rfl fun k _ => by rw [Matrix.conjTranspose_apply,star_trivial,sq]
  have eq : G.spectrumBasis n i (G.current n i x)ᴴ = Jᴴ :=
    map_star (G.spectrumBasis n i) (G.current n i x)
  rw [← gram,← eq,show J = G.spectrumBasis n i (G.current n i x) from rfl,
    ← map_mul,spectrumBasis,Unitary.conjStarAlgAut_apply,Matrix.trace_mul_cycle,
    Unitary.coe_star_mul_self,one_mul,Matrix.conjTranspose_eq_transpose_of_trivial,current_trace]
  rfl

open NativePisotInterface.Singular.JointSpectral
open NativePisotInterface.Singular.JointSpectral.Observer

/-- The energy eigenbasis, frequencies and total number of states may all
change. The estimate below is independent of the choice of mass units. -/
def sharedTrace (x mass : Idx → ℝ) (r : ℝ) :=
  ∑ j, ∑ a, (G.spectralCurrent n i x a j)^2 *
    (propagation (mass a) r * propagation (mass j) r)

theorem shared_budget (x mass : Idx → ℝ) {r : ℝ} (hr : 0 < r) (small : r ≤ 1) :
    0 ≤ r^4 * G.sharedTrace n i x mass r ∧
    r^4 * G.sharedTrace n i x mass r ≤ G.power n i x * normalization^2 := by
  let p := fun j => r^2 * propagation (mass j) r
  have pp (j : Idx) : 0 < p j ∧ p j ≤ normalization := shell_uniform _ hr small
  have eq : r^4 * G.sharedTrace n i x mass r =
      ∑ j, ∑ a, (G.spectralCurrent n i x a j)^2 * (p a * p j) := by
    rw [sharedTrace,Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    unfold p
    rw [show r^4 = r^2 * r^2 from pow_add r 2 2]
    ac_rfl
  rw [eq,← total_power]
  constructor
  · exact Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun a _ =>
      mul_nonneg (sq_nonneg _) (mul_pos (pp a).1 (pp j).1).le
  · rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
      (by rw [sq]; exact mul_le_mul (pp a).2 (pp j).2 (pp j).1.le (zero_le_one.trans normalization_ge))
      (sq_nonneg _)


/-- A history law may change at every depth. No independence or uniformity
among the admissible histories is imposed. -/
structure Sampling where
  weight : G.level n → ℝ
  nonneg : ∀ h, 0 ≤ weight h
  total : (∑ h, weight h) = 1

def clockInput (law : G.Sampling n) : Idx → ℝ
  | none => 0
  | some a => law.weight a.1 / G.B a.1.val

theorem clock_flux (law : G.Sampling n) (a : Occ) :
    G.flux n i (G.clockInput n i law) a = law.weight a.1 * G.clockTime n i a := by
  rw [flux,clockInput,clockInput,sub_zero,clockTime,← mul_div_assoc,← mul_div_assoc,mul_comm]

theorem clock_total (law : G.Sampling n) :
    (∑ a, G.flux n i (G.clockInput n i law) a) +
      ∑ h : G.level n, law.weight h * G.lostTime i.val h.val = G.m [] i.val := by
  simp only [clock_flux,Fintype.sum_sigma,clockTime,width]
  rw [← Finset.sum_add_distrib,← one_mul (G.m [] i.val),← law.total,Finset.sum_mul]
  refine Finset.sum_congr rfl fun h _ => ?_
  simp only [← Finset.mul_sum,← mul_add]
  apply congrArg (law.weight h * ·)
  rw [add_comm,← G.clock_balance i.val h.val ((G.mem_level n h.val).mp h.property).1]
  exact congrArg (_ + ·) (Finset.sum_attach (G.X h.val)
    (fun j => ∑ _ : Fin (G.path h.val i.val j), G.m h.val j / G.B h.val))

theorem exposure_power (law : G.Sampling n) :
    G.power n i (G.clockInput n i law) ≤ 2 * (G.m [] i.val)^2 := by
  have nn (a : Occ) : 0 ≤ G.flux n i (G.clockInput n i law) a := by
    rw [clock_flux]
    exact mul_nonneg (law.nonneg _) (div_nonneg (G.width_pos n i a).le
      (G.B_pos _ ((G.mem_level n _).mp a.1.property).1).le)
  have lost (h : G.level n) : 0 ≤ G.lostTime i.val h.val := by
    have adm := ((G.mem_level n _).mp h.property).1
    exact div_nonneg (G.defect_nonneg i.property _ adm) (G.B_pos _ adm).le
  have le : (∑ a, G.flux n i (G.clockInput n i law) a) ≤ G.m [] i.val :=
    (le_add_of_nonneg_right (Finset.sum_nonneg (fun h _ =>
      mul_nonneg (law.nonneg h) (lost h)))).trans_eq (G.clock_total n i law)
  exact mul_le_mul_of_nonneg_left
    ((Finset.sum_sq_le_sq_sum_of_nonneg (fun a _ => nn a)).trans
      (pow_le_pow_left₀ (Finset.sum_nonneg (fun a _ => nn a)) le 2)) two_pos.le

open Filter

theorem weighted_level_limit (d : ℕ → ℕ) (x : ∀ m, Option (G.Occurrences (d m) i) → ℝ)
    (budget : ∀ m, G.power (d m) i (x m) ≤ 2 * (G.m [] i.val)^2)
    (mass : ∀ m, Option (G.Occurrences (d m) i) → ℝ)
    (r : ℕ → ℝ) (small : Tendsto r atTop (𝓝[>] 0)) :
    Tendsto (fun m => scale (r m) *
      G.sharedTrace (d m) i (x m) (mass m) (r m)) atTop (𝓝 0) := by
  let c := 2 * (G.m [] i.val)^2 * normalization^2
  let u := fun s : ℝ => s^2 * (s * Real.log s)^2
  have lim := (tendsto_nhdsWithin_iff.mp small).1
  have vanishes : Tendsto (fun m => u (r m)) atTop (𝓝 0) := by
    have e := (lim.pow 2).mul ((Real.continuous_mul_log.continuousAt.tendsto.comp lim).pow 2)
    simpa only [zero_pow (by decide : (2:ℕ) ≠ 0),zero_mul] using! e
  have upper := vanishes.mul (tendsto_const_nhds (x := c))
  rw [zero_mul] at upper
  have bound : ∀ᶠ m in atTop,
      (0 ≤ scale (r m) * G.sharedTrace (d m) i (x m) (mass m) (r m)) ∧
      scale (r m) * G.sharedTrace (d m) i (x m) (mass m) (r m) ≤
        u (r m) * c := by
    filter_upwards [(tendsto_nhdsWithin_iff.mp small).2,
      lim.eventually (gt_mem_nhds (zero_lt_one : (0:ℝ) < 1))] with m pos lt
    have test := G.shared_budget (d m) i (x m) (mass m)
      (show 0 < r m from pos) lt.le
    have factor : scale (r m) = u (r m) * r m ^ 4 := by
      rw [scale,Real.log_inv,neg_sq]
      unfold u
      ring
    have nn : 0 ≤ u (r m) := mul_nonneg (sq_nonneg _) (sq_nonneg _)
    rw [factor,mul_assoc]
    exact ⟨mul_nonneg nn test.1,mul_le_mul_of_nonneg_left (test.2.trans
      (mul_le_mul_of_nonneg_right (budget m) (sq_nonneg _))) nn⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds upper
    (bound.mono fun _ h => h.1) (bound.mono fun _ h => h.2)


theorem weighted_level_hierarchy (d : ℕ → ℕ) (x : ∀ m, Option (G.Occurrences (d m) i) → ℝ)
    (budget : ∀ m, G.power (d m) i (x m) ≤ 2 * (G.m [] i.val)^2)
    (mass : ∀ m, Option (G.Occurrences (d m) i) → ℝ)
    (r : ℕ → ℝ) (small : Tendsto r atTop (𝓝[>] 0))
    {g : YangMills.GaugeGroup} {Y : YangMills.WilsonFamily g}
    (P : YangMills.Hierarchy Y) (order : ℕ → ℕ) :
    P.Properties order → ∀ᶠ m in atTop,
      G.sharedTrace (d m) i (x m) (mass m) (r m) <
        (P.traceTwo (r m)).re := by
  intro props
  let c := 3 * (Module.finrank ℝ g.lieAlgebra : ℝ) / Real.pi^4
  have pos : 0 < c := props.nonfree.amplitudePositive
  have limit : Tendsto (fun s => (scale s • P.traceTwo s).re) (𝓝[>] (0:ℝ)) (𝓝 c) :=
    Complex.continuous_re.continuousAt.tendsto.comp props.nonfree.shortDistance
  filter_upwards [(G.weighted_level_limit i d x budget mass r small).eventually (gt_mem_nhds (half_pos pos)),
    (limit.comp small).eventually (lt_mem_nhds (half_lt_self pos))] with m lo hi
  have e : c/2 < (scale (r m) • P.traceTwo (r m)).re := hi
  rw [Complex.real_smul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at e
  exact lt_of_mul_lt_mul_left (lo.trans e) (by rw [scale_eq]; exact sq_nonneg _)

theorem level_limit (d : ℕ → ℕ) (law : ∀ m, G.Sampling (d m))
    (mass : ∀ m, Option (G.Occurrences (d m) i) → ℝ)
    (r : ℕ → ℝ) (small : Tendsto r atTop (𝓝[>] 0)) :
    Tendsto (fun m => scale (r m) *
      G.sharedTrace (d m) i (G.clockInput (d m) i (law m)) (mass m) (r m)) atTop (𝓝 0) :=
  G.weighted_level_limit i d (fun m => G.clockInput (d m) i (law m))
    (fun m => G.exposure_power (d m) i (law m)) mass r small

theorem level_hierarchy (d : ℕ → ℕ) (law : ∀ m, G.Sampling (d m))
    (mass : ∀ m, Option (G.Occurrences (d m) i) → ℝ)
    (r : ℕ → ℝ) (small : Tendsto r atTop (𝓝[>] 0))
    {g : YangMills.GaugeGroup} {Y : YangMills.WilsonFamily g}
    (P : YangMills.Hierarchy Y) (order : ℕ → ℕ) :
    P.Properties order → ∀ᶠ m in atTop,
      G.sharedTrace (d m) i (G.clockInput (d m) i (law m)) (mass m) (r m) <
        (P.traceTwo (r m)).re :=
  G.weighted_level_hierarchy i d (fun m => G.clockInput (d m) i (law m))
    (fun m => G.exposure_power (d m) i (law m)) mass r small P order

end
end Ravel.LevelCarrier.Geometry

namespace NativePisotInterface.Singular
open PisotSpec PisotSpec.Subst JointSpectral
noncomputable section
variable {n : ℕ} {σ : Subst n} {β : ℝ} {ℓ : Fin n → ℝ} {T : Finset (Overlap n)}
    (R : ReturnPair σ β ℓ T)

abbrev Thread := ℤ → Bool

def past (w : Thread) (t : ℤ) (m : ℕ) := w (t - 1 - (m : ℤ))

def advance (w : Thread) (s : ℤ) : Thread := fun t => w (t+s)

theorem reversible (w : Thread) (s : ℤ) : advance (advance w s) (-s) = w := by
  funext t
  rw [advance,advance,add_assoc,neg_add_cancel,add_zero]

theorem extend_record (w : Thread) (t : ℤ) (m : ℕ) :
    walk R (past w (t+1)) (m+1) =
      walk R (past w t) m ++ R.path (w t) := by
  induction m with
  | zero => simp [walk,past]
  | succ m ih =>
    rw [walk,ih,walk,List.append_assoc]
    have e : past w (t+1) (m+1) = past w t m := by
      rw [past,past,Int.natCast_succ,add_sub_cancel_right,add_comm (m:ℤ),← sub_sub]
    rw [e]

theorem prefix_record (u v : ℕ → Bool) (m : ℕ) (same : ∀ j < m, u j = v j) :
    walk R u m = walk R v m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [walk,walk,same m (Nat.lt_succ_self _),ih (fun j h => same j (Nat.lt_succ_of_lt h))]

/-- All intervals concatenate legally in the return graph. Only their
ordered return labels are being shifted, without a physical-time claim. -/
theorem thread_legal (w : Thread) (t : ℤ) (m : ℕ) :
    σ.IndexedOverlapWalk β ℓ R.root (walk R (past w t) m) R.root ∧
    ∀ side j, m ≤ j →
      AdelicSadic.residue σ.mat m (counts σ side (walk R (past w t) j)) =
        AdelicSadic.read σ.mat m (address R (past w t) side) :=
  ⟨legal_walk R _ m,fun side _ h => coherent_read R _ side h⟩

def splice (w : Thread) (m : ℕ) (left right : ℕ → Bool) : Thread :=
  fun t => if t < -(m:ℤ) then left (-t - m - 1).toNat
    else if (m:ℤ) < t then right (t - m - 1).toNat else w t

theorem splice_center (w : Thread) (m : ℕ) (left right : ℕ → Bool) {t : ℤ}
    (lo : -(m:ℤ) ≤ t) (hi : t ≤ (m:ℤ)) :
    splice w m left right t = w t := by
  rw [splice,if_neg (not_lt.mpr lo),if_neg (not_lt.mpr hi)]

theorem splice_sides (w : Thread) (m : ℕ) (left right : ℕ → Bool) (k : ℕ) :
    let t : ℤ := (m:ℤ)+1+k
    splice w m left right (-t) = left k ∧ splice w m left right t = right k := by
  intro t
  have lt : (m:ℤ) < t := lt_of_lt_of_le (lt_add_one _) (le_add_of_nonneg_right (Int.natCast_nonneg k))
  have hi := neg_lt_neg lt
  have low : -(m:ℤ) ≤ t := (neg_nonpos.mpr (Int.natCast_nonneg m)).trans
    ((Int.natCast_nonneg m).trans lt.le)
  have eq : t - m - 1 = (k:ℤ) := by unfold t; abel
  exact ⟨by rw [splice,if_pos hi,neg_neg,eq,Int.toNat_natCast],
    by rw [splice,if_neg (not_lt.mpr low),if_pos lt,eq,Int.toNat_natCast]⟩

theorem signed_identifies (len : σ.LengthVec β ℓ) (ex : 1 < β)
    (u v : ℕ → Bool) (m : ℕ) (side : Bool) :
    contrast R u m side = contrast R v m side ↔ u m = v m := by
  rw [contrast_read R len ex,contrast_read R len ex]
  have neq : gain R false false ≠ gain R true false := by
    rw [show gain R true false = -gain R false false from (neg_sub _ _).symm]
    exact fun h => (gain_pair R len false).1 (CharZero.eq_neg_self_iff.mp h)
  cases u m <;> cases v m <;> simp [neq,neq.symm]


theorem finite_observer (len : σ.LengthVec β ℓ) (ex : 1 < β)
    (w : Thread) (m : ℕ) :
    let extend := fun p : (ℕ → Bool) × (ℕ → Bool) => splice w m p.1 p.2
    Function.Injective extend ∧
    (∀ p, ∀ t : ℤ, -(m:ℤ) ≤ t → t ≤ (m:ℤ) → extend p t = w t) ∧
    (∀ p, ∀ d ≤ m, walk R (past (extend p) 0) d = walk R (past w 0) d ∧
      ∀ side, AdelicSadic.read σ.mat d (address R (past (extend p) 0) side) =
        AdelicSadic.read σ.mat d (address R (past w 0) side)) ∧
    (∀ p q, ∀ t : ℤ, ∀ d, jointWeight R (past (extend p) t) d =
      jointWeight R (past (extend q) t) d) ∧
    (∀ p q, ∀ t : ℤ, contrast R (past (extend p) (t+1)) 0 false =
      contrast R (past (extend q) (t+1)) 0 false ↔ extend p t = extend q t) := by
  intro extend
  refine ⟨?_,fun p _ lo hi => splice_center w m p.1 p.2 lo hi,?_,?_,?_⟩
  · intro p q e
    have both (k : ℕ) := splice_sides w m p.1 p.2 k
    have other (k : ℕ) := splice_sides w m q.1 q.2 k
    apply Prod.ext
    · funext k
      exact (both k).1.symm.trans ((congrFun e _).trans (other k).1)
    · funext k
      exact (both k).2.symm.trans ((congrFun e _).trans (other k).2)
  · intro p d hd
    have eq : walk R (past (extend p) 0) d = walk R (past w 0) d := by
      apply prefix_record
      intro j hj
      have le : (j:ℤ)+1 ≤ (m:ℤ) := by
        rw [← Int.natCast_succ]
        exact Int.ofNat_le.mpr ((Nat.succ_le_of_lt hj).trans hd)
      have lo : -(m:ℤ) ≤ 0 - 1 - (j:ℤ) := by
        rw [← sub_add_eq_sub_sub,zero_sub,add_comm (1:ℤ)]
        exact neg_le_neg le
      exact splice_center w m p.1 p.2 lo
        ((sub_nonpos.mpr (le_trans (sub_nonpos.mpr zero_le_one)
          (Int.natCast_nonneg j))).trans (Int.natCast_nonneg m))
    refine ⟨eq,fun side => ?_⟩
    exact congrArg (fun xs => AdelicSadic.residue σ.mat d (counts σ side xs)) eq
  · intro p q t d
    rw [weight_exact R len ex,weight_exact R len ex]
  · intro p q t
    rw [signed_identifies R len ex]
    simp only [past,Int.natCast_zero,sub_zero,add_sub_cancel_right]

end
end NativePisotInterface.Singular
#print axioms Ravel.LevelCarrier.Geometry.energy_identity
#print axioms Ravel.LevelCarrier.Geometry.carry_singularity
#print axioms Ravel.LevelCarrier.Geometry.current_trace
#print axioms Ravel.LevelCarrier.Geometry.response_cubic
#print axioms Ravel.LevelCarrier.Geometry.operator_locality
#print axioms Ravel.LevelCarrier.Geometry.clock_locality
#print axioms Ravel.LevelCarrier.Geometry.level_hierarchy
#print axioms NativePisotInterface.Singular.thread_legal
#print axioms NativePisotInterface.Singular.finite_observer

namespace NativePisotInterface.Singular
open Foundations.Substitutions.Evolution FaceOracle LorentzChart
open PisotSpec

/-- With the seed predicate and update law fixed, an output difference
has an earlier witness in the causal cone. This is a necessary condition
for detection and does not promise that every earlier bit will propagate. -/
theorem detection_cone {n d : ℕ} (σ : Subst n) (k : ℕ)
    (L : (Fin n → ℝ) →ₗ[ℝ] Event d) (causal : Causal σ k L)
    (p : Vec n → Bool) (future : List (Rule n))
    (F G : FaceOracle.Field n) (x : Vec n)
    (detected : FaceOracle.advance p (List.replicate k σ.img) future F x ≠
      FaceOracle.advance p (List.replicate k σ.img) future G x) :
    ∃ y, F y ≠ G y ∧ prior y x ∧
      ∃ r, CausalSectors.Path σ k 0 r ((σ.mat ^ k).mulVec (x - y)) ∧
        L (real ((σ.mat ^ k).mulVec (x - y))) ∈ forwardCone := by
  have change : ∃ y, prior y x ∧ F y ≠ G y := by
    by_contra none
    apply detected
    apply advance_local
    exact fun y hy => Classical.byContradiction fun ne => none ⟨y,hy,ne⟩
  obtain ⟨y,hy,ne⟩ := change
  obtain ⟨r,path⟩ := CausalSectors.realize σ k 0 (x-y) (sub_nonneg.mpr hy)
  rw [zero_add] at path
  have cone := path_cone causal path
  rw [sub_zero] at cone
  exact ⟨y,ne,hy,r,path,cone⟩

end NativePisotInterface.Singular
#print axioms NativePisotInterface.Singular.detection_cone
