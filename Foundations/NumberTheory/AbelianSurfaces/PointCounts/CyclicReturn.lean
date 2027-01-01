import Foundations.NumberTheory.AbelianSurfaces.PointCounts.CyclicPathReadout

namespace Foundations.NumberTheory.AbelianSurfaces.CyclicCut
open LocalHecke Matrix PointCounts.GlobalGLn PointCounts.GLOrbitTransport
open PointCounts.GlobalGLn.Challenge ATG ATG.Phase Scalar.Places Scalar.Betti Scalar.Betti.Central
open NumberField RamanujanBound.Statement Rat.HeightOneSpectrum Filter Topology
open scoped Classical NumberField.AdeleRing
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 230000
variable {n : ℕ} {S : Finset LocalHecke.Prime}
local notation "Rows" => HeckeConstraint n S
local notation "G" => GL (Fin n) 𝔸[ℚ]
local notation "P" => LocalHecke.Prime
local notation "Params" => Fin n → Fin n → 𝔸[ℚ]
def front {R : Type} [CommRing R] (n : ℕ) : Rˣ →* GL (Fin n) R where
  toFun a := Units.map (diagonalRingHom (Fin n) R).toMonoidHom
    (MulEquiv.piUnits.symm fun i : Fin n => if i.val < 1 then a else 1)
  map_one' := by
    apply Units.ext
    change diagonal (fun i : Fin n => (if i.val < 1 then (1:Rˣ) else 1).val) = 1
    simp
  map_mul' a b := by
    apply Units.ext
    change diagonal (fun i : Fin n => (if i.val < 1 then a*b else 1).val) =
      diagonal (fun i : Fin n => (if i.val < 1 then a else 1).val) *
      diagonal (fun i : Fin n => (if i.val < 1 then b else 1).val)
    rw [diagonal_mul_diagonal]
    congr 1
    funext i
    split <;> simp

theorem front_map {R T : Type} [CommRing R] [CommRing T] (f : R →+* T) (a : Rˣ) :
    GeneralLinearGroup.map f (front n a) = front n (Units.map f.toMonoidHom a) := by
  apply Units.ext
  apply Matrix.ext
  intro i j
  change f (diagonal (fun i : Fin n => (if i.val < 1 then a else 1).val) i j) =
    diagonal (fun i : Fin n => (if i.val < 1 then Units.map f.toMonoidHom a else 1).val) i j
  rw [diagonal_apply,diagonal_apply]
  split_ifs <;> simp

def stepAt (n : ℕ) (p : P) := matrixAt p (glHecke p n 1)
def rescaleAt (n : ℕ) (p : P) := ratAdele n (front n (globalPrime p))⁻¹ * stepAt n p

theorem pr_rat (p : P) (γ : GL (Fin n) ℚ) :
    pr p (ratAdele n γ) = GeneralLinearGroup.map (algebraMap ℚ (LocalField p)) γ := by
  rw [pr,finite_ratAdele]
  apply Units.ext
  apply Matrix.ext
  intro i j
  rfl

theorem rat_comm (a : ℚˣ) (p : P) :
    Commute (ratAdele n (front n a)) (stepAt n p) := by
  change _ * _ = _ * _
  rw [stepAt]
  apply joint
  · rw [map_mul,map_mul,arch_one,one_mul,mul_one]
  symm
  rw [map_mul,map_mul,matrix_at]
  apply finite_slide
  change glHecke p n 1 * pr p (ratAdele n (front n a)) = pr p (ratAdele n (front n a)) * glHecke p n 1
  rw [pr_rat,front_map]
  let t := Units.map (algebraMap ℚ (LocalField p)).toMonoidHom a
  exact (Commute.all (localPi p) t).map (front n) |>.eq

theorem front_unit (q : P) (a : (LocalField q)ˣ) (h : Valued.v a.val = 1) :
    front n a ∈ glK q n := by
  obtain ⟨hv,hi⟩ := (unit_mem_int_iff q (u:=a)).mpr ((val_eq_one_iff_ord_zero q a.ne_zero).mp h)
  constructor
  · intro i j
    change diagonal (fun i : Fin n => (if i.val < 1 then a else 1).val) i j ∈ LocalInt q
    rw [diagonal_apply]
    split_ifs
    · exact hv
    · exact one_mem _
    · exact zero_mem _
  intro i j
  change diagonal (fun i : Fin n => (if i.val < 1 then a else 1).inv) i j ∈ LocalInt q
  rw [diagonal_apply]
  split_ifs
  · exact hi
  · exact one_mem _
  · exact zero_mem _

theorem rescale_integral (p : P) : finite n (rescaleAt n p) ∈ integralLevelGL n := by
  intro q
  change pr q (rescaleAt n p) ∈ _
  have eq : pr q (rescaleAt n p) =
      (front n (primeAt p q))⁻¹ * projGLAt n q (embedGLAt n p (glHecke p n 1)) := by
    rw [rescaleAt,stepAt,map_inv,pr,map_mul (finite n),map_inv,matrix_at,map_mul,map_inv]
    congr 2
    exact (pr_rat q (front n (globalPrime p))).trans (front_map _ _)
  rw [eq]
  have e : (primeAt p q).val = (natGenerator p : LocalField q) := by
    change algebraMap ℚ (LocalField q) (natGenerator p) = _
    rw [map_natCast]
  by_cases ne : q = p
  · subst q
    rw [projGLAt_embedGLAt_same]
    change (front n (primeAt p p))⁻¹ * front n (localPi p) ∈ glK p n
    rw [← map_inv,← map_mul]
    apply front_unit
    rw [Units.val_mul,Units.val_inv_eq_inv_val,e,map_mul,map_inv₀,gen_val,val_localPi,
      inv_mul_cancel₀ WithZero.exp_ne_zero]
  rw [projGLAt_embedGLAt_ne n ne,mul_one]
  apply (glK q n).inv_mem
  apply front_unit
  rw [e,gen_else p q ne]

def pairAt (n : ℕ) (p q : P) := rescaleAt n p * (rescaleAt n q)⁻¹

theorem pair_arch (p q : P) : arch n (pairAt n p q) =
    front n ((primeReal p)⁻¹ * primeReal q) := by
  have h (u : P) : arch n (rescaleAt n u) = (front n (primeReal u))⁻¹ := by
    rw [rescaleAt,map_mul,arch_ratAdele,map_inv,stepAt,arch_one,mul_one,ratArch,front_map]
    rfl
  rw [pairAt,map_mul,map_inv,h,h,inv_inv,map_mul,map_inv]


open private archEmbed finiteEmbed archEmbed_mul_finiteEmbed continuous_archEmbed continuous_finiteEmbed
  from Foundations.NumberTheory.AbelianSurfaces.PointCounts.GLOrbitTransport

theorem compactLevel (n : ℕ) : IsCompact (integralLevelGL n : Set (FiniteGL n)) := by
  let _ : T2Space 𝔸ᶠ[ℚ] := finite_t2 ℚ
  let M := Matrix (Fin n) (Fin n) 𝔸ᶠ[ℚ]
  let _ : T2Space M := inferInstanceAs (T2Space (Fin n → Fin n → 𝔸ᶠ[ℚ]))
  let box : Set M := Set.univ.pi (fun _ : Fin n =>
    Set.univ.pi fun _ : Fin n => (intSubring ℚ : Set 𝔸ᶠ[ℚ]))
  have c : IsCompact box := isCompact_univ_pi fun _ => isCompact_univ_pi fun _ =>
    intSubring_isCompact ℚ
  have both := c.prod (c.image MulOpposite.continuous_op)
  refine (Units.isClosedEmbedding_embedProduct.isCompact_preimage both).of_isClosed_subset
    ((integralLevelGL n).isClosed_of_isOpen (integralLevelGL_isOpen n)) ?_
  intro b hb
  exact ⟨fun i _ j _ w => (hb w).1 i j, b.inv, fun i _ j _ w => (hb w).2 i j,rfl⟩

def positiveUnit (x : Set.Icc (1:ℝ) 2) := Units.mk0 x.val (zero_lt_one.trans_le x.property.1).ne'

theorem compactPairs (n : ℕ) :
    ∃ B : Set (GL (Fin n) 𝔸[ℚ]), IsCompact B ∧
      ∀ p q : P, natGenerator p < natGenerator q → natGenerator q ≤ 2 * natGenerator p →
        pairAt n p q ∈ B := by
  let I := Set.Icc (1:ℝ) 2
  let f := fun x : ↥I => front n (positiveUnit x)
  have cont : Continuous f := by
    rw [Units.continuous_iff]
    constructor
    · apply continuous_matrix
      intro i j
      change Continuous (fun x : ↥I =>
        diagonal (fun i : Fin n => (if i.val < 1 then positiveUnit x else 1).val) i j)
      simp only [diagonal_apply]
      split_ifs
      · exact continuous_subtype_val
      · exact continuous_const
      · exact continuous_const
    apply continuous_matrix
    intro i j
    change Continuous (fun x : ↥I =>
      diagonal (fun i : Fin n => (if i.val < 1 then positiveUnit x else 1).inv) i j)
    simp only [diagonal_apply]
    split_ifs
    · exact continuous_subtype_val.inv₀ fun x => (positiveUnit x).ne_zero
    · exact continuous_const
    · exact continuous_const
  let h := fun x : GL (Fin n) ℝ × FiniteGL n => archEmbed x.1 * finiteEmbed x.2
  have ch : Continuous h := (continuous_archEmbed.comp continuous_fst).mul
    (continuous_finiteEmbed.comp continuous_snd)
  refine ⟨_,((isCompact_range cont).prod (compactLevel n)).image ch,?_⟩
  intro p q lo hi
  refine ⟨(arch n (pairAt n p q),finite n (pairAt n p q)),⟨?_,?_⟩,
    archEmbed_mul_finiteEmbed _⟩
  · rw [pair_arch]
    let u := (primeReal p)⁻¹ * primeReal q
    have e : u.val = (natGenerator q:ℝ) / natGenerator p := by
      unfold u
      rw [Units.val_mul,Units.val_inv_eq_inv_val]
      change (algebraMap ℚ ℝ (natGenerator p))⁻¹ * algebraMap ℚ ℝ (natGenerator q) = _
      rw [map_natCast,map_natCast,div_eq_inv_mul]
    have hp : 0 < (natGenerator p:ℝ) := Nat.cast_pos.mpr (prime_natGenerator p).pos
    have m : u.val ∈ I := by
      rw [e]
      refine ⟨(one_le_div hp).mpr ?_, (div_le_iff₀ hp).mpr ?_⟩
      · exact_mod_cast lo.le
      · exact_mod_cast hi
    exact ⟨⟨u.val,m⟩,congrArg (front n) (show positiveUnit ⟨u.val,m⟩ = u from Units.ext rfl)⟩
  · change finite n (pairAt n p q) ∈ integralLevelGL n
    rw [pairAt,map_mul (finite n),map_inv (finite n)]
    exact (integralLevelGL n).mul_mem (rescale_integral (n:=n) p)
      ((integralLevelGL n).inv_mem (rescale_integral (n:=n) q))

theorem largePair (N : ℕ) :
    ∃ p q : P, N < natGenerator p ∧ natGenerator p < natGenerator q ∧
      natGenerator q ≤ 2 * natGenerator p := by
  obtain ⟨a,ha,h⟩ := Nat.exists_infinite_primes (N+1)
  obtain ⟨b,hb,ab,ba⟩ := Nat.exists_prime_lt_and_le_two_mul a h.ne_zero
  have lift (m : ℕ) (hm : Nat.Prime m) : ∃ p : P, natGenerator p = m := by
    obtain ⟨p,hp⟩ := (primesEquiv (R:=𝓞 ℚ)).surjective ⟨m,hm⟩
    exact ⟨p,congrArg Subtype.val hp⟩
  obtain ⟨p,rfl⟩ := lift a h
  obtain ⟨q,rfl⟩ := lift b hb
  exact ⟨p,q,ha,ab,ba⟩

theorem recurring {X : Type} [Group X] [TopologicalSpace X] [IsTopologicalGroup X]
    {B : Set X} (c : IsCompact B) (d : ℕ → X) (hd : ∀ k, d k ∈ B)
    (V : Set X) (hv : V ∈ 𝓝 1) (N : ℕ) (later : ℕ → ℕ) :
    ∃ i j, N ≤ i ∧ later i ≤ j ∧ d i * (d j)⁻¹ ∈ V := by
  obtain ⟨y,_,hy⟩ := c.exists_mapClusterPt (f:=atTop) (u:=d)
    (le_principal_iff.mpr (Filter.mem_map.mpr (Eventually.of_forall hd)))
  have event : {z : X × X | z.1*z.2⁻¹ ∈ V} ∈ 𝓝 (y,y) := by
    apply (continuous_fst.mul continuous_snd.inv).continuousAt.preimage_mem_nhds
    change V ∈ 𝓝 (y*y⁻¹)
    rwa [mul_inv_cancel]
  rw [nhds_prod_eq] at event
  obtain ⟨U,hU,W,hW,sub⟩ := mem_prod_iff.mp event
  obtain ⟨i,hi,le⟩ := ((mapClusterPt_iff_frequently.mp hy U hU).and_eventually
    (eventually_ge_atTop N)).exists
  obtain ⟨j,hj,lo⟩ := ((mapClusterPt_iff_frequently.mp hy W hW).and_eventually
    (eventually_ge_atTop (later i))).exists
  exact ⟨i,j,le,lo,sub (show (d i,d j) ∈ U ×ˢ W from ⟨hi,hj⟩)⟩

theorem close_pairs (n N : ℕ) (V : Set (GL (Fin n) 𝔸[ℚ])) (hv : V ∈ 𝓝 1) :
    ∃ p q r s : P, N < natGenerator p ∧ natGenerator p < natGenerator q ∧
      natGenerator q < natGenerator r ∧ natGenerator r < natGenerator s ∧
      pairAt n p q * (pairAt n r s)⁻¹ ∈ V := by
  obtain ⟨B,c,h⟩ := compactPairs n
  choose p q spec using largePair
  let d (k : ℕ) := pairAt n (p k) (q k)
  obtain ⟨i,j,le,lo,sub⟩ := recurring c d
    (fun k => h (p k) (q k) (spec k).2.1 (spec k).2.2) V hv N (fun k => natGenerator (q k))
  exact ⟨p i,q i,p j,q j,le.trans_lt (spec i).1,(spec i).2.1,
    lo.trans_lt (spec j).1,(spec j).2.1,sub⟩
#print axioms close_pairs
end
end Foundations.NumberTheory.AbelianSurfaces.CyclicCut
