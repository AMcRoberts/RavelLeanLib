import Foundations.NumberTheory.AbelianSurfaces.PointCounts.CyclicBalancedRoute
namespace Foundations.NumberTheory.AbelianSurfaces.CyclicCut
open LocalHecke Matrix PointCounts.GlobalGLn PointCounts.GLOrbitTransport
open PointCounts.GlobalGLn.Challenge ATG ATG.Phase Scalar.Places Scalar.Betti
open NumberField RamanujanBound.Statement Foundations.Logic.Survival
open scoped Classical NumberField.AdeleRing
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
variable {n : ℕ} [NeZero n] (w : LocalHecke.Prime) {S : Finset LocalHecke.Prime}
local notation "Rows" => HeckeConstraint n S
local notation "G" => GL (Fin n) 𝔸[ℚ]
local notation "Steps" => List (CentralStep n S)
local notation "Addr" => Address n S
open Filter Topology
open private archEmbed arch_archEmbed finite_archEmbed finiteEmbed finite_finiteEmbed
  arch_finiteEmbed finiteEmbed_mul continuous_archEmbed continuous_finiteEmbed
  from Foundations.NumberTheory.AbelianSurfaces.PointCounts.GLOrbitTransport



open private secondCountableAdele from Foundations.NumberTheory.AbelianSurfaces.PointCounts.GLOrbitTransport
namespace Individual
namespace SheetSpan
variable {I : Type} [Fintype I]

/-- A single nonconstant reading and transitivity off the pinned return
generate every signed change whose total is zero. -/
theorem differences (M : Submodule ℂ (I → ℂ)) (o : I)
    (move : ∀ i j : I, ∃ σ : Equiv.Perm I, σ i = j ∧ ∀ v ∈ M, v ∘ σ ∈ M)
    (fix : ∀ i j : I, i ≠ o → j ≠ o →
      ∃ σ : Equiv.Perm I, σ o = o ∧ σ i = j ∧ ∀ v ∈ M, v ∘ σ ∈ M)
    (spread : ∃ v ∈ M, ∃ i j, v i ≠ v j) (u : I → ℂ) (zero : ∑ i, u i = 0) :
    u ∈ M := by
  obtain ⟨v,hv,i,j,ne⟩ := spread
  obtain ⟨σ,hi,hs⟩ := move o i
  obtain ⟨τ,hj,ht⟩ := move o j
  let d := v ∘ σ - v ∘ τ
  have hd : d ∈ M := M.sub_mem (hs v hv) (ht v hv)
  have dz : ∑ i, d i = 0 := by
    simp only [d,Pi.sub_apply,Function.comp_apply,Finset.sum_sub_distrib,
      Equiv.sum_comp σ v,Equiv.sum_comp τ v,sub_self]
  have nz : d o ≠ 0 := by
    change v (σ o) - v (τ o) ≠ 0
    rw [hi,hj]
    exact sub_ne_zero.mpr ne
  let A : Finset (Equiv.Perm I) := Finset.univ.filter fun e =>
    e o = o ∧ ∀ v ∈ M, v ∘ e ∈ M
  have non : A.Nonempty := ⟨1,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl,fun _ h => h⟩⟩
  let z := ∑ e ∈ A, d ∘ e
  have hz : z ∈ M := M.sum_mem fun e he => (Finset.mem_filter.mp he).2.2 d hd
  have zv (a : I) : z a = ∑ e ∈ A, d (e a) := by
    simp only [z,Finset.sum_apply,Function.comp_apply]
  have zn : z o ≠ 0 := by
    rw [zv,Finset.sum_congr (s₂:=A) (g:=fun _ => d o) rfl
      (fun e he => congrArg d (Finset.mem_filter.mp he).2.1),Finset.sum_const,nsmul_eq_mul]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (Finset.card_pos.mpr non).ne') nz
  have zsum : ∑ i, z i = 0 := by
    simp_rw [zv]
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun e _ => (Equiv.sum_comp e d).trans dz
  have same (a b : I) (ha : a ≠ o) (hb : b ≠ o) : z a = z b := by
    obtain ⟨e,eo,ab,closed⟩ := fix a b ha hb
    have perm : A.image (fun p => p * e) = A := by
      apply Finset.eq_of_subset_of_card_le
      · intro t h
        obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp h
        obtain ⟨po,cp⟩ := (Finset.mem_filter.mp hp).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [Equiv.Perm.mul_apply,eo,po],
          fun v hv => closed _ (cp v hv)⟩
      rw [Finset.card_image_of_injective _ (mul_left_injective e)]
    have eq : ∑ p ∈ A.image (fun p => p * e), d (p a) = ∑ p ∈ A, d (p b) := by
      rw [Finset.sum_image (mul_left_injective e).injOn]
      simp only [Equiv.Perm.mul_apply,ab]
    rw [perm] at eq
    exact (zv a).trans (eq.trans (zv b).symm)
  obtain ⟨a,ha⟩ : ∃ a, a ≠ o := by
    by_cases h : i = o
    · exact ⟨j,fun eq => ne (congrArg v (h.trans eq.symm))⟩
    exact ⟨i,h⟩
  have coeff : z o - z a ≠ 0 := by
    intro h
    have eq : ∀ b, z b = z o := by
      intro b
      by_cases hb : b = o
      · rw [hb]
      exact (same b a hb ha).trans (sub_eq_zero.mp h).symm
    simp_rw [eq] at zsum
    rw [Finset.sum_const,nsmul_eq_mul] at zsum
    exact mul_ne_zero (Nat.cast_ne_zero.mpr
      (Finset.card_pos.mpr (show (Finset.univ : Finset I).Nonempty from ⟨o,Finset.mem_univ o⟩)).ne') zn zsum
  choose rot hit ok using fun i => move i o
  let y := ∑ i, u i • (z ∘ rot i)
  have hy : y ∈ M := M.sum_mem fun i _ => M.smul_mem _ (ok i z hz)
  have calcY : y = (z o - z a) • u := by
    funext b
    simp only [y,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Function.comp_apply]
    calc
      _ = ∑ i, (u i * z a + if i = b then (z o - z a) * u b else 0) := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases h : i = b
        · subst i
          rw [hit,if_pos rfl,sub_mul,mul_comm (z o),mul_comm (z a),add_sub_cancel]
        rw [if_neg h,add_zero,same _ a (fun he => h ((rot i).injective ((hit i).trans he.symm))) ha]
      _ = _ := by rw [Finset.sum_add_distrib,← Finset.sum_mul,zero,zero_mul,zero_add,
        Finset.sum_ite_eq',if_pos (Finset.mem_univ b)]
  have hu := M.smul_mem (z o - z a)⁻¹ hy
  rw [calcY,inv_smul_smul₀ coeff] at hu
  exact hu


local notation "P" => LocalHecke.Prime
variable (p : P) (d : ℕ → ℂ)
local notation "H" => LocalGL p n
local notation "K" => glK p n
local notation "Y" => glHecke p n (n-1)
local notation "D" => Sheets K Y
open FullHistory.HeckeGame.Reverse.Singular.Balanced

def eigenspace (n : ℕ) : Submodule ℂ (LocalGL p n → ℂ) where
  carrier := {f | (∀ x (k : glK p n), f (x*k.val) = f x) ∧
    ∀ j, 1 ≤ j → ∀ (_ : j ≤ n) [Fintype (Sheets (glK p n) (glHecke p n j))],
    ∀ x : LocalGL p n, (∑ s : Sheets (glK p n) (glHecke p n j),
      f (x * s.out.val * glHecke p n j)) = d j * f x}
  zero_mem' := ⟨fun _ _ => rfl,fun _ _ _ _ _ => by simp only [Pi.zero_apply,Finset.sum_const_zero,mul_zero]⟩
  add_mem' := by
    intro a b ha hb
    exact ⟨fun x k => congrArg₂ (· + ·) (ha.1 x k) (hb.1 x k),fun j lo hi inst x => by
      simp only [Pi.add_apply,Finset.sum_add_distrib,ha.2 j lo hi x,hb.2 j lo hi x,mul_add]⟩
  smul_mem' := by
    intro c a ha
    exact ⟨fun x k => congrArg (c * ·) (ha.1 x k),fun j lo hi inst x => by
      simp only [Pi.smul_apply,smul_eq_mul,← Finset.mul_sum,ha.2 j lo hi x]
      exact mul_left_comm _ _ _⟩

omit [NeZero n] in
theorem shift {f : H → ℂ} (h : f ∈ eigenspace p d n) (k : H) :
    (fun x => f (k*x)) ∈ eigenspace p d n := by
  constructor
  · intro x u
    dsimp only
    rw [← mul_assoc,h.1]
  intro j lo hi inst x
  simpa only [mul_assoc] using h.2 j lo hi (k*x)

def restrict (n : ℕ) : (LocalGL p n → ℂ) →ₗ[ℂ] (Sheets (glK p n) (glHecke p n (n-1)) → ℂ) where
  toFun f i := f (i.out.val * glHecke p n (n-1))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Signed changes are made inside the kernel of evaluation at the
parent, even when its multiplier is zero. -/
def pinned (n : ℕ) : Submodule ℂ (LocalGL p n → ℂ) where
  carrier := {f | f ∈ eigenspace p d n ∧ f 1 = 0}
  zero_mem' := ⟨Submodule.zero_mem _,rfl⟩
  add_mem' := fun hf hg => ⟨Submodule.add_mem _ hf.1 hg.1,by rw [Pi.add_apply,hf.2,hg.2,add_zero]⟩
  smul_mem' := fun a f hf => ⟨Submodule.smul_mem _ a hf.1,by rw [Pi.smul_apply,hf.2,smul_zero]⟩
abbrev image (n : ℕ) := (pinned p d n).map (restrict p n)

omit [NeZero n] in
theorem rotate (k : K) (v : D → ℂ) (h : v ∈ image p d n) :
    v ∘ (MulAction.toPermHom K D k) ∈ image p d n := by
  obtain ⟨f,hf,rfl⟩ := h
  have pin : (fun x => f (k.val*x)) ∈ pinned p d n := by
    refine ⟨shift p d hf.1 k.val,?_⟩
    have law := hf.1.1 1 k
    rw [one_mul] at law
    exact (congrArg f (mul_one _)).trans (law.trans hf.2)
  refine ⟨_,pin,?_⟩
  funext i
  obtain ⟨b,hb⟩ := column_action p k i
  change f (k.val * (i.out.val * Y)) = f ((k • i : D).out.val * Y)
  rw [hb,hf.1.1]

theorem fill (hn : 1 < n) (ne : p ≠ w)
    (spread : ∃ v ∈ image p d n, ∃ i j, v i ≠ v j)
    (u : D → ℂ) (zero : let _ := localSheetsGLFintype p n (n-1) (Nat.sub_le _ _)
      ∑ i, u i = 0) : u ∈ image p d n := by
  let _ := localSheetsGLFintype p n (n-1) (Nat.sub_le _ _)
  let r : HeckeConstraint n ∅ := ⟨p,Finset.notMem_empty _,localPi p,val_localPi p,1,le_rfl,NeZero.pos n,1⟩
  let t : HeckeConstraint n ∅ := ⟨p,Finset.notMem_empty _,localPi p,val_localPi p,n-1,
    Nat.le_sub_one_of_lt hn,Nat.sub_le _ _,1⟩
  let s : r.Sheet := QuotientGroup.mk (1 : K)
  obtain ⟨o,ho,uniq⟩ := single_return r t rfl rfl rfl s
  have loc (a : D) : localReturn p a ↔ a = o := by
    have eq : returnsTo r t s a ↔ localReturn p a := return_local p (Finset.notMem_empty p) hn s a
    rw [← eq]
    exact ⟨uniq _,fun e => e.symm ▸ ho⟩
  refine differences (image p d n) o ?_ ?_ spread u zero
  · intro i j
    obtain ⟨g,hg⟩ := transitive t i j
    exact ⟨_,hg,rotate p d (intAt p n g)⟩
  intro i j hi hj
  have pivot (a : D) (h : a ≠ o) :=
    (nonreturn_pivot r t rfl rfl rfl s a).mp (fun e => h (uniq a e))
  obtain ⟨k,stable,hk⟩ := nonreturn_orbit p w ∅ (Finset.notMem_empty _) ne hn i j (pivot i hi) (pivot j hj)
  obtain ⟨g,_,_,e⟩ := stable_inv p w ∅ stable
  have fixed : k • o = o := by
    apply (loc _).mp
    apply preserve_return p k⁻¹ (intAt p n g) e.symm
    rw [inv_smul_smul]
    exact (loc _).mpr rfl
  exact ⟨MulAction.toPermHom K D k,fixed,hk,rotate p d k⟩

omit [NeZero n] in
theorem permute (b : Fin n → ℂˣ) (hb : phiGL p b ∈ eigenspace p d n)
    (σ : Equiv.Perm (Fin n)) :
    ∃ a : Fin n → ℂˣ, phiGL p a ∈ eigenspace p d n ∧ ∀ i,
      (qNorm p : ℂ)^(n-1-i.val) * (a i : ℂ) =
      (qNorm p : ℂ)^(n-1-(σ i).val) * (b (σ i) : ℂ) := by
  let q := Units.mk0 (qNorm p : ℂ) (Nat.cast_ne_zero.mpr (qNorm_pos p).ne')
  let a := fun i : Fin n => (q^(n-1-i.val))⁻¹ * (q^(n-1-(σ i).val) * b (σ i))
  let root := fun (v : Fin n → ℂˣ) (i : Fin n) => (qNorm p : ℂ)^(n-1-i.val) * (v i : ℂ)
  have eq (i : Fin n) : root a i = root b (σ i) := by
    have h := congrArg (fun u : ℂˣ => u.val)
      (show q^(n-1-i.val) * a i = q^(n-1-(σ i).val) * b (σ i) from mul_inv_cancel_left _ _)
    simp only [Units.val_mul,Units.val_pow_eq_pow_val] at h
    exact h
  refine ⟨a,⟨phiGL_mul_K p a,?_⟩,eq⟩
  intro j lo hi inst g
  have poly := Equiv.prod_comp σ (fun i => Polynomial.X - Polynomial.C (root b i))
  simp_rw [← eq] at poly
  have E := congrArg (fun f : Polynomial ℂ => f.coeff (n-j)) poly
  rw [vieta_prod_X_sub_C _ _ hi,vieta_prod_X_sub_C _ _ hi] at E
  have sums := mul_left_cancel₀ (pow_ne_zero j (neg_ne_zero.mpr one_ne_zero)) E
  have law := hb.2 j lo hi 1
  rw [phiGL_hecke_eigen,phiGL_one,mul_one,mul_one,glHecke_eigen p n j hi] at law
  rw [phiGL_hecke_eigen,glHecke_eigen p n j hi]
  exact congrArg (· * phiGL p a g) ((congrArg (((qNorm p : ℂ) ^ j.choose 2)⁻¹ * ·) sums).trans law)

theorem varied (hn : 1 < n) (b : Fin n → ℂˣ) (hb : phiGL p b ∈ eigenspace p d n) :
    ∃ a : Fin n → ℂˣ, phiGL p a ∈ eigenspace p d n ∧ a 0 ≠ a (last n) := by
  by_cases e : b 0 = b (last n)
  · let σ := Equiv.swap (0 : Fin n) (last n)
    obtain ⟨a,h,eq⟩ := permute p d b hb σ
    refine ⟨a,h,fun flat => ?_⟩
    have hl := eq (last n)
    have hz := eq 0
    simp only [σ,Equiv.swap_apply_left,Equiv.swap_apply_right,last,Fin.val_zero,Nat.sub_zero,
      Nat.sub_self,pow_zero,one_mul] at hl hz
    change (a (last n) : ℂ) = (qNorm p : ℂ)^(n-1) * (b 0 : ℂ) at hl
    change (qNorm p : ℂ)^(n-1) * (a 0 : ℂ) = (b (last n) : ℂ) at hz
    rw [flat,hl,← e,← mul_assoc,← pow_add] at hz
    have bad := mul_right_cancel₀ (b 0).ne_zero (hz.trans (one_mul _).symm)
    have big : 1 < qNorm p := Scalar.Surface.cardinal_gt_one ℚ
      ⟨p.asIdeal,p.isMaximal⟩
    have num : qNorm p ^ (n-1+(n-1)) = 1 := by
      exact Nat.cast_injective (R:=ℂ) (by rw [Nat.cast_pow,Nat.cast_one]; exact bad)
    exact (one_lt_pow₀ big (Nat.ne_of_gt (Nat.add_pos_left (Nat.sub_pos_of_lt hn) _))).ne' num
  exact ⟨b,hb,e⟩

theorem diagonal_read (b : Fin n → ℂˣ) (i : Fin n) :
    ∃ a : D, restrict p n (phiGL p b) a * (b i : ℂ) = ∏ j, (b j : ℂ) := by
  let σ := Equiv.swap i (last n)
  let k := glPerm p σ
  let a : D := QuotientGroup.mk k
  have he : (a.out.val * Y)⁻¹ * (k.val * Y) ∈ K :=
    QuotientGroup.eq.mp (column_eq _ _ k)
  let t : K := ⟨_,he⟩
  have e : restrict p n (phiGL p b) a = phiGL p b (k.val * Y * k.val⁻¹) := by
    rw [← Subgroup.coe_inv,phiGL_mul_K p b _ k⁻¹]
    have h := phiGL_mul_K p b (a.out.val * Y) t
    change phiGL p b (a.out.val * Y * ((a.out.val * Y)⁻¹ * (k.val * Y))) = _ at h
    rw [mul_inv_cancel_left] at h
    exact h.symm
  refine ⟨a,?_⟩
  rw [e,perm_diag]
  let v := fun j => diagEntry p (n-1) (σ j)
  let z : glB p n := ⟨glDiag p v,by
    intro j l h
    exact Matrix.diagonal_apply_ne _ (ne_of_gt h)⟩
  have hz := phiGL_eq_of_decomp p b z 1
  rw [Subgroup.coe_one,mul_one] at hz
  rw [show glDiag p (fun j => diagEntry p (n-1) (σ j)) = z.val from rfl,hz]
  change (∏ j, (b j : ℂ) ^ ord p ((glDiag p v).val j j)) * _ = _
  have hi : (∏ j : Fin n, if j = i then (b i : ℂ) else 1) = (b i : ℂ) := by simp
  conv_lhs => rhs; rw [← hi]
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j _
  change (b j : ℂ) ^ ord p ((diagonal fun l => (v l).val) j j) * _ = _
  rw [Matrix.diagonal_apply_eq]
  by_cases h : j = i
  · subst j
    simp only [v,σ,Equiv.swap_apply_left,diagEntry,last,lt_self_iff_false,if_false,
      Units.val_one,ord_one,zpow_zero,if_true,one_mul]
  have hne : σ j ≠ last n := fun eq => h (σ.injective (eq.trans (Equiv.swap_apply_left _ _).symm))
  have lt : (σ j).val < n-1 := lt_of_le_of_ne (Nat.le_sub_one_of_lt (σ j).isLt)
    (fun eq => hne (Fin.ext eq))
  rw [if_neg h,mul_one,show v j = localPi p from if_pos lt,ord_localPi,zpow_one]


theorem fit (hn : 1 < n) (ne : p ≠ w)
    (b : Fin n → ℂˣ) (hb : phiGL p b ∈ eigenspace p d n)
    (u : D → ℂ) (z : ℂ) (total : let _ := localSheetsGLFintype p n (n-1) (Nat.sub_le _ _)
      ∑ i, u i = d (n-1) * z) :
    ∃ f ∈ eigenspace p d n, f 1 = z ∧ restrict p n f = u := by
  let _ := localSheetsGLFintype p n (n-1) (Nat.sub_le _ _)
  obtain ⟨a,ha,neA⟩ := varied p d hn b hb
  let v := restrict p n (phiGL p a)
  obtain ⟨i,hi⟩ := diagonal_read p a 0
  obtain ⟨j,hj⟩ := diagonal_read p a (last n)
  have diff : v i ≠ v j := by
    have nv : v i ≠ 0 := phiGL_ne_zero p a _
    intro e
    apply neA
    apply Units.ext
    apply mul_left_cancel₀ nv
    exact (show v i * (a 0 : ℂ) = _ from hi).trans (hj.symm.trans (congrArg (· * (a (last n) : ℂ)) e.symm))
  have sum := ha.2 (n-1) (Nat.le_sub_one_of_lt hn) (Nat.sub_le _ _) 1
  simp only [one_mul,phiGL_one,mul_one] at sum
  have zero : ∑ i, (u - z • v) i = 0 := by
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_sub_distrib,← Finset.mul_sum]
    rw [total,show ∑ i, v i = d (n-1) from sum,mul_comm,sub_self]
  let k := j.out * i.out⁻¹
  have hit : k • i = j := by
    calc
      _ = (QuotientGroup.mk (k * i.out) : D) :=
        congrArg (fun x : D => k • x) (Quotient.out_eq' i).symm
      _ = j := by rw [show k * i.out = j.out from inv_mul_cancel_right _ _]; exact Quotient.out_eq' j
  let h := phiGL p a - (fun x => phiGL p a (k.val*x))
  have pin : h ∈ pinned p d n := by
    refine ⟨(eigenspace p d n).sub_mem ha (shift p d ha k.val),?_⟩
    have e := phiGL_mul_K p a 1 k
    rw [one_mul] at e
    change phiGL p a 1 - phiGL p a (k.val*1) = 0
    rw [mul_one,e,sub_self]
  let A := restrict p n h
  have nz : A i ≠ 0 := by
    obtain ⟨l,hl⟩ := column_action p k i
    change phiGL p a (i.out.val * Y) - phiGL p a (k.val * (i.out.val * Y)) ≠ 0
    rw [hl,hit,phiGL_mul_K]
    exact sub_ne_zero.mpr diff
  have sumA := pin.1.2 (n-1) (Nat.le_sub_one_of_lt hn) (Nat.sub_le _ _) 1
  simp only [one_mul,pin.2,mul_zero] at sumA
  obtain ⟨j',ne'⟩ : ∃ j', A i ≠ A j' := by
    by_contra bad
    have flat (l : D) : A l = A i := (Classical.byContradiction (fun e => bad ⟨l,e⟩)).symm
    change ∑ l, A l = 0 at sumA
    simp_rw [flat] at sumA
    rw [Finset.sum_const,nsmul_eq_mul] at sumA
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (Finset.card_pos.mpr
      (show (Finset.univ : Finset D).Nonempty from ⟨i,Finset.mem_univ _⟩)).ne') nz sumA
  obtain ⟨g,hg,eq⟩ := fill w p d hn ne ⟨A,⟨_,pin,rfl⟩,i,j',ne'⟩ _ zero
  refine ⟨g + z • phiGL p a, (eigenspace p d n).add_mem hg.1
    ((eigenspace p d n).smul_mem _ ha),?_,?_⟩
  · rw [Pi.add_apply,hg.2,Pi.smul_apply,phiGL_one,smul_eq_mul,mul_one,zero_add]
  rw [map_add,map_smul,eq,sub_add_cancel]


open FullHistory.HeckeGame Preselect
theorem parent (hp : p ∉ S) (hn : 1 < n) :
    FullHistory.HeckeGame.Reached w ∅ S (matrixAt p (Y⁻¹)) ∧
    ∀ h : K, FullHistory.HeckeGame.Reached w ∅ S (matrixAt p (Y⁻¹ * (h.val * Y))) := by
  let r : Rows := ⟨p,hp,localPi p,val_localPi p,1,le_rfl,NeZero.pos n,1⟩
  let t : CentralStep n S :=
    ⟨⟨p,hp,localPi p,val_localPi p,n,NeZero.pos n,le_rfl,1⟩,rfl⟩
  let X := glHecke p n 1
  let C := glHecke p n n
  obtain ⟨k,l,e⟩ := reverse_local (n:=n) p
  obtain ⟨s,u,hu⟩ := track_column r l k
  let path : List Addr := [⟨r,s⟩]
  have hx : endAtPath path = point r s := one_mul _
  have reach : FullHistory.HeckeGame.Reached w ∅ S (point r s) := by
    rw [← hx]
    exact .target (.path path ⟨List.nodup_singleton _,fun _ _ => Finset.notMem_empty _⟩)
  have loc : Y⁻¹ = l.val * X * k.val * C⁻¹ := by
    have rel : X = l.val⁻¹ * Y⁻¹ * k.val⁻¹ * C := by
      have eq := congrArg Inv.inv e
      simp only [_root_.mul_inv_rev,inv_inv,← mul_assoc] at eq
      exact eq
    have comm : C * k.val = k.val * C :=
      (Subgroup.mem_center_iff.mp (central_matrix p n) _).symm
    rw [rel,mul_assoc _ _ k.val,mul_assoc _ C k.val,comm,← mul_assoc _ k.val C,inv_mul_cancel_right,
      ← mul_assoc _ _ C,mul_inv_cancel_right,mul_inv_cancel_left]
  have e' : travel [t] = matrixAt p C := by rw [travel,List.map_singleton,List.prod_singleton]; rfl
  have comm : u.val * (matrixAt p C)⁻¹ = (matrixAt p C)⁻¹ * u.val :=
    (show Commute u.val (matrixAt p C) from (move_central t u.val).symm).inv_right.eq
  have eq : matrixAt p (Y⁻¹) = point r s * (travel [t])⁻¹ * u.val := by
    rw [loc,map_mul,map_inv,e']
    have eq₁ : matrixAt p (l.val * X * k.val) = point r s * u.val := hu
    rw [eq₁,mul_assoc,comm,← mul_assoc]
  refine ⟨by rw [eq]; exact .link reach (.orbit _ _ (on_orbit w _ _ _)),?_⟩
  intro h
  let q : Rows := ⟨p,hp,localPi p,val_localPi p,n-1,Nat.le_sub_one_of_lt hn,Nat.sub_le _ _,1⟩
  obtain ⟨j,v,hj⟩ := turn_good q u h
  have hit : FullHistory.HeckeGame.Reached w ∅ S (point r s * point q j) := by
    have target := Target.child (w:=w) (F:=∅) [] r q rfl rfl rfl s j
      ⟨List.nodup_singleton _,fun _ _ => Finset.notMem_empty _⟩
    rw [endAtPath,one_mul] at target
    exact .target target
  have mh : matrixAt p h.val ∈ goodMoves n S :=
    Subgroup.subset_closure ⟨p,hp,_,by rw [compact_eq]; exact h.property,rfl⟩
  let v' := v * (⟨_,mh⟩ : goodMoves n S)
  have prod : u.val * matrixAt p (h.val * Y) = point q j * v'.val := by
    have aux : matrixAt p (h.val * Y) = rotateStep q h * matrixAt p h.val := by
      change _ = matrixAt p (h.val * Y * h.val⁻¹) * matrixAt p h.val
      rw [← map_mul,inv_mul_cancel_right]
    rw [aux,← mul_assoc,hj,mul_assoc]
    rfl
  have comm' : (travel [t])⁻¹ * point q j = point q j * (travel [t])⁻¹ :=
    (show Commute (travel [t]) (point q j) from travel_central _ _).inv_left.eq
  have fin : matrixAt p (Y⁻¹ * (h.val * Y)) =
      (point r s * point q j) * (travel [t])⁻¹ * v'.val := by
    rw [map_mul,eq,mul_assoc _ u.val,prod,← mul_assoc _ (point q j),
      mul_assoc (point r s) _ (point q j),comm',← mul_assoc (point r s)]
  rw [fin]
  exact .link hit (.orbit _ _ (on_orbit w _ _ _))

structure Kernel (p : P) (n : ℕ) where
  read : LocalGL p n → ℂ
  unit : read 1 = 1
  fixed : ∀ x (k : glK p n), read (x*k.val) = read x

def Measured (f : G → ℂ) (b : Kernel p n) : Prop :=
  b.read (Y⁻¹) = f (matrixAt p (Y⁻¹)) ∧
  ∀ k : K, b.read (Y⁻¹ * (k.val * Y)) = f (matrixAt p (Y⁻¹ * (k.val * Y)))

theorem calibrate (hn : 1 < n) (ne : p ≠ w)
    (b : Fin n → ℂˣ) (hb : phiGL p b ∈ eigenspace p d n)
    (f : G → ℂ) (one : f 1 = 1) (ur : IsUnramified p f)
    (total : let _ := localSheetsGLFintype p n (n-1) (Nat.sub_le _ _)
      ∑ i : D, f (matrixAt p (Y⁻¹ * (i.out.val * Y))) = d (n-1) * f (matrixAt p (Y⁻¹))) :
    ∃ v : Kernel p n, v.read ∈ eigenspace p d n ∧ Measured p f v := by
  obtain ⟨h,hh,parentVal,table⟩ := fit w p d hn ne b hb _ _ total
  let v := fun g => h (Y * g)
  have hv : v ∈ eigenspace p d n := shift p d hh Y
  have matchK (k : K) : v (Y⁻¹ * (k.val * Y)) = f (matrixAt p (Y⁻¹ * (k.val * Y))) := by
    let i : D := QuotientGroup.mk k
    let A := i.out.val * Y
    let t : K := ⟨A⁻¹ * (k.val * Y),QuotientGroup.eq.mp (column_eq _ _ k)⟩
    have step : k.val * Y = A * t.val := (mul_inv_cancel_left _ _).symm
    have atI : h A = f (matrixAt p (Y⁻¹ * A)) := congrFun table i
    unfold v
    rw [mul_inv_cancel_left,step,hh.1,atI,← mul_assoc Y⁻¹ A t.val,map_mul (matrixAt p) _ t.val,
      ur t.val (by rw [compact_eq]; exact t.property)]
  have norm := matchK 1
  rw [Subgroup.coe_one,one_mul,inv_mul_cancel,map_one,one] at norm
  refine ⟨⟨v,norm,hv.1⟩,hv,?_,matchK⟩
  change h (Y * Y⁻¹) = _
  rw [mul_inv_cancel]; exact parentVal

#print axioms calibrate
end SheetSpan
end Individual
end
end Foundations.NumberTheory.AbelianSurfaces.CyclicCut
