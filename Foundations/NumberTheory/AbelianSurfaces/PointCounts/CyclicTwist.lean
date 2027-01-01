import Foundations.NumberTheory.AbelianSurfaces.PointCounts.CyclicDegree

namespace Foundations.NumberTheory.AbelianSurfaces.CyclicCut
open LocalHecke Matrix PointCounts.GlobalGLn PointCounts.GLOrbitTransport
open PointCounts.GlobalGLn.Challenge ATG ATG.Phase Scalar.Places Scalar.Betti
open Foundations.Logic.Survival NumberField RamanujanBound.Statement MeasureTheory
open scoped Classical NumberField.AdeleRing
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
variable {n : ℕ} {S : Finset LocalHecke.Prime}
local notation "Rows" => HeckeConstraint n S
local notation "Steps" => List (CentralStep n S)
local notation "G" => GL (Fin n) 𝔸[ℚ]
local notation "P" => LocalHecke.Prime

theorem weighted (φ : space n) (f : ℝ → ℂ) (c : Continuous f)
    (b : ∃ B, ∀ z, ‖f z‖ ≤ B) :
    (fun g => f (ht g) * φ.val g) ∈ space n := by
  obtain ⟨cont,⟨C,bound⟩,left,cusp⟩ := φ.property
  obtain ⟨B,hB⟩ := b
  refine ⟨(c.comp ht_cont).mul cont,⟨B*C,fun g => ?_⟩,fun γ g => ?_,?_⟩
  · rw [norm_mul]
    exact mul_le_mul (hB _) (bound _) (norm_nonneg _) ((norm_nonneg _).trans (hB 0))
  · dsimp only; rw [ht_mul,ht_rat,one_mul,left]
  intro meas borel μ haar k lo hi g
  simp only [ht_mul,ht_unip,one_mul]
  rw [integral_const_mul,cusp μ k lo hi g,mul_zero]

def sheetsAt (g : G) (r : Rows) (s : r.Sheet) :=
  g * matrixAt r.p (s.out.val * glHecke r.p n r.j)

def sites (g : G) : List Rows → Finset G
  | [] => {g}
  | r::rs =>
    let _ := localSheetsGLFintype r.p n r.j r.hj
    Finset.univ.biUnion (fun s : r.Sheet => sites (sheetsAt g r s) rs)
termination_by rs => rs.length

theorem sites_arch (g : G) (rs : List Rows) (h : arch n g = 1) :
    ∀ z ∈ sites g rs, arch n z = 1 := by
  induction rs generalizing g with
  | nil =>
    rw [sites]
    exact fun _ hz => (Finset.mem_singleton.mp hz).symm ▸ h
  | cons r rs ih =>
    intro z hz
    rw [sites] at hz
    obtain ⟨s,_,e⟩ := Finset.mem_biUnion.mp hz
    exact ih (sheetsAt g r s) (by rw [sheetsAt,map_mul,h,arch_one,one_mul]) z e

variable (t : P → ℂˣ)

def scaleWord (rs : List Rows) : ℂˣ := (rs.map (fun r => t r.p ^ r.j)).prod

theorem weighted_word (g : G) (rs : List Rows) (φ ψ : space n)
    (h : ∀ z ∈ sites g rs, ψ.val z = (factor t z : ℂ) * φ.val z) :
    (word rs ψ).val g =
      (factor t g : ℂ) * (scaleWord t rs : ℂ) * (word rs φ).val g := by
  induction rs generalizing g with
  | nil =>
    change ψ.val g = (factor t g : ℂ) * ((1:ℂˣ):ℂ) * φ.val g
    rw [Units.val_one,mul_one]
    exact h _ (by rw [sites]; exact Finset.mem_singleton_self _)
  | cons r rs ih =>
    let _ := localSheetsGLFintype r.p n r.j r.hj
    rw [word,LinearMap.comp_apply,LinearMap.comp_apply,read_sheets,read_sheets,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s _
    have h' := ih (sheetsAt g r s) (fun z hz => h z (by
      rw [sites]; exact Finset.mem_biUnion.mpr ⟨s,Finset.mem_univ _,hz⟩))
    unfold sheetsAt at h'
    rw [factor_mul,factor_sheet] at h'
    rw [h']
    simp only [scaleWord,List.map_cons,List.prod_cons,Units.val_mul,mul_assoc]

theorem move_factor (r : CentralStep n S) :
    factor t (move r) = t r.val.p ^ r.val.j := by
  have h := factor_sheet t r.val 1
  rw [Subgroup.coe_one,one_mul,r.property] at h
  unfold move
  rw [r.property]
  exact h

theorem travel_factor (a : Steps) :
    factor t (travel a) = scaleWord t (a.map Subtype.val) := by
  induction a with
  | nil => exact factor_one t
  | cons r rs ih =>
    change factor t (move r * travel rs) = _
    rw [factor_mul,move_factor,ih]
    rfl

theorem travel_arch (a : Steps) : arch n (travel a)⁻¹ = 1 := by
  rw [map_inv,inv_eq_one]
  induction a with
  | nil => exact map_one _
  | cons r rs ih =>
    change arch n (move r * travel rs) = _
    rw [map_mul,move,arch_one,ih,one_mul]

def rescale (α : P → Fin n → ℂ) (p : P) (i : Fin n) := (t p : ℂ) * α p i

theorem expected_rescale (α : P → Fin n → ℂ) (r : Rows) :
    r.expected (rescale t α) = ((t r.p ^ r.j : ℂˣ) : ℂ) * r.expected α := by
  rw [HeckeConstraint.expected,HeckeConstraint.expected,Units.val_pow_eq_pow_val,mul_left_comm]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [show (∏ i ∈ s, rescale t α r.p i) =
      ∏ i ∈ s, (t r.p : ℂ) * α r.p i from rfl, Finset.prod_mul_distrib,Finset.prod_const,
      (Finset.mem_powersetCard.mp hs).2]

theorem profile_rescale (α : P → Fin n → ℂ) (rs : List Rows) :
    profile (rescale t α) rs = (scaleWord t rs : ℂ) * profile α rs := by
  induction rs with
  | nil => exact (one_mul (1:ℂ)).symm
  | cons r rs ih =>
    change r.expected (rescale t α) * profile (rescale t α) rs = _
    rw [expected_rescale,ih,mul_mul_mul_comm]
    rfl

def Samples (S : Finset P) (α : P → Fin n → ℂ) : Prop :=
  ∀ (A : Finset (List (CentralStep n S))) (F : Finset (List (HeckeConstraint n S))),
    ∃ φ : space n, IsCuspForm φ.val ∧ φ.val 1 = 1 ∧
      (∀ p ∉ S, IsUnramified p φ.val) ∧
      ∀ a ∈ A, ∀ rs ∈ F, (word rs φ).val (travel a)⁻¹ = profile α rs / weight α a

theorem twisted_samples (α : P → Fin n → ℂ) (live : Samples S α) :
    Samples S (rescale t α) := by
  intro A F
  obtain ⟨φ,_,one,good,read⟩ := live A F
  let E := insert (1:G) ((A ×ˢ F).biUnion (fun z => sites (travel z.1)⁻¹ z.2))
  have archE (g : G) (hg : g ∈ E) : arch n g = 1 := by
    rcases Finset.mem_insert.mp hg with e | h
    · rw [e,map_one]
    obtain ⟨⟨a,rs⟩,_,ha⟩ := Finset.mem_biUnion.mp h
    exact sites_arch _ _ (travel_arch a) _ ha
  obtain ⟨f,cont,bd,exactF⟩ := interpolate t E archE
  let ψ : space n := ⟨_,weighted φ f cont bd⟩
  have norm : ψ.val 1 = 1 := by
    change f (ht (1:G)) * φ.val 1 = 1
    rw [exactF _ (Finset.mem_insert_self _ _),factor_one,Units.val_one,one,one_mul]
  obtain ⟨c,b,l,z⟩ := ψ.property
  refine ⟨ψ,⟨fun dead => one_ne_zero (norm.symm.trans (congrFun dead 1)),c,b,l,z⟩,norm,?_,?_⟩
  · intro p hp k hk g
    change f (ht (g * matrixAt p k)) * φ.val (g * matrixAt p k) = _
    rw [good p hp k hk,ht_mul,ht_away p k hk,mul_one]
  intro a ha rs hr
  have h (g : G) (hg : g ∈ sites (travel a)⁻¹ rs) :
      ψ.val g = (factor t g : ℂ) * φ.val g := by
    have mem : g ∈ E := Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
      ⟨(a,rs),Finset.mem_product.mpr ⟨ha,hr⟩,hg⟩)
    exact congrArg (· * φ.val g) (exactF g mem)
  rw [weighted_word t _ _ _ _ h,read a ha rs hr,factor_inv,travel_factor,
    profile_rescale,Units.val_inv_eq_inv_val]
  unfold weight
  rw [profile_rescale]
  simp only [div_eq_mul_inv,mul_inv,mul_assoc,mul_left_comm,mul_comm]

theorem choose_centre [NeZero n] (w : P) (hw : w ∈ S) (target : P → ℂˣ) :
    ∃ β : P → Fin n → ℂ, Samples S β ∧
      ∀ r : Rows, r.j = n → r.expected β = (target r.p : ℂ) := by
  obtain ⟨α,nz,live⟩ := signed_samples (n:=n) w hw
  let prod (p : P) := ∏ i, α p i
  have reg (p : P) (hp : p ∉ S) : prod p ≠ 0 := by
    let r : Rows := ⟨p,hp,localPi p,val_localPi p,n,NeZero.pos n,le_rfl,1⟩
    exact (top_product r rfl α).symm.trans_ne (nz r rfl)
  have root (p : P) : ∃ u : ℂˣ, p ∉ S → (u : ℂ)^n * prod p = target p := by
    by_cases hp : p ∈ S
    · exact ⟨1,fun no => (no hp).elim⟩
    obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq ((target p : ℂ) / prod p) (NeZero.pos n)
    have zne : z ≠ 0 := by
      intro zero
      rw [zero,zero_pow (NeZero.ne n)] at hz
      exact div_ne_zero (target p).ne_zero (reg p hp) hz.symm
    exact ⟨Units.mk0 z zne,fun _ => (eq_div_iff (reg p hp)).mp hz⟩
  choose u eq using root
  refine ⟨rescale u α,twisted_samples u α live,fun r hr => ?_⟩
  rw [expected_rescale,top_product r hr,hr,Units.val_pow_eq_pow_val]
  exact eq r.p r.hp

#print axioms choose_centre
end
end Foundations.NumberTheory.AbelianSurfaces.CyclicCut
