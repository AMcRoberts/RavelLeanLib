import Foundations.NumberTheory.AbelianSurfaces.PointCounts.CyclicLocalTypes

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

open MeasureTheory
namespace Cancellation

variable {Y I : Type} [AddCommGroup Y] (a : I → Y) (s : I → ℂ)

def difference (i : I) : Module.End ℂ (Y → ℂ) where
  toFun f z := f (a i + z) - s i * f z
  map_add' f h := funext fun z => by
    simp only [Pi.add_apply,mul_add]
    exact add_sub_add_comm _ _ _ _
  map_smul' c f := funext fun z => by
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sub,mul_left_comm]

def product : List I → Module.End ℂ (Y → ℂ)
  | [] => LinearMap.id
  | i :: rest => (difference a s i).comp (product rest)

theorem preserves (i : I) (f : Y → ℂ) (h : ∀ z, f (a i + z) = f z * s i)
    (l : List I) (z : Y) :
    product a s l f (a i + z) = product a s l f z * s i := by
  induction l generalizing z with
  | nil => exact h z
  | cons j l ih =>
    change product a s l f (a j + (a i + z)) - s j * product a s l f (a i + z) =
      (product a s l f (a j + z) - s j * product a s l f z) * s i
    rw [add_left_comm,ih,ih,sub_mul,mul_assoc]

theorem zero (i : I) (f : Y → ℂ) (h : ∀ z, f (a i + z) = f z * s i)
    (l : List I) (mem : i ∈ l) : product a s l f = 0 := by
  induction l with
  | nil => exact (List.not_mem_nil mem).elim
  | cons j l ih =>
    rw [product,LinearMap.comp_apply]
    rcases List.mem_cons.mp mem with e | e
    · subst j
      funext z
      exact sub_eq_zero.mpr ((preserves a s i f h l z).trans (mul_comm _ _))
    rw [ih e,map_zero]

theorem through_reader (l : List I) (ρ : Reader) (f : ℕ → Y → ℂ) (z : Y) :
    product a s l (fun y => ρ.L (fun m => f m y)) z =
      ρ.L (fun m => product a s l (f m) z) := by
  induction l generalizing z with
  | nil => rfl
  | cons i l ih =>
    let F := product a s l (fun y => ρ.L (fun m => f m y))
    let p := fun m => product a s l (f m) (a i+z)
    let q := fun m => product a s l (f m) z
    change F (a i+z) - s i * F z = ρ.L (p - s i • q)
    rw [map_sub,map_smul,smul_eq_mul]
    exact congrArg₂ (· - ·) (ih _) (congrArg (s i * ·) (ih _))

theorem cancels [MeasurableSpace Y] [MeasurableAdd₂ Y]
    (μ : Measure Y) [μ.IsAddLeftInvariant] (ne : ∀ i, s i ≠ 1)
    (f : Y → ℂ) (l : List I) (van : product a s l f = 0) :
    ∫ z, f z ∂μ = 0 := by
  by_cases hf : Integrable f μ
  · suffices aux : ∀ t : List I, Integrable (product a s t f) μ ∧
        ((∫ z, product a s t f z ∂μ) = 0 → ∫ z, f z ∂μ = 0) from
      (aux l).2 (by rw [van]; exact integral_zero _ _)
    intro t
    induction t with
    | nil => exact ⟨hf,id⟩
    | cons i t ih =>
      let F := product a s t f
      have hF : Integrable F μ := ih.1
      refine ⟨(hF.comp_add_left (a i)).sub (hF.const_mul (s i)),?_⟩
      intro h
      change (∫ z, F (a i+z) - s i * F z ∂μ) = 0 at h
      rw [integral_sub (hF.comp_add_left (a i)) (hF.const_mul (s i)),
        integral_add_left_eq_self,integral_const_mul] at h
      have e := (sub_eq_zero.mp h).symm
      have k : (s i - 1) * (∫ z, F z ∂μ) = 0 := by rw [sub_mul,e,one_mul,sub_self]
      exact ih.2 ((mul_eq_zero.mp k).resolve_left (sub_ne_zero.mpr (ne i)))
  exact integral_undef hf
end Cancellation

open private unipotent_add_mat from Foundations.NumberTheory.AbelianSurfaces.PointCounts.GLOrbitTransport
local notation "Y" => (Fin n → Fin n → AdeleClass ℚ)
local notation "Params" => (Fin n → Fin n → 𝔸[ℚ])

def sectionAt (k : ℕ) (g : G) (f : G → ℂ) (z : Y) :=
  f (unipotent k (fun i j => (z i j).out) * g)

def classOf (x : Params) : Y := fun i j => QuotientAddGroup.mk (x i j)

omit [NeZero n] in
theorem class_shift (g : G) (k : ℕ) (x : Params) (z : Y) :
    ∃ γ : GL (Fin n) ℚ, unipotent k (fun i j => ((classOf x + z) i j).out) * g =
      ratAdele n γ * (unipotent k (fun i j => (z i j).out) * unipotent k x * g) := by
  let m := classOf x
  change ∃ γ, unipotent k (fun i j => ((m+z) i j).out) * g = _
  rw [add_comm m z]
  let a := fun i j => ((z+m) i j).out
  let b := fun i j => (z i j).out + x i j
  have hq (i j:Fin n) : ∃ q:ℚ, a i j = algebraMap ℚ 𝔸[ℚ] q + b i j := by
    have rep (y:AdeleClass ℚ) : (QuotientAddGroup.mk y.out : AdeleClass ℚ) = y :=
      Quotient.out_eq' _
    have same : (QuotientAddGroup.mk (b i j):AdeleClass ℚ) = QuotientAddGroup.mk (a i j) := by
      unfold b a
      rw [QuotientAddGroup.mk_add,rep,rep]
      rfl
    obtain ⟨q,hq⟩ := QuotientAddGroup.eq.mp same
    have sub : a i j - b i j = algebraMap ℚ 𝔸[ℚ] q := by
      rw [sub_eq_add_neg,add_comm]
      exact hq.symm
    exact ⟨q,by rw [← sub,sub_add_cancel]⟩
  choose q hq using hq
  have hy : a = fun i j => algebraMap ℚ 𝔸[ℚ] (q i j) + b i j := funext fun i => funext (hq i)
  have hrat : unipotent k (fun i j => algebraMap ℚ 𝔸[ℚ] (q i j)) =
      ratAdele n (unipotent k q) := (ATG.Phase.unip_map (algebraMap ℚ 𝔸[ℚ]) k q).symm
  refine ⟨unipotent k q,?_⟩
  change unipotent k a * g = _
  rw [hy,unipotent_add_mat,hrat,mul_assoc]
  unfold b
  rw [unipotent_add_mat]

theorem add_section (g : G) (k : ℕ) (x : Params) (z : Y) :
    sectionAt k g (form w) (classOf x + z) =
      form w (unipotent k (fun i j => (z i j).out) * unipotent k x * g) := by
  obtain ⟨γ,h⟩ := class_shift g k x z
  rw [sectionAt,h,(form_laws w (n:=n)).2.2.2.1]

def LocalSteps (g : G) (k : ℕ) (a : LocalTypes w n → Y) :=
  ∀ i, ∃ (x : Params) (y : LocalGL w n), a i = classOf x ∧
    unipotent k x * g = g * matrixAt w y

theorem local_product (g : G) (k : ℕ) (lo : 0 < k) (hi : k < n) :
    ∃ (a : LocalTypes w n → Y) (s : LocalTypes w n → ℂ) (l : List (LocalTypes w n)),
      (∀ i, s i ≠ 1) ∧ LocalSteps w g k a ∧
      ∀ t : G, pr w t ∈ glK w n →
      Cancellation.product a s l (sectionAt k (g*t) (form w)) = 0 := by
  let _ := (finite_local w n).fintype
  obtain ⟨x,s,ne,supported,h⟩ := uniform_types w g k lo hi
  refine ⟨fun i => classOf (x i),s,Finset.univ.toList,ne,?_,fun t ht => ?_⟩
  · intro i
    obtain ⟨y,hy⟩ := supported i
    refine ⟨x i,(pr w g)⁻¹ * (y * pr w g),rfl,?_⟩
    rw [hy]
    apply joint
    · rw [map_mul,map_mul,arch_one,arch_one,one_mul,mul_one]
    rw [map_mul,map_mul,matrix_at,matrix_at]
    apply finite_slide
    rw [pr,mul_inv_cancel_left]
  obtain ⟨i,e⟩ := h t ht
  apply Cancellation.zero _ _ i _ _ _ (Finset.mem_toList.mpr (Finset.mem_univ i))
  intro z
  rw [add_section]
  have eq := e (fun i j => (z i j).out)
  rw [mul_assoc _ g t,mul_assoc (unipotent k _) g t] at eq
  exact eq

theorem common_product (g : G) (k : ℕ) (lo : 0 < k) (hi : k < n) :
    ∃ (a : LocalTypes w n → Y) (s : LocalTypes w n → ℂ) (l : List (LocalTypes w n)),
      (∀ i, s i ≠ 1) ∧
      ∀ t : G, pr w t ∈ glK w n →
      Cancellation.product a s l (sectionAt k (g*t) (form w)) = 0 := by
  obtain ⟨a,s,l,ne,_,kill⟩ := local_product w g k lo hi
  exact ⟨a,s,l,ne,kill⟩

omit [NeZero n] in
theorem good_product {a b : G} (ha : pr w a ∈ glK w n) (hb : pr w b ∈ glK w n) :
    pr w (a*b) ∈ glK w n := by
  unfold pr
  rw [map_mul,map_mul]
  exact (glK w n).mul_mem ha hb

open private archEmbed finite_archEmbed from Foundations.NumberTheory.AbelianSurfaces.PointCounts.GLOrbitTransport

omit [NeZero n] in
theorem normal_good (g : G) : pr w (normal w g) ∈ glK w n := by
  rw [pr,normal,map_mul,finite_archEmbed,one_mul,matrix_at,projGLAt_embedGLAt_same]
  unfold pr cleared
  rw [map_mul (finite n),finite_ratAdele]
  exact intFactor_spec _ w

def killed (k : ℕ) (g : G) (D : Module.End ℂ (Y → ℂ)) : Submodule ℂ ↥(space n) where
  carrier := {φ | ∀ t : G, pr w t ∈ glK w n → D (sectionAt k (g*t) φ.val) = 0}
  zero_mem' := fun t _ => map_zero _
  add_mem' := by
    intro φ ψ hφ hψ t ht
    change D (sectionAt k (g*t) φ.val + sectionAt k (g*t) ψ.val) = 0
    rw [map_add,hφ t ht,hψ t ht,add_zero]
  smul_mem' := by
    intro c φ hφ t ht
    change D (c • sectionAt k (g*t) φ.val) = 0
    rw [map_smul,hφ t ht,smul_zero]

omit [NeZero n] in
theorem shifted_killed {φ : space n} {D : Module.End ℂ (Y → ℂ)} {k : ℕ} {g : G}
    (h : φ ∈ killed w k g D) (u : G) (hu : pr w u ∈ glK w n) :
    transport u φ ∈ killed w k g D := by
  intro t ht
  have e : sectionAt k (g*t) (transport u φ).val = sectionAt k (g*(t*u)) φ.val := by
    funext z
    let x := unipotent k (fun i j => (z i j).out)
    change φ.val (x*(g*t)*u) = φ.val (x*(g*(t*u)))
    rw [mul_assoc x,mul_assoc g]
  rw [e]
  exact h _ (good_product w ht hu)

omit [NeZero n] in
theorem radial_killed {φ : space n} {D : Module.End ℂ (Y → ℂ)} {k : ℕ} {g : G}
    (h : φ ∈ killed w k g D) : radial φ ∈ killed w k g D := by
  intro t ht
  let u := dilation n (radius (g*t))⁻¹
  have hu : pr w u ∈ glK w n := by
    rw [pr,show u = archEmbed _ from rfl,finite_archEmbed,map_one]
    exact (glK w n).one_mem
  have e : sectionAt k (g*t) (radial φ).val = sectionAt k (g*t) (transport u φ).val := by
    funext z
    let x := unipotent k (fun i j => (z i j).out)
    change φ.val (x * (g*t) * dilation n (radius (x*(g*t)))⁻¹) = φ.val (x * (g*t) * u)
    rw [radius_mul x,radius_one (ht_unip k _),one_mul]
  rw [e]
  exact shifted_killed w h u hu t ht

theorem source_killed (hn : 1 < n) {D : Module.End ℂ (Y → ℂ)} {k : ℕ} {g : G}
    (h : seed w ∈ killed w k g D) : source w n ∈ killed w k g D := by
  rw [source,dif_pos hn]
  apply radial_killed w
  let _ := (finite_orbit w hn).fintype
  unfold packet
  apply Submodule.sum_mem
  intro x _
  obtain ⟨u,e⟩ := x.property
  rw [← e]
  apply shifted_killed w h (placeUnit w n u)
  change projGLAt n w (finite n (matrixAt w (unitAt w n u))) ∈ _
  rw [matrix_at,projGLAt_embedGLAt_same]
  exact unitAt_mem w u

theorem corrected_killed (hn : 1 < n) {D : Module.End ℂ (Y → ℂ)} {k : ℕ} {g : G}
    (h : seed w ∈ killed w k g D) (m : ℕ) (c : Sites n) :
    corrected w S m c ∈ killed w k g D := by
  have src := source_killed w hn h
  have kids : blend w c (source w n) ∈ killed w k g D := by
    simp only [blend,Finsupp.sum,LinearMap.sum_apply,LinearMap.smul_apply]
    exact Submodule.sum_mem _ (fun a _ => Submodule.smul_mem _ _
      (shifted_killed w src _ (normal_good w a)))
  unfold corrected
  apply Submodule.add_mem _ src
  simp only [meanOp,total,LinearMap.smul_apply,LinearMap.sum_apply]
  apply Submodule.smul_mem
  apply Submodule.sum_mem
  intro a _
  exact shifted_killed w (Submodule.sub_mem _ kids src) _ (shift_integral _ w)

open private secondCountableAdele from Foundations.NumberTheory.AbelianSurfaces.PointCounts.GLOrbitTransport

def FiniteCancellation (f : G → ℂ) :=
  ∀ k, 0 < k → k < n → ∀ g : G,
    ∃ (a : LocalTypes w n → Y) (s : LocalTypes w n → ℂ) (l : List (LocalTypes w n)),
      (∀ i, s i ≠ 1) ∧ Cancellation.product a s l (sectionAt k g f) = 0

theorem corrected_cancellation (c : ℕ → Sites n) (ρ : Reader) :
    FiniteCancellation w (ρ.field (fun m => corrected w S m (c m))) := by
  intro k lo hi g
  obtain ⟨a,s,neList,ne,kill⟩ := common_product w g k lo hi
  let D := Cancellation.product a s neList
  let φ (m : ℕ) := corrected w S m (c m)
  have van (m : ℕ) : D (sectionAt k g (φ m).val) = 0 := by
    have h : seed w ∈ killed w k g D := kill
    have one : pr w (1:G) ∈ glK w n := by
      rw [pr,map_one,map_one]
      exact (glK w n).one_mem
    have e := corrected_killed (S:=S) w (lt_of_le_of_lt lo hi) h m (c m) 1 one
    rw [mul_one] at e
    exact e
  refine ⟨a,s,neList,ne,?_⟩
  funext z
  have e := Cancellation.through_reader a s neList ρ (fun m => sectionAt k g (φ m).val) z
  refine e.trans ?_
  change ρ.L (fun m => D (sectionAt k g (φ m).val) z) = 0
  simp only [van,Pi.zero_apply]
  exact map_zero ρ.L

theorem corrected_cuspidal (c : ℕ → Sites n) (ρ : Reader) :
    IsCuspidal (ρ.field (fun m => corrected w S m (c m))) := by
  intro meas borel μ haar k lo hi g
  let _ : SecondCountableTopology (AdeleClass ℚ) := secondCountableAdele
  obtain ⟨a,s,l,ne,van⟩ := corrected_cancellation (S:=S) w c ρ k lo hi g
  exact Cancellation.cancels a s μ ne _ l van

#print axioms corrected_cancellation
#print axioms corrected_cuspidal
end
end Foundations.NumberTheory.AbelianSurfaces.CyclicCut
