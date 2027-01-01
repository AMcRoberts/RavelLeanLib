import Foundations.NumberTheory.AbelianSurfaces.PointCounts.CyclicCorrectedField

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
  arch_finiteEmbed finiteEmbed_mul from Foundations.NumberTheory.AbelianSurfaces.PointCounts.GLOrbitTransport

local notation "Mat" => Matrix (Fin n) (Fin n) (LocalInt w)
local notation "Ext" => Matrix (Fin n) (Fin n) (LocalField w)

def levelFour (a : FiniteGL n) := a ∈ integralLevelGL n ∧
    ∃ X : Mat, (projGLAt n w a).val = 1 + (localPi w).val ^ 4 • liftMat w X

omit [NeZero n] in
theorem level_near : ∀ᶠ a : FiniteGL n in 𝓝 1, levelFour w a := by
  have entries : ∀ᶠ a : FiniteGL n in 𝓝 1, ∀ i j : Fin n,
      ((projGLAt n w a).val i j - (1:Ext) i j) / (localPi w).val ^ 4 ∈ LocalInt w := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    have ev : Continuous (fun x : 𝔸ᶠ[ℚ] => x w) := RestrictedProduct.continuous_eval w
    have c : Continuous (fun a : FiniteGL n => ((projGLAt n w a).val i j -
        (1:Ext) i j) / (localPi w).val ^ 4) :=
      ((ev.comp (Units.continuous_val.matrix_elem i j)).sub continuous_const).div_const _
    apply c.continuousAt.eventually
    apply (Valued.isOpen_valuationSubring (LocalField w)).eventually_mem
    change ((projGLAt n w 1).val i j - (1:Ext) i j) / (localPi w).val ^ 4 ∈ LocalInt w
    rw [map_one,Units.val_one,sub_self,zero_div]
    exact zero_mem _
  filter_upwards [entries,(integralLevelGL_isOpen n).eventually_mem (integralLevelGL n).one_mem] with a h mem
  let X : Mat := Matrix.of fun i j => ⟨_,h i j⟩
  refine ⟨mem,X,?_⟩
  apply Matrix.ext
  intro i j
  change (projGLAt n w a).val i j = (1:Ext) i j + (localPi w).val ^ 4 *
    (((projGLAt n w a).val i j - (1:Ext) i j) / (localPi w).val ^ 4)
  rw [mul_div_cancel₀ _ (pow_ne_zero 4 (localPi w).ne_zero),add_sub_cancel]

omit [NeZero n] in
theorem level_conjugate {k t : FiniteGL n} (hk : levelFour w k) (ht : t ∈ integralLevelGL n) :
    levelFour w (t⁻¹*k*t) := by
  obtain ⟨km,X,h⟩ := hk
  refine ⟨(integralLevelGL n).mul_mem ((integralLevelGL n).mul_mem
    ((integralLevelGL n).inv_mem ht) km) ht,?_⟩
  let U := integral w (⟨_,ht w⟩ : glK w n)
  refine ⟨U.inv * X * U.val,?_⟩
  rw [map_mul,map_mul,map_inv,Units.val_mul,Units.val_mul,h,Matrix.mul_add,
    Matrix.mul_one,Matrix.add_mul,show (projGLAt n w t)⁻¹.val * (projGLAt n w t).val = 1
      from (projGLAt n w t).inv_val,Matrix.mul_smul,Matrix.smul_mul,map_mul,map_mul]
  rfl

theorem fixed_seed (k : G) (ha : arch n k = 1) (hk : levelFour w (finite n k)) (g : G) :
    form w (g*k) = form w g := by
  let u : glK w n := ⟨pr w k,hk.1 w⟩
  let b := matrixAt w u.val
  have close : ∀ i j, (u.val.val i j - (1:Ext) i j) / (localPi w).val ^ 4 ∈ LocalInt w := by
    obtain ⟨X,h⟩ := hk.2
    intro i j
    change ((projGLAt n w (finite n k)).val i j - _) / _ ∈ _
    rw [h,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,add_sub_cancel_left,
      mul_div_cancel_left₀ _ (pow_ne_zero 4 (localPi w).ne_zero)]
    exact (X i j).property
  obtain ⟨Y,e,unit⟩ := small w u.val close
  have h : Quiet w (k*b⁻¹) := by
    unfold b
    refine ⟨by rw [map_mul,map_inv,ha,arch_one,inv_one,one_mul],?_,?_⟩
    · rw [map_mul,map_inv,matrix_at]
      exact (integralLevelGL n).mul_mem hk.1
        ((integralLevelGL n).inv_mem (embedIntegralGL n w u).property)
    rw [pr,map_mul (finite n),map_inv,matrix_at,map_mul,map_inv,projGLAt_embedGLAt_same]
    exact mul_inv_cancel _
  have eq := form_right w (g*(k*b⁻¹)) u Y e
  change form w (g*(k*b⁻¹)*b) = _ at eq
  rw [mul_assoc g,inv_mul_cancel_right,unit,mul_one,seed_fixed w _ h] at eq
  exact eq

def smooth (n : ℕ) : Submodule ℂ ↥(space n) where
  carrier := {φ | ∀ k : GL (Fin n) 𝔸[ℚ], arch n k = 1 → levelFour w (finite n k) →
      ∀ g, φ.val (g*k) = φ.val g}
  zero_mem' := fun _ _ _ _ => rfl
  add_mem' := fun a b k hk m g => congrArg₂ (· + ·) (a k hk m g) (b k hk m g)
  smul_mem' := fun c _ a k hk m g => congrArg (c * ·) (a k hk m g)

omit [NeZero n] in
theorem smooth_move {φ : space n} (h : φ ∈ smooth w n) (t : G)
    (ht : finite n t ∈ integralLevelGL n) : transport t φ ∈ smooth w n := by
  intro k ha hk g
  have a : arch n (t⁻¹*k*t) = 1 := by rw [map_mul,map_mul,map_inv,ha,mul_one,inv_mul_cancel]
  have z : levelFour w (finite n (t⁻¹*k*t)) := by
    rw [map_mul,map_mul,map_inv]
    exact level_conjugate w hk ht
  change φ.val (g*k*t) = φ.val (g*t)
  rw [← h _ a z (g*t),← mul_assoc (g*t),← mul_assoc (g*t),mul_inv_cancel_right]

theorem smooth_source : source w n ∈ smooth w n := by
  unfold source
  split
  · rename_i hn
    have packetMem : packet w hn ∈ smooth w n := by
      let _ := (finite_orbit w hn).fintype
      unfold packet
      apply Submodule.sum_mem
      intro x _
      obtain ⟨u,hu⟩ := x.property
      rw [← hu]
      apply smooth_move w (φ:=seed w) (fixed_seed w) (placeUnit w n u)
      change finite n (matrixAt w (unitAt w n u)) ∈ _
      rw [matrix_at]
      exact (embedIntegralGL n w ⟨_,unitAt_mem w u⟩).property
    intro k ha hk
    have one : ht k = 1 := by rw [ht_compact _ hk.1,ha,map_one,Units.val_one,abs_one]
    exact radial_unit (packet w hn) k one (packetMem _ ha hk)
  exact fun _ _ _ _ => rfl

theorem smooth_corrected (m : ℕ) (c : Sites n) : corrected w S m c ∈ smooth w n := by
  have h : blend w c (source w n) ∈ smooth w n := by
    simp only [blend,Finsupp.sum,LinearMap.sum_apply,LinearMap.smul_apply]
    apply Submodule.sum_mem
    intro g _
    apply Submodule.smul_mem
    apply smooth_move w (smooth_source w)
    have int : finite n (cleared g) ∈ integralLevelGL n := by
      rw [cleared,map_mul,finite_ratAdele]
      exact intFactor_spec _
    rw [normal,map_mul,finite_archEmbed,one_mul,matrix_at]
    exact (embedIntegralGL n w ⟨_,int w⟩).property
  unfold corrected
  apply Submodule.add_mem _ (smooth_source w)
  simp only [meanOp,total,LinearMap.smul_apply,LinearMap.sum_apply]
  apply Submodule.smul_mem
  apply Submodule.sum_mem
  intro a _
  exact smooth_move w (Submodule.sub_mem _ h (smooth_source w)) _ (shift_integral _)


def atFinite (g : G) (b : FiniteGL n) := g * finiteEmbed b

theorem continuous_finite_readout (c : ℕ → Sites n) (ρ : Reader) (g : G) :
    Continuous (fun b : FiniteGL n => ρ.field (fun m => corrected w S m (c m)) (atFinite g b)) := by
  let f := ρ.field (fun m => corrected w S m (c m))
  apply continuous_iff_continuousAt.mpr
  intro b
  apply (continuousAt_const (y:=f (atFinite g b))).congr
  have e : ∀ᶠ a : FiniteGL n in 𝓝 b, levelFour w (b⁻¹*a) := by
    have cont : Continuous (fun a : FiniteGL n => b⁻¹*a) := continuous_const.mul continuous_id
    apply cont.continuousAt.eventually
    change ∀ᶠ a in 𝓝 (b⁻¹*b), levelFour w a
    rw [inv_mul_cancel]
    exact level_near w
  filter_upwards [e] with a ha
  apply congrArg ρ.L
  funext m
  have h := smooth_corrected (S:=S) w m (c m) (finiteEmbed (b⁻¹*a))
    (arch_finiteEmbed _) (by rw [finite_finiteEmbed]; exact ha) (g*finiteEmbed b)
  rw [mul_assoc,← finiteEmbed_mul,mul_inv_cancel_left] at h
  exact h.symm

omit [NeZero n] in
theorem smooth_sheets (r : Rows) (φ : space n) (hf : φ ∈ smooth w n)
    (hu : IsUnramified r.p φ.val) : sheets r φ ∈ smooth w n := by
  intro k ha hk g
  have e : transport k φ = φ := Subtype.ext (funext (hf k ha hk))
  have act := (integral_shift k hk.1 r.p φ hu).2 r rfl
  rw [e] at act
  exact congrFun (congrArg Subtype.val act.symm) g

theorem level_action (hw : w ∈ S) (c : ℕ → Sites n) (ρ : Reader)
    (α : LocalHecke.Prime → Fin n → ℂ) (r : Rows) (γ : GL (Fin n) ℚ)
    (k : G) (ha : arch n k = 1) (hk : levelFour w (finite n k)) :
    let f := ρ.field (fun m => corrected w S m (c m))
    equation f α r 1 → equation f α r (ratAdele n γ * k) := by
  intro f
  let φ := fun m => corrected w S m (c m)
  have h (m) := corrected_good w hw m (c m) r.p r.hp
  let read (z : G) := ρ.L (fun m => (sheets r (φ m)).val z)
  have equiv (z : G) : equation f α r z ↔ read z = r.expected α * f z := by
    let _ := localSheetsGLFintype r.p n r.j r.hj
    let F := fun a : LocalGL r.p n => f (z * matrixAt r.p a)
    have right (a b : LocalGL r.p n) (hb : b ∈ glK r.p n) : F (a*b) = F a := by
      unfold F
      rw [map_mul,← mul_assoc]
      exact ρ.unramified φ r.p h b (by rw [compact_eq]; exact hb) _
    rw [equation,compact_eq,uniformizer_eq _ n r.ϖ r.hϖ r.j,orbit_sum _ _ F right]
    have hread := read_word ρ φ [r] z
    rw [rawWord_cons] at hread
    exact iff_of_eq (congrArg (fun x => x = r.expected α * f z) hread)
  have ev (a : ℕ → space n) (fix : ∀ m, a m ∈ smooth w n) :
      ρ.field a (ratAdele n γ * k) = ρ.field a 1 := by
    rw [ρ.left]
    apply congrArg ρ.L
    funext m
    have e := fix m k ha hk 1
    rwa [one_mul] at e
  have hs : read (ratAdele n γ * k) = read 1 :=
    ev (fun m => sheets r (φ m)) (fun m => smooth_sheets w r _ (smooth_corrected w _ _) (h m))
  have hf : f (ratAdele n γ * k) = f 1 := ev φ (fun m => smooth_corrected w _ _)
  rw [equiv,equiv,hs,hf]
  exact id


omit [NeZero n] in
theorem sites_agree (φ : space n) (f : G → ℂ) (g : G) (rs : List Rows)
    (h : ∀ z ∈ sites g rs, φ.val z = f z) :
    (word rs φ).val g = rawWord rs f g := by
  induction rs generalizing g with
  | nil => exact h _ (by rw [sites]; exact Finset.mem_singleton_self _)
  | cons r rs ih =>
    let _ := localSheetsGLFintype r.p n r.j r.hj
    rw [word,LinearMap.comp_apply,read_sheets,rawWord_cons]
    apply Finset.sum_congr rfl
    intro s _
    exact ih (sheetsAt g r s) fun z hz => h z (by
      rw [sites]
      exact Finset.mem_biUnion.mpr ⟨s,Finset.mem_univ _,hz⟩)

def scaleFixed (n : ℕ) : Submodule ℂ ↥(space n) where
  carrier := {φ | ∀ t : ℝˣ, 0 < t.val → ∀ g, φ.val (g * dilation n t) = φ.val g}
  zero_mem' := fun _ _ _ => rfl
  add_mem' := fun a b t h g => congrArg₂ (· + ·) (a t h g) (b t h g)
  smul_mem' := fun c _ a t h g => congrArg (c * ·) (a t h g)

omit [NeZero n] in
theorem scale_move {φ : space n} (h : φ ∈ scaleFixed n) (a : G) :
    transport a φ ∈ scaleFixed n := by
  intro t pos g
  change φ.val (g * dilation n t * a) = φ.val (g*a)
  rw [mul_assoc,dilation_central,← mul_assoc,h t pos]

theorem corrected_scale (m : ℕ) (c : Sites n) : corrected w S m c ∈ scaleFixed n := by
  have base : source w n ∈ scaleFixed n := by
    unfold source
    split
    · rename_i hn
      exact fun t pos g => radial_scale (NeZero.pos n) (packet w hn) g t pos
    exact fun _ _ _ => rfl
  have kids : blend w c (source w n) ∈ scaleFixed n := by
    simp only [blend,Finsupp.sum,LinearMap.sum_apply,LinearMap.smul_apply]
    exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (scale_move base _)
  unfold corrected
  apply Submodule.add_mem _ base
  simp only [meanOp,total,LinearMap.smul_apply,LinearMap.sum_apply]
  apply Submodule.smul_mem
  exact Submodule.sum_mem _ fun a _ => scale_move (Submodule.sub_mem _ kids base) _

theorem finite_cusp_interpolation (hw : w ∈ S) (c : ℕ → Sites n) (ρ : Reader)
    (one : ρ.field (fun m => corrected w S m (c m)) 1 = 1)
    (F : Finset (List Rows × G)) :
    ∃ ψ : spherical n S, IsCuspForm ψ.val.val ∧ ψ.val.val 1 = 1 ∧
      ψ ∈ centralSpace n S ∧ ψ.val ∈ smooth w n ∧ ψ.val ∈ scaleFixed n ∧
      ∀ z ∈ F, (word z.1 ψ.val).val z.2 =
        rawWord z.1 (ρ.field (fun m => corrected w S m (c m))) z.2 := by
  let φ := fun m => corrected w S m (c m)
  let b (m : ℕ) : spherical n S := ⟨φ m,corrected_good w hw m _⟩
  let E := insert (1:G) (F.biUnion fun z => sites z.2 z.1)
  obtain ⟨d,hd⟩ := ρ.window φ 0 E
  let ψ : spherical n S := d.sum fun m a => a • b m.val
  have exactE (g) (hg : g ∈ E) : ψ.val.val g = ρ.field φ g := by
    unfold ψ
    simp only [Finsupp.sum,Submodule.coe_sum,Finset.sum_apply,Submodule.coe_smul_of_tower,
      Pi.smul_apply,smul_eq_mul]
    exact hd g hg
  have norm := (exactE 1 (Finset.mem_insert_self _ _)).trans one
  obtain ⟨co,bd,left,z⟩ := ψ.val.property
  refine ⟨ψ,⟨fun h => one_ne_zero (norm.symm.trans (congrFun h 1)),co,bd,left,z⟩,
    norm,?_,?_,?_,fun v hv => ?_⟩
  · unfold ψ
    exact (centralSpace n S).sum_mem fun m _ =>
      (centralSpace n S).smul_mem _ (show b m.val ∈ centralSpace n S from corrected_central w _ _)
  · unfold ψ
    simp only [Finsupp.sum,Submodule.coe_sum,Submodule.coe_smul_of_tower]
    exact (smooth w n).sum_mem fun m _ =>
      (smooth w n).smul_mem _ (smooth_corrected (S:=S) w m.val _)
  · unfold ψ
    simp only [Finsupp.sum,Submodule.coe_sum,Submodule.coe_smul_of_tower]
    exact (scaleFixed n).sum_mem fun m _ =>
      (scaleFixed n).smul_mem _ (corrected_scale (S:=S) w m.val _)
  exact sites_agree _ _ _ _ fun g hg =>
    exactE g (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨v,hv,hg⟩))

/-- One field for all words, with retained sheet differences. -/
theorem corrected_readout (hw : w ∈ S) :
    ∃ (α : LocalHecke.Prime → Fin n → ℂ) (f : G → ℂ),
      (∃ (d : ℕ → Sites n) (reader : Reader), f = reader.field (fun m => corrected w S m (d m))) ∧
      f 1 = 1 ∧ FiniteCancellation w f ∧ IsCuspidal f ∧
      (∀ γ g, f (ratAdele n γ * g) = f g) ∧
      (∀ p ∉ S, IsUnramified p f) ∧
      (∀ g, Continuous (fun b : FiniteGL n => f (atFinite g b))) ∧
      (∀ r : Rows, r.j = n → ∀ g, equation f α r g) ∧
      (∀ rs : List Rows, rawWord rs f 1 = profile α rs) ∧
      (∀ r : Rows, ∀ γ : GL (Fin n) ℚ, ∀ u : goodMoves n S, ∀ a : Steps,
        equation f α r (ratAdele n γ * (travel a)⁻¹ * u.val)) ∧
      (∀ r : Rows, ∀ γ : GL (Fin n) ℚ, ∀ k : G,
        arch n k = 1 → levelFour w (finite n k) → equation f α r (ratAdele n γ * k)) ∧
      (∀ F : Finset (List Rows × G), ∃ ψ : spherical n S, IsCuspForm ψ.val.val ∧
        ψ.val.val 1 = 1 ∧ ψ ∈ centralSpace n S ∧ ψ.val ∈ smooth w n ∧ ψ.val ∈ scaleFixed n ∧
        ∀ z ∈ F, (word z.1 ψ.val).val z.2 = rawWord z.1 f z.2) ∧
      (1 < n → ∀ T : Finset LocalHecke.Prime, ¬ SameSheets T f) ∧
      ∀ x : List Addr, (primes x).Nodup → ∀ g : G, track x g →
        f g = (source w n).val g + (profile α (ancestor x) -
          (word (ancestor x) (source w n)).val 1) / volume x := by
  obtain ⟨α,f,⟨c,ρ,hf⟩,one,prod,cusp,left,u,top,all,atRoot,ne,path⟩ :=
    corrected_field (n:=n) w hw
  refine ⟨α,f,⟨c,ρ,hf⟩,one,prod,cusp,left,u,?_,top,all,atRoot,?_,?_,ne,path⟩
  · subst f
    exact continuous_finite_readout (S:=S) w c ρ
  case refine_3 =>
    subst f
    exact finite_cusp_interpolation w hw c ρ one
  intro r γ k ha hk
  have at1 : equation f α r 1 := by
    have h := atRoot r 1 1 []
    change equation f α r (ratAdele n 1 * (1:G)⁻¹ * (1:G)) at h
    rwa [map_one,inv_one,one_mul,one_mul] at h
  subst f
  exact level_action w hw c ρ α r γ k ha hk at1

#print axioms corrected_readout
end
end Foundations.NumberTheory.AbelianSurfaces.CyclicCut
