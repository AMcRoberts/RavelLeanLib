import Foundations.NumberTheory.AbelianSurfaces.PointCounts.CyclicFiniteContinuity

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

local notation "A" => GL (Fin n) ℝ
local notation "K" => integralLevelGL n

def framePoint (a : A) (u : K) : G := archEmbed a * finiteEmbed u.val
def frameChart (f : G → ℂ) (a : A) (u : K) := f (framePoint a u)

omit [NeZero n] in
theorem frame_arch (a : A) (u : K) : arch n (framePoint a u) = a := by
  rw [framePoint,map_mul,arch_archEmbed,arch_finiteEmbed,mul_one]

omit [NeZero n] in
theorem frame_finite (a : A) (u : K) : finite n (framePoint a u) = u.val := by
  rw [framePoint,map_mul,finite_archEmbed,finite_finiteEmbed,one_mul]

omit [NeZero n] in
theorem frame_left (f : G → ℂ) (left : ∀ γ g, f (ratAdele n γ * g) = f g)
    (γ : GL (Fin n) ℚ) (h : ratFinite n γ ∈ K) (a : A) (u : K) :
    frameChart f (ratArch n γ * a) (⟨ratFinite n γ,h⟩ * u) = frameChart f a u := by
  have eq : framePoint (ratArch n γ * a) (⟨ratFinite n γ,h⟩ * u) =
      ratAdele n γ * framePoint a u := by
    apply joint
    · rw [frame_arch,map_mul,arch_ratAdele,frame_arch]
    rw [frame_finite,map_mul,finite_ratAdele,frame_finite]
    rfl
  rw [frameChart,eq,left]
  rfl

omit [NeZero n] in
theorem frame_good (f : G → ℂ) (unr : ∀ p ∉ S, IsUnramified p f)
    (p : LocalHecke.Prime) (hp : p ∉ S) (v : glK p n) (a : A) (u : K) :
    frameChart f a (u * embedIntegralGL n p v) = frameChart f a u := by
  have eq : framePoint a (u * embedIntegralGL n p v) = framePoint a u * matrixAt p v.val := by
    apply joint
    · rw [frame_arch,map_mul,frame_arch,arch_one,mul_one]
    rw [frame_finite,map_mul,frame_finite,matrix_at]
    rfl
  rw [frameChart,eq,unr p hp v.val (by rw [compact_eq]; exact v.property)]
  rfl

omit [NeZero n] in
theorem frame_continuous (φ : space n) :
    Continuous (fun x : A × K => frameChart φ.val x.1 x.2) :=
  φ.property.1.comp ((continuous_archEmbed.comp continuous_fst).mul
    (continuous_finiteEmbed.comp (continuous_subtype_val.comp continuous_snd)))

omit [NeZero n] in
theorem frame_lift (φ : spherical n S) (one : φ.val.val 1 = 1) :
    let F := frameChart φ.val.val
    glAdelicExtend F = φ.val.val ∧
    Continuous (glAdelicExtend F) ∧ (∃ C, ∀ g, ‖glAdelicExtend F g‖ ≤ C) ∧
    (∀ p ∉ S, IsUnramified p (glAdelicExtend F)) := by
  let F := frameChart φ.val.val
  have eq : glAdelicExtend F = φ.val.val :=
    (funext (adelic_eq_glAdelicExtend _ φ.val.property.2.2.1)).symm
  have nz : F ≠ 0 := by
    intro h
    have bad := congrFun eq 1
    rw [h,one] at bad
    exact zero_ne_one bad
  obtain ⟨C,bd⟩ := φ.val.property.2.1
  obtain ⟨_,co,b,_,unr⟩ := glAdelicExtend_automorphic (F:=F)
    (frame_left _ φ.val.property.2.2.1) nz (frame_continuous φ.val)
    ⟨C,fun a u => bd (framePoint a u)⟩ S (frame_good _ φ.property)
  exact ⟨eq,co,b,unr⟩

/- One set of representatives for every real frame and every word. -/
omit [NeZero n] in
theorem finite_frames (n : ℕ) : ∃ D : Finset (integralLevelGL n),
    ∀ u : integralLevelGL n, ∃ v ∈ D, levelFour w (v.val⁻¹ * u.val) := by
  let U (v : FiniteGL n) := {x | levelFour w (v⁻¹*x)}
  have h (v : FiniteGL n) (_ : v ∈ integralLevelGL n) : U v ∈ 𝓝 v := by
    have c : Continuous (fun x : FiniteGL n => v⁻¹*x) := continuous_const.mul continuous_id
    change ∀ᶠ b in 𝓝 v, levelFour w (v⁻¹*b)
    apply c.continuousAt.eventually
    change {x | levelFour w x} ∈ 𝓝 (v⁻¹*v)
    rw [inv_mul_cancel]
    exact level_near w
  obtain ⟨D,hD⟩ := (compactLevel n).elim_nhds_subcover' (fun v _ => U v) h
  refine ⟨D,fun u => ?_⟩
  obtain ⟨v,hv⟩ := Set.mem_iUnion.mp (hD u.property)
  obtain ⟨m,e⟩ := Set.mem_iUnion.mp hv
  exact ⟨v,m,e⟩

omit [NeZero n] in
theorem scale_word (rs : List Rows) (φ : space n) (h : φ ∈ scaleFixed n) :
    word rs φ ∈ scaleFixed n := by
  induction rs with
  | nil => exact h
  | cons r rs ih =>
    intro t pos g
    let _ := localSheetsGLFintype r.p n r.j r.hj
    rw [word,LinearMap.comp_apply,read_sheets,read_sheets]
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_assoc,dilation_central,← mul_assoc,ih t pos]


omit [NeZero n] in
theorem smooth_word (rs : List Rows) (φ : spherical n S) (h : φ.val ∈ smooth w n) :
    word rs φ.val ∈ smooth w n := by
  induction rs with
  | nil => exact h
  | cons r rs ih =>
    exact smooth_sheets w r _ ih (homogeneous_word φ.val φ.property rs r.p r.hp)

omit [NeZero n] in
theorem at_frame (φ : spherical n S) (h : φ.val ∈ smooth w n) (scale : φ.val ∈ scaleFixed n)
    (rs : List Rows) (a : A) (u v : K) (e : levelFour w (v.val⁻¹ * u.val))
    (t : ℝˣ) (ht : 0 < t.val) :
    (word rs φ.val).val (framePoint (a * GeneralLinearGroup.scalar (Fin n) t) u) =
    (word rs φ.val).val (framePoint a v) := by
  have hs : framePoint (a * GeneralLinearGroup.scalar (Fin n) t) u =
      framePoint a u * dilation n t := by
    apply joint
    · rw [frame_arch,map_mul,frame_arch,dilation,arch_archEmbed]
    rw [frame_finite,map_mul,frame_finite,dilation,finite_archEmbed,mul_one]
  have he : framePoint a u = framePoint a v * finiteEmbed (v.val⁻¹*u.val) := by
    unfold framePoint
    rw [mul_assoc,← finiteEmbed_mul,mul_inv_cancel_left]
  rw [hs,scale_word rs φ.val scale t ht,he]
  exact smooth_word w rs φ h _ (arch_finiteEmbed _) (by rw [finite_finiteEmbed]; exact e) _

theorem same_frame (hw : w ∈ S) (c : ℕ → Sites n) (ρ : Reader)
    (rs : List Rows) (a : A) (u v : K) (e : levelFour w (v.val⁻¹ * u.val))
    (t : ℝˣ) (ht : 0 < t.val) :
    let f := ρ.field (fun m => corrected w S m (c m))
    rawWord rs f (framePoint (a * GeneralLinearGroup.scalar (Fin n) t) u) =
    rawWord rs f (framePoint a v) := by
  dsimp only
  rw [read_word,read_word]
  apply congrArg ρ.L
  funext m
  exact at_frame w ⟨_,corrected_good w hw m (c m)⟩ (smooth_corrected w _ _)
    (corrected_scale w _ _) rs a u v e t ht

theorem whole_fibres (hw : w ∈ S) (c : ℕ → Sites n) (ρ : Reader)
    (one : ρ.field (fun m => corrected w S m (c m)) 1 = 1)
    (W : Finset (List Rows × A)) :
    let f := ρ.field (fun m => corrected w S m (c m))
    ∃ ψ : spherical n S, IsCuspForm ψ.val.val ∧ ψ.val.val 1 = 1 ∧
      ψ ∈ centralSpace n S ∧ ψ.val ∈ smooth w n ∧ ψ.val ∈ scaleFixed n ∧
      glAdelicExtend (frameChart ψ.val.val) = ψ.val.val ∧
      ∀ z ∈ W, ∀ u : K, ∀ t : ℝˣ, 0 < t.val →
        let g := framePoint (z.2 * GeneralLinearGroup.scalar (Fin n) t) u
        (word z.1 ψ.val).val g = rawWord z.1 f g := by
  obtain ⟨D,cover⟩ := finite_frames w n
  let F := (W ×ˢ D).image (fun z => (z.1.1,framePoint z.1.2 z.2))
  obtain ⟨ψ,cusp,norm,centre,fix,scale,words⟩ := finite_cusp_interpolation w hw c ρ one F
  refine ⟨ψ,cusp,norm,centre,fix,scale,(frame_lift ψ norm).1,fun z hz u t ht => ?_⟩
  obtain ⟨v,hv,e⟩ := cover u
  have h := words (z.1,framePoint z.2 v)
    (Finset.mem_image.mpr ⟨(z,v),Finset.mem_product.mpr ⟨hz,hv⟩,rfl⟩)
  exact (at_frame w ψ fix scale z.1 z.2 u v e t ht).trans
    (h.trans (same_frame w hw c ρ z.1 z.2 u v e t ht).symm)


/-- All representatives of the given real frames, allowing rational
changes of basis, positive scaling and the full integral finite level. -/
def frameOrbit (U : Finset A) : Set G :=
  {g | ∃ a ∈ U, ∃ t : ℝˣ, 0 < t.val ∧ ∃ u : K, ∃ γ : GL (Fin n) ℚ,
    g = ratAdele n γ * framePoint (a * GeneralLinearGroup.scalar (Fin n) t) u}

omit [NeZero n] in
theorem raw_left (rs : List Rows) (f : G → ℂ)
    (left : ∀ γ g, f (ratAdele n γ * g) = f g) (γ : GL (Fin n) ℚ) (g : G) :
    rawWord rs f (ratAdele n γ * g) = rawWord rs f g := by
  induction rs generalizing g with
  | nil => exact left _ _
  | cons r rs ih =>
    let _ := localSheetsGLFintype r.p n r.j r.hj
    rw [rawWord_cons]
    change (∑ i : r.Sheet, rawWord rs f (ratAdele n γ * g * point r i)) =
      ∑ i : r.Sheet, rawWord rs f (g * point r i)
    exact Finset.sum_congr rfl fun i _ => by rw [mul_assoc,ih]

/-- Simultaneous interpolation on whole frame orbits by a single lifted
continuous bounded form. The empty word is included in every window. -/
theorem orbit_chart (hw : w ∈ S) (c : ℕ → Sites n) (ρ : Reader)
    (one : ρ.field (fun m => corrected w S m (c m)) 1 = 1)
    (U : Finset A) (W : Finset (List Rows)) :
    let f := ρ.field (fun m => corrected w S m (c m))
    ∃ (ψ : spherical n S) (F : A → K → ℂ),
      glAdelicExtend F = ψ.val.val ∧ Continuous (fun z : A × K => F z.1 z.2) ∧
      IsCuspForm (glAdelicExtend F) ∧
      (∀ g ∈ frameOrbit U, glAdelicExtend F g = f g) ∧
      (∀ rs ∈ W, ∀ g ∈ frameOrbit U, (word rs ψ.val).val g = rawWord rs f g) ∧
      ContinuousOn f (frameOrbit U) ∧ (∃ C, ∀ g ∈ frameOrbit U, ‖f g‖ ≤ C) := by
  intro f
  obtain ⟨ψ,hψ,_,_,_,_,lift,read⟩ := whole_fibres w hw c ρ one ((insert [] W) ×ˢ U)
  have all (rs : List Rows) (hr : rs ∈ insert [] W) (g : G) (hg : g ∈ frameOrbit U) :
      (word rs ψ.val).val g = rawWord rs f g := by
    obtain ⟨a,ha,t,ht,u,γ,rfl⟩ := hg
    rw [(word rs ψ.val).property.2.2.1,raw_left rs f (ρ.left _)]
    exact read (rs,a) (Finset.mem_product.mpr ⟨hr,ha⟩) u t ht
  have same (g : G) (hg : g ∈ frameOrbit U) : ψ.val.val g = f g :=
    all [] (Finset.mem_insert_self _ _) g hg
  obtain ⟨B,bd⟩ := hψ.bounded
  refine ⟨ψ,frameChart ψ.val.val,lift,frame_continuous ψ.val,by rwa [lift],
    by rw [lift]; exact same,fun rs hr => all rs (Finset.mem_insert_of_mem hr),
    hψ.continuous.continuousOn.congr (fun g hg => (same g hg).symm),B,?_⟩
  exact fun g hg => by rw [← same g hg]; exact bd _

omit [NeZero n] in
theorem equation_scale (f : G → ℂ) (α : LocalHecke.Prime → Fin n → ℂ)
    (h : ∀ (g : G) (t : ℝˣ), 0 < t.val → f (g * dilation n t) = f g)
    (r : Rows) (g : G) (t : ℝˣ) (ht : 0 < t.val) :
    equation f α r (g * dilation n t) ↔ equation f α r g := by
  unfold equation
  have e (y : LocalGL r.p n) : f (g * dilation n t * matrixAt r.p y) =
      f (g * matrixAt r.p y) := by
    rw [mul_assoc,dilation_central,← mul_assoc,h _ t ht]
  simp_rw [e,h g t ht]

theorem radial_field (c : ℕ → Sites n) (ρ : Reader)
    (rs : List Rows) (g : G) (t : ℝˣ) (ht : 0 < t.val) :
    let f := ρ.field (fun m => corrected w S m (c m))
    rawWord rs f (g * dilation n t) = rawWord rs f g := by
  dsimp only
  rw [read_word,read_word]
  exact congrArg ρ.L (funext fun m =>
    scale_word rs (corrected w S m (c m)) (corrected_scale w m (c m)) t ht g)

/-- One joint chart for the corrected readout. The real-only extension
is the specialization of this lift to a constant finite coordinate. -/
theorem unified_readout (hw : w ∈ S) :
    ∃ (α : LocalHecke.Prime → Fin n → ℂ) (F : A → K → ℂ),
      let f := glAdelicExtend F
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
      (∀ rs : List Rows, ∀ g : G, ∀ t : ℝˣ, 0 < t.val →
        rawWord rs f (g * dilation n t) = rawWord rs f g) ∧
      (∀ r : Rows, ∀ γ : GL (Fin n) ℚ, ∀ k : G, levelFour w (finite n k) →
        ∀ t : ℝˣ, 0 < t.val → arch n k = GeneralLinearGroup.scalar (Fin n) t →
        equation f α r (ratAdele n γ * k)) ∧
      (∀ x : List Addr, (primes x).Nodup → ∀ g : G, track x g →
        f g = (source w n).val g + (profile α (ancestor x) -
          (word (ancestor x) (source w n)).val 1) / volume x) ∧
      (1 < n → ∀ T : Finset LocalHecke.Prime, ¬ SameSheets T f) ∧
      (∀ γ : GL (Fin n) ℚ, ∀ h : ratFinite n γ ∈ K, ∀ a : A, ∀ u : K,
        F (ratArch n γ * a) (⟨_,h⟩ * u) = F a u) ∧
      (∀ p ∉ S, ∀ v : glK p n, ∀ a u, F a (u * embedIntegralGL n p v) = F a u) ∧
      ∀ (U : Finset A) (W : Finset (List Rows)),
        ∃ (ψ : spherical n S) (H : A → K → ℂ),
          glAdelicExtend H = ψ.val.val ∧ Continuous (fun z : A × K => H z.1 z.2) ∧
          IsCuspForm (glAdelicExtend H) ∧
          (∀ g ∈ frameOrbit U, glAdelicExtend H g = f g) ∧
          (∀ rs ∈ W, ∀ g ∈ frameOrbit U, (word rs ψ.val).val g = rawWord rs f g) ∧
          ContinuousOn f (frameOrbit U) ∧ (∃ C, ∀ g ∈ frameOrbit U, ‖f g‖ ≤ C) := by
  obtain ⟨α,f,⟨c,ρ,hf⟩,one,prod,cusp,left,u,fc,top,all,atRoot,level,_,ne,path⟩ :=
    corrected_readout (n:=n) w hw
  have eq : glAdelicExtend (frameChart f) = f :=
    (funext (adelic_eq_glAdelicExtend _ left)).symm
  refine ⟨α,frameChart f,?_⟩
  dsimp only
  rw [eq]
  have scales : ∀ rs : List Rows, ∀ g : G, ∀ t : ℝˣ, 0 < t.val →
      rawWord rs f (g * dilation n t) = rawWord rs f g := by
    subst f
    exact radial_field w c ρ
  refine ⟨one,prod,cusp,left,u,fc,top,all,atRoot,level,scales,?_,path,ne,
    frame_left f left,frame_good f u,?_⟩
  · intro r γ k hk t ht archEq
    let b := finiteEmbed (finite n k)
    have decomp : k = b * dilation n t := by
      apply joint
      · rw [archEq,map_mul,show arch n b = 1 from arch_finiteEmbed _,one_mul,dilation,arch_archEmbed]
      rw [map_mul,dilation,finite_archEmbed,mul_one]
      exact (finite_finiteEmbed _).symm
    rw [decomp,← mul_assoc,equation_scale f α (scales []) r _ _ ht]
    exact level r γ b (arch_finiteEmbed _) (by unfold b; rw [finite_finiteEmbed]; exact hk)
  subst f
  exact orbit_chart w hw c ρ one

#print axioms frame_lift
#print axioms whole_fibres
#print axioms unified_readout
end
end Foundations.NumberTheory.AbelianSurfaces.CyclicCut
