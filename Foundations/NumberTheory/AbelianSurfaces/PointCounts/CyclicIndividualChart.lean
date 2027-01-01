import Foundations.NumberTheory.AbelianSurfaces.PointCounts.CyclicIndividual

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


open private secondCountableAdele from Foundations.NumberTheory.AbelianSurfaces.PointCounts.GLOrbitTransport
namespace Individual

/- The cover must be taken after transporting the observer by the
individual endpoint. Its real coordinate is unrestricted. -/
omit [NeZero n] in
theorem endpoint_cover (x : G) : ∃ D : Finset K, ∀ u : K, ∃ v ∈ D,
    levelFour w ((finite n x)⁻¹ * (v.val⁻¹ * u.val) * finite n x) := by
  let U (v : FiniteGL n) := {b | levelFour w ((finite n x)⁻¹ * (v⁻¹*b) * finite n x)}
  have h (v : FiniteGL n) (_ : v ∈ K) : U v ∈ 𝓝 v := by
    have c : Continuous (fun b : FiniteGL n => (finite n x)⁻¹ * (v⁻¹*b) * finite n x) :=
      (continuous_const.mul (continuous_const.mul continuous_id)).mul continuous_const
    change ∀ᶠ b in 𝓝 v, levelFour w ((finite n x)⁻¹ * (v⁻¹*b) * finite n x)
    apply c.continuousAt.eventually
    change {b | levelFour w b} ∈ 𝓝 ((finite n x)⁻¹ * (v⁻¹*v) * finite n x)
    rw [inv_mul_cancel,mul_one,inv_mul_cancel]
    exact level_near w
  obtain ⟨D,hD⟩ := (compactLevel n).elim_nhds_subcover' (fun v _ => U v) h
  refine ⟨D,fun u => ?_⟩
  obtain ⟨v,hv⟩ := Set.mem_iUnion.mp (hD u.property)
  obtain ⟨m,e⟩ := Set.mem_iUnion.mp hv
  exact ⟨v,m,e⟩

omit [NeZero n] in
theorem endpoint_read (φ : space n) (h : φ ∈ smooth w n) (scale : φ ∈ scaleFixed n)
    (x : G) (a : A) (u v : K)
    (e : levelFour w ((finite n x)⁻¹ * (v.val⁻¹ * u.val) * finite n x))
    (t : ℝˣ) (ht : 0 < t.val) (γ : GL (Fin n) ℚ) :
    φ.val (ratAdele n γ * framePoint (a * GeneralLinearGroup.scalar (Fin n) t) u * x) =
      φ.val (framePoint a v * x) := by
  let b := x⁻¹ * finiteEmbed (v.val⁻¹ * u.val) * x
  have ha : arch n b = 1 := by
    unfold b
    rw [map_mul,map_mul,map_inv,arch_finiteEmbed,mul_one,inv_mul_cancel]
  have hb : levelFour w (finite n b) := by
    unfold b
    rw [map_mul,map_mul,map_inv,finite_finiteEmbed]
    exact e
  have he : framePoint (a * GeneralLinearGroup.scalar (Fin n) t) u * x =
      framePoint a v * x * b * dilation n t := by
    unfold b
    rw [← mul_assoc,← mul_assoc,mul_inv_cancel_right,mul_assoc (framePoint a v * _) x,
      ← dilation_central,← mul_assoc]
    congr 1
    apply joint
    · rw [frame_arch,map_mul,map_mul,frame_arch,arch_finiteEmbed,mul_one,dilation,arch_archEmbed]
    rw [frame_finite,map_mul,map_mul,frame_finite,finite_finiteEmbed,dilation,finite_archEmbed,
      mul_one,mul_inv_cancel_left]
  rw [mul_assoc,φ.property.2.2.1,he,scale t ht,h b ha hb]

/-- A common bounded continuous cusp representative matches the actual
point readings on all requested translates, including all their finite
coordinates and all real dilations. -/
theorem chart (hw : w ∈ S) (c : ℕ → Sites n) (ρ : Reader)
    (one : ρ.field (fun m => stage w (c m)) 1 = 1)
    (U : Finset A) (X : Finset G) :
    let f := ρ.field (fun m => stage w (c m))
    ∃ ψ : spherical n S, IsCuspForm ψ.val.val ∧ ψ.val.val 1 = 1 ∧
      glAdelicExtend (frameChart ψ.val.val) = ψ.val.val ∧
      ∀ x ∈ X, ∀ g ∈ frameOrbit U, ψ.val.val (g*x) = f (g*x) := by
  intro f
  choose D cover using (fun x : G => endpoint_cover w x)
  let E := insert (1:G) (X.biUnion fun x => (U ×ˢ D x).image fun z => framePoint z.1 z.2 * x)
  let φ := fun m => stage w (c m)
  obtain ⟨d,hd⟩ := ρ.window φ 0 E
  let b (m : ℕ) : spherical n S := ⟨φ m,blend_unramified w hw _⟩
  let ψ : spherical n S := d.sum fun m a => a • b m.val
  have fixed : ψ.val ∈ smooth w n := by
    simp only [ψ,Finsupp.sum,Submodule.coe_sum,Submodule.coe_smul_of_tower]
    exact (smooth w n).sum_mem fun m _ => (smooth w n).smul_mem _ (smooth_stage w _)
  have radial : ψ.val ∈ scaleFixed n := by
    simp only [ψ,Finsupp.sum,Submodule.coe_sum,Submodule.coe_smul_of_tower]
    exact (scaleFixed n).sum_mem fun m _ => (scaleFixed n).smul_mem _ (scale_stage w _)
  have eq (g) (hg : g ∈ E) : ψ.val.val g = f g := by
    simp only [ψ,Finsupp.sum,Submodule.coe_sum,Finset.sum_apply,Submodule.coe_smul_of_tower,
      Pi.smul_apply,smul_eq_mul]
    exact hd g hg
  have norm := (eq 1 (Finset.mem_insert_self _ _)).trans one
  obtain ⟨co,bd,left,z⟩ := ψ.val.property
  refine ⟨ψ,⟨fun h => one_ne_zero (norm.symm.trans (congrFun h 1)),co,bd,left,z⟩,
    norm,(frame_lift ψ norm).1,?_⟩
  intro x hx g hg
  obtain ⟨a,ha,t,ht,u,γ,rfl⟩ := hg
  obtain ⟨v,hv,e⟩ := cover x u
  rw [endpoint_read w ψ.val fixed radial x a u v e t ht γ,
    eq _ (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
      ⟨x,hx,Finset.mem_image.mpr ⟨(a,v),Finset.mem_product.mpr ⟨ha,hv⟩,rfl⟩⟩))]
  exact congrArg ρ.L (funext fun m =>
    (endpoint_read w (φ m) (smooth_stage w _) (scale_stage w _) x a u v e t ht γ).symm)

theorem level_action (hw : w ∈ S) (c : ℕ → Sites n) (ρ : Reader)
    (α : LocalHecke.Prime → Fin n → ℂ) (r : Rows) (γ : GL (Fin n) ℚ)
    (k : G) (ha : arch n k = 1) (hk : levelFour w (finite n k)) :
    let f := ρ.field (fun m => stage w (c m))
    equation f α r 1 → equation f α r (ratAdele n γ * k) := by
  intro f
  let φ := fun m => stage w (c m)
  have h (m) := blend_unramified w hw (c m) r.p r.hp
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
    ev (fun m => sheets r (φ m)) (fun m => smooth_sheets w r _ (smooth_stage w _) (h m))
  have hf : f (ratAdele n γ * k) = f 1 := ev φ (fun m => smooth_stage w _)
  rw [equiv,equiv,hs,hf]
  exact id


/-- A single chart for the surviving sampling history. The same representative
on a finite family of frames matches each requested sheet before summing. -/
theorem unified (hw : w ∈ S) :
    ∃ (α : LocalHecke.Prime → Fin n → ℂ) (F : A → K → ℂ)
        (c : ℕ → Sites n) (ρ : Reader),
      let f := glAdelicExtend F
      f 1 = 1 ∧ FiniteCancellation w f ∧ IsCuspidal f ∧
      (∀ γ g, f (ratAdele n γ * g) = f g) ∧
      (∀ p ∉ S, IsUnramified p f) ∧
      (∀ g, Continuous (fun b : FiniteGL n => f (atFinite g b))) ∧
      (∀ r : Rows, r.j = n → ∀ g, equation f α r g) ∧
      (∀ rs : List Rows, rawWord rs f 1 = profile α rs) ∧
      (∀ r : Rows, ∀ γ : GL (Fin n) ℚ, ∀ u : goodMoves n S, ∀ a : Steps,
        equation f α r (ratAdele n γ * (travel a)⁻¹ * u.val)) ∧
      (∀ r : Rows, ∀ γ : GL (Fin n) ℚ, ∀ k : G, levelFour w (finite n k) →
        ∀ t : ℝˣ, 0 < t.val → arch n k = GeneralLinearGroup.scalar (Fin n) t →
        equation f α r (ratAdele n γ * k)) ∧
      (∀ rs : List Rows, ∀ g : G, ∀ x : List Addr,
        rawWord rs f (g * endAtPath x) =
          ρ.L fun m => ∑ z ∈ (c m).support, c m z *
            (node w rs).val.val (g * endAtPath x * normal w z)) ∧
      ∀ (U : Finset A) (X : Finset G),
        ∃ ψ : spherical n S, IsCuspForm ψ.val.val ∧ ψ.val.val 1 = 1 ∧
          glAdelicExtend (frameChart ψ.val.val) = ψ.val.val ∧
          (∀ x ∈ X, ∀ g ∈ frameOrbit U, ψ.val.val (g*x) = f (g*x)) ∧
          ContinuousOn f (frameOrbit U) ∧ (∃ B, ∀ g ∈ frameOrbit U, ‖f g‖ ≤ B) := by
  obtain ⟨α,f,⟨c,ρ,hf⟩,one,prod,cusp,left,u,top,all,atRoot,fc⟩ :=
    field_exists (n:=n) w hw
  have eq : glAdelicExtend (frameChart f) = f :=
    (funext (adelic_eq_glAdelicExtend _ left)).symm
  refine ⟨α,frameChart f,c,ρ,?_⟩
  dsimp only
  rw [eq]
  refine ⟨one,prod,cusp,left,u,fc,top,all,atRoot,?_,?_,?_⟩
  · intro r γ k hk t ht archEq
    have scales (g : G) (s : ℝˣ) (hs : 0 < s.val) : f (g * dilation n s) = f g := by
      rw [hf]
      exact congrArg ρ.L (funext fun m => scale_stage w (c m) s hs g)
    have at1 : equation f α r 1 := by
      have h := atRoot r 1 1 []
      change equation f α r (ratAdele n 1 * (1:G)⁻¹ * (1:G)) at h
      rwa [map_one,inv_one,one_mul,one_mul] at h
    let b := finiteEmbed (finite n k)
    have decomp : k = b * dilation n t := by
      apply joint
      · rw [archEq,map_mul,show arch n b = 1 from arch_finiteEmbed _,one_mul,dilation,arch_archEmbed]
      rw [map_mul,dilation,finite_archEmbed,mul_one]
      exact (finite_finiteEmbed _).symm
    rw [decomp,← mul_assoc,equation_scale f α scales r _ _ ht]
    subst f
    exact level_action w hw c ρ α r γ b (arch_finiteEmbed _) (by unfold b; rw [finite_finiteEmbed]; exact hk) at1
  · subst f
    exact individual w hw c ρ
  intro U X
  subst f
  obtain ⟨ψ,hψ,norm,lift,each⟩ := chart w hw c ρ one U (insert 1 X)
  have same (g : G) (hg : g ∈ frameOrbit U) :
      ψ.val.val g = ρ.field (fun m => stage w (c m)) g := by
    simpa only [mul_one] using each 1 (Finset.mem_insert_self _ _) g hg
  obtain ⟨B,bd⟩ := hψ.bounded
  refine ⟨ψ,hψ,norm,lift,fun x hx => each x (Finset.mem_insert_of_mem hx),
    hψ.continuous.continuousOn.congr (fun g hg => (same g hg).symm),B,?_⟩
  exact fun g hg => by rw [← same g hg]; exact bd _

#print axioms endpoint_read
#print axioms chart
#print axioms unified
end Individual
end
end Foundations.NumberTheory.AbelianSurfaces.CyclicCut
