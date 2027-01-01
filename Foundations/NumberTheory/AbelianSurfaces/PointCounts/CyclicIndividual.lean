import Foundations.NumberTheory.AbelianSurfaces.PointCounts.CyclicFrameRigidity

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

/-- Keep the same coefficients at all arguments, before taking any sheet sum. -/
def stage (c : Sites n) := blend w c (source w n)

theorem total (hw : w ∈ S) (c : Sites n) (rs : List Rows) :
    (word rs (stage w c)).val 1 = probe w c (node w rs) := by
  rw [stage,blend_word w hw,blend_one w hw c (node w rs),probe_eq]

theorem survival (hw : w ∈ S) :
    ∃ (α : LocalHecke.Prime → Fin n → ℂ) (c : ℕ → Sites n),
      (∀ r : Rows, r.j = n → r.expected α = 1) ∧
      (∀ m, IsCuspForm (stage w (c m)).val ∧
        (stage w (c m)).val 1 = 1) ∧
      ∀ rs : List Rows, ∃ k, ∀ m ≥ k,
        (word rs (stage w (c m))).val 1 = profile α rs := by
  obtain ⟨α,L,top,one,law,_,b,hb,_⟩ := sampling_survival (n:=n) w hw
  have sampled (m : ℕ) : ∃ c : Sites n, ∀ x ∈ windowTests n w S m, probe w c x = L x := by
    obtain ⟨_,⟨c,rfl⟩,eq,_,_⟩ := (b.val m).property
    exact ⟨c,fun x hx => (eq ⟨x,hx⟩).symm.trans (hb m ⟨x,hx⟩)⟩
  choose c read using sampled
  refine ⟨α,c,top,fun m => ?_,fun rs => ?_⟩
  · have e : (stage w (c m)).val 1 = 1 :=
      (total w hw _ []).trans ((read m _ (starts _ _ _ m)).trans one)
    obtain ⟨co,bd,left,z⟩ := (stage w (c m)).property
    exact ⟨⟨fun h => one_ne_zero (e.symm.trans (congrFun h 1)),co,bd,left,z⟩,e⟩
  have value (ts : List Rows) : L (node w ts) = profile α ts := by
    induction ts with
    | nil => exact one
    | cons r ts ih => exact (law r (node w ts)).trans (congrArg (r.expected α * ·) ih)
  obtain ⟨k,hk⟩ := reaches w rs
  exact ⟨k,fun m hm => (total w hw _ rs).trans
    ((read m _ (node_in w rs (retained w hm rs hk))).trans (value rs))⟩

theorem smooth_stage (c : Sites n) : stage w c ∈ smooth w n := by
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
  exact h

theorem scale_stage (c : Sites n) : stage w c ∈ scaleFixed n := by
  have base : source w n ∈ scaleFixed n := by
    unfold source
    split
    · rename_i hn
      exact fun t pos g => radial_scale (NeZero.pos n) (packet w hn) g t pos
    exact fun _ _ _ => rfl
  have kids : blend w c (source w n) ∈ scaleFixed n := by
    simp only [blend,Finsupp.sum,LinearMap.sum_apply,LinearMap.smul_apply]
    exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (scale_move base _)
  exact kids

/-- Keep all local shifts and all compatible translates on one product. -/
theorem cancel_at (c : ℕ → Sites n) (ρ : Reader) (k : ℕ) (lo : 0 < k) (hi : k < n) (g : G) :
    ∃ (a : LocalTypes w n → Fin n → Fin n → AdeleClass ℚ)
      (s : LocalTypes w n → ℂ) (l : List (LocalTypes w n)),
      (∀ i, s i ≠ 1) ∧ LocalSteps w g k a ∧ ∀ t : G, pr w t ∈ glK w n →
        Cancellation.product a s l
          (sectionAt k (g*t) (ρ.field fun m => stage w (c m))) = 0 := by
  obtain ⟨a,s,neList,ne,step,kill⟩ := local_product w g k lo hi
  refine ⟨a,s,neList,ne,step,fun t ht => ?_⟩
  let D := Cancellation.product a s neList
  let φ (m : ℕ) := stage w (c m)
  have van (m : ℕ) : D (sectionAt k (g*t) (φ m).val) = 0 := by
    have h : seed w ∈ killed w k g D := kill
    have src := source_killed w (lt_of_le_of_lt lo hi) h
    have kids : stage w (c m) ∈ killed w k g D := by
      simp only [stage,blend,Finsupp.sum,LinearMap.sum_apply,LinearMap.smul_apply]
      exact Submodule.sum_mem _ (fun a _ => Submodule.smul_mem _ _
        (shifted_killed w src _ (normal_good w a)))
    exact kids t ht
  funext z
  have e := Cancellation.through_reader a s neList ρ (fun m => sectionAt k (g*t) (φ m).val) z
  refine e.trans ?_
  change ρ.L (fun m => D (sectionAt k (g*t) (φ m).val) z) = 0
  simp only [van,Pi.zero_apply]
  exact map_zero ρ.L

theorem cancel (c : ℕ → Sites n) (ρ : Reader) :
    FiniteCancellation w (ρ.field (fun m => stage w (c m))) := by
  intro k lo hi g
  obtain ⟨a,s,l,ne,_,kill⟩ := cancel_at w c ρ k lo hi g
  have one : pr w (1:G) ∈ glK w n := by
    rw [pr,map_one,map_one]
    exact (glK w n).one_mem
  exact ⟨a,s,l,ne,by simpa only [mul_one] using kill 1 one⟩

theorem cusp_of_finite {f : G → ℂ} (h : FiniteCancellation w f) :
    IsCuspidal f := by
  intro meas borel μ haar k lo hi g
  let _ : SecondCountableTopology (AdeleClass ℚ) := secondCountableAdele
  obtain ⟨a,s,l,ne,van⟩ := h k lo hi g
  exact Cancellation.cancels a s μ ne _ l van

theorem cusp (c : ℕ → Sites n) (ρ : Reader) :
    IsCuspidal (ρ.field (fun m => stage w (c m))) :=
  cusp_of_finite w (cancel w c ρ)

theorem finite_cont_of_level (f : G → ℂ)
    (hf : ∀ z : G, arch n z = 1 → levelFour w (finite n z) → ∀ g : G, f (g*z) = f g)
    (g : G) : Continuous (fun b : FiniteGL n => f (atFinite g b)) := by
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
  have h := hf (finiteEmbed (b⁻¹*a))
    (arch_finiteEmbed _) (by rw [finite_finiteEmbed]; exact ha) (g*finiteEmbed b)
  rw [mul_assoc,← finiteEmbed_mul,mul_inv_cancel_left] at h
  exact h.symm

theorem finite_cont (c : ℕ → Sites n) (ρ : Reader) (g : G) :
    Continuous (fun b : FiniteGL n => ρ.field (fun m => stage w (c m)) (atFinite g b)) :=
  finite_cont_of_level w _ (fun z ha hz y =>
    congrArg ρ.L (funext fun m => smooth_stage w (c m) z ha hz y)) g


/-- Individual path readings, including repeated places, and arbitrary
continuation words use one common point of the sampling history. -/
theorem individual (hw : w ∈ S) (c : ℕ → Sites n) (ρ : Reader)
    (rs : List Rows) (g : G) (x : List Addr) :
    rawWord rs (ρ.field (fun m => stage w (c m))) (g * endAtPath x) =
      ρ.L fun m => ∑ z ∈ (c m).support, c m z *
        (node w rs).val.val (g * endAtPath x * normal w z) := by
  rw [read_word]
  apply congrArg ρ.L
  funext m
  rw [stage,blend_word w hw,blend_eval]

theorem field_exists (hw : w ∈ S) :
    ∃ (α : LocalHecke.Prime → Fin n → ℂ) (f : G → ℂ),
      (∃ (d : ℕ → Sites n) (reader : Reader), f = reader.field (fun m => stage w (d m))) ∧
      f 1 = 1 ∧ FiniteCancellation w f ∧ IsCuspidal f ∧ (∀ γ g, f (ratAdele n γ * g) = f g) ∧
      (∀ p ∉ S, IsUnramified p f) ∧
      (∀ r : Rows, r.j = n → ∀ g, equation f α r g) ∧
      (∀ rs : List Rows, rawWord rs f 1 = profile α rs) ∧
      (∀ r : Rows, ∀ γ : GL (Fin n) ℚ, ∀ u : goodMoves n S, ∀ a : Steps,
        equation f α r (ratAdele n γ * (travel a)⁻¹ * u.val)) ∧
      (∀ g, Continuous (fun b : FiniteGL n => f (atFinite g b))) := by
  obtain ⟨α,c,top,live,read⟩ := survival (n:=n) w hw
  obtain ⟨ρ⟩ := reader_exists
  let φ := fun m => stage w (c m)
  let f := ρ.field φ
  have ur (p : LocalHecke.Prime) (hp : p ∉ S) (m : ℕ) :
      IsUnramified p (φ m).val := blend_unramified w hw _ p hp
  have cent (m : ℕ) : (⟨φ m,fun p hp => ur p hp m⟩ : spherical n S) ∈ centralSpace n S :=
    blend_global w (c m)
  have one : f 1 = 1 := (ρ.agrees (x:=fun m => (φ m).val 1) (y:=fun _ => 1)
    0 (fun m _ => (live m).2)).trans (ρ.constant 1)
  refine ⟨α,f,⟨c,ρ,rfl⟩,one,cancel w c ρ,cusp w c ρ,ρ.left φ,
    fun p hp => ρ.unramified φ p (ur p hp),?_,?_,?_,finite_cont w c ρ⟩
  · intro r hr g
    refine ρ.apply_equation φ α r g (ur _ r.hp) 0 (fun m _ => ?_)
    have u := ur _ r.hp m
    rw [equation,as_sum _ _ u,central_action r hr _ u,top r hr,one_mul]
    exact blend_global w _ _ _
  · intro rs
    obtain ⟨k,hk⟩ := read rs
    unfold f
    rw [read_word]
    exact (ρ.agrees (y:=fun _ => profile α rs) k hk).trans (ρ.constant _)
  · intro r γ u a
    obtain ⟨k,hk⟩ := read [r]
    refine ρ.apply_equation φ α r _ (ur _ r.hp) k (fun m hm => ?_)
    have stay (rs : List Rows) :
        (word rs (φ m)).val (ratAdele n γ * (travel a)⁻¹ * u.val) =
        (word rs (φ m)).val 1 := by
      rw [same_value _ (homogeneous_word _ (fun p hp => ur p hp m) rs)]
      have e := fixed_read _ (cent m) a rs 1
      rwa [one_mul] at e
    rw [equation,as_sum _ _ (ur _ r.hp m)]
    exact (stay [r]).trans ((hk m hm).trans
      (congrArg (r.expected α * ·) ((stay []).trans (live m).2).symm))

#print axioms survival
#print axioms individual
#print axioms field_exists
end Individual
end
end Foundations.NumberTheory.AbelianSurfaces.CyclicCut
