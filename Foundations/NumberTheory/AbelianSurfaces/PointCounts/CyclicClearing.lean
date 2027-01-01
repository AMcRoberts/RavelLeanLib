import Foundations.NumberTheory.AbelianSurfaces.PointCounts.CyclicSampling
namespace Foundations.NumberTheory.AbelianSurfaces.CyclicCut
open LocalHecke Matrix PointCounts.GlobalGLn PointCounts.GLOrbitTransport
open PointCounts.GlobalGLn.Challenge ATG ATG.Phase Scalar.Places NumberField RamanujanBound.Statement
open scoped Classical NumberField.AdeleRing
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {n : ℕ} {S : Finset LocalHecke.Prime}
local notation "G" => GL (Fin n) 𝔸[ℚ]
variable [NeZero n] (w : LocalHecke.Prime)

theorem word_fixed (hw : w ∈ S) (rs : List (HeckeConstraint n S)) (k : G)
    (h : Quiet w k) (g : G) :
    (word rs (source w n)).val (g*k) = (word rs (source w n)).val g := by
  induction rs generalizing k g with
  | nil => exact source_fixed w k h g
  | cons r rs ih =>
    let p := r.p
    let a := pr p k
    let b := matrixAt p a
    let t := k * b⁻¹
    have mem : a ∈ glK p n := h.2.1 p
    have kt : Quiet w t := by
      refine ⟨?_,?_,?_⟩
      · unfold t b
        rw [map_mul,map_inv,h.1,arch_one,inv_one,one_mul]
      · unfold t b
        rw [map_mul,map_inv,matrix_at]
        exact (integralLevelGL n).mul_mem h.2.1
          ((integralLevelGL n).inv_mem (embedIntegralGL n p ⟨a,mem⟩).property)
      · have ne : w ≠ r.p := fun eq => r.hp (eq ▸ hw)
        unfold pr t b
        rw [map_mul,map_inv,matrix_at,map_mul,map_inv,projGLAt_embedGLAt_ne n ne,inv_one,mul_one]
        exact h.2.2
    have pt : pr p t = 1 := by
      unfold pr t b
      rw [map_mul,map_inv,matrix_at,map_mul,map_inv,projGLAt_embedGLAt_same]
      exact mul_inv_cancel a
    let φ := word rs (source w n)
    have inv : transport t φ = φ := Subtype.ext (funext (ih t kt))
    have move := move_sheets r t pt φ
    rw [inv] at move
    have eval : (sheets r φ).val (g*t) = (sheets r φ).val g :=
      congrFun (congrArg Subtype.val move.symm) g
    have full : g*t*b = g*k := by unfold t; rw [mul_assoc,inv_mul_cancel_right]
    change (sheets r φ).val (g*k) = _
    rw [← full]
    exact (source_word_good w hw p r.hp (r::rs) a (by rw [compact_eq]; exact mem) (g*t)).trans eval

open private archEmbed arch_archEmbed finite_archEmbed from Foundations.NumberTheory.AbelianSurfaces.PointCounts.GLOrbitTransport

def normal (g : G) := archEmbed (arch n (cleared g)) * matrixAt w (pr w (cleared g))

omit [NeZero n] in
theorem normal_off (g : G) (p : LocalHecke.Prime) (ne : p ≠ w) :
    pr p (normal w g) = 1 := by
  unfold pr normal
  rw [map_mul,finite_archEmbed,one_mul,matrix_at,projGLAt_embedGLAt_ne n ne]

theorem normal_eq (hw : w ∈ S) (g : G) (x : sourceOrbit (n:=n) w S) :
    x.val.val (normal w g) = x.val.val g := by
  let k := (normal w g)⁻¹ * cleared g
  have int : finite n (cleared g) ∈ integralLevelGL n := by
    unfold cleared
    rw [map_mul,finite_ratAdele]
    exact intFactor_spec _
  have good : Quiet w k := by
    refine ⟨?_,?_,?_⟩
    · unfold k normal
      rw [map_mul,map_inv,map_mul,arch_archEmbed,arch_one,mul_one,inv_mul_cancel]
    · unfold k normal
      rw [map_mul,map_inv,map_mul,finite_archEmbed,one_mul,matrix_at]
      exact (integralLevelGL n).mul_mem ((integralLevelGL n).inv_mem
        (embedIntegralGL n w ⟨_,int w⟩).property) int
    · unfold pr k normal
      rw [map_mul (finite n),map_inv (finite n),map_mul (finite n),finite_archEmbed,one_mul,matrix_at,map_mul,map_inv,
        projGLAt_embedGLAt_same]
      exact inv_mul_cancel (pr w (cleared g))
  have fix : ∀ φ ∈ sourceOrbit (n:=n) w S, ∀ z, φ.val (z*k) = φ.val z := by
    intro φ hφ
    change φ ∈ Submodule.span ℂ _ at hφ
    induction hφ using Submodule.span_induction with
    | mem φ h =>
      obtain ⟨rs,rfl⟩ := h
      exact word_fixed w hw rs k good
    | zero => exact fun _ => rfl
    | add a b _ _ ha hb => exact fun z => congrArg₂ (· + ·) (ha z) (hb z)
    | smul c a _ ha => exact fun z => congrArg (c * ·) (ha z)
  have eq := fix x.val x.property (normal w g)
  unfold k at eq
  rw [mul_inv_cancel_left] at eq
  exact eq.symm.trans (x.val.property.2.2.1 _ _)
def blend (c : Sites n) : space n →ₗ[ℂ] space n :=
  c.sum fun g a => a • transport (normal w g)

omit [NeZero n] in
theorem blend_eval (c : Sites n) (φ : space n) (z : G) :
    (blend w c φ).val z = ∑ g ∈ c.support, c g * φ.val (z * normal w g) := by
  simp only [blend,Finsupp.sum,LinearMap.sum_apply,LinearMap.smul_apply,
    Submodule.coe_sum,Finset.sum_apply,Submodule.coe_smul_of_tower,Pi.smul_apply,
    smul_eq_mul]
  rfl

theorem blend_one (hw : w ∈ S) (c : Sites n) (x : sourceOrbit (n:=n) w S) :
    (blend w c x.val).val 1 = (realize c x.val).val 1 := by
  rw [blend_eval,probe_eq w c x]
  exact Finset.sum_congr rfl fun g _ => by rw [one_mul,normal_eq w hw _ x]

omit [NeZero n] in
theorem blend_sheets (hw : w ∈ S) (c : Sites n) (r : HeckeConstraint n S)
    (φ : space n) : sheets r (blend w c φ) = blend w c (sheets r φ) := by
  simp only [blend,Finsupp.sum,LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul]
  exact Finset.sum_congr rfl fun g _ => congrArg (c g • ·)
    (move_sheets r _ (normal_off w g r.p (fun h => r.hp (h.symm ▸ hw))) φ)

theorem blend_unramified (hw : w ∈ S) (c : Sites n) (p : LocalHecke.Prime)
    (hp : p ∉ S) : IsUnramified p (blend w c (source w n)).val := by
  intro k hk g
  rw [blend_eval,blend_eval]
  apply Finset.sum_congr rfl
  intro a _
  have ne : p ≠ w := fun h => hp (h.symm ▸ hw)
  rw [mul_assoc,commute_at p _ (normal_off w a p ne),← mul_assoc]
  exact congrArg (c a * ·) (source_good w p ne k hk _)
theorem blend_global (c : Sites n) (p : LocalHecke.Prime) (g : G) :
    (blend w c (source w n)).val (g * centralStep n p) =
      (blend w c (source w n)).val g := by
  rw [blend_eval,blend_eval]
  apply Finset.sum_congr rfl
  intro a _
  rw [mul_assoc,centre_comm,← mul_assoc,source_centre]

theorem primal_samples (hw : w ∈ S) :
    ∃ (β : LocalHecke.Prime → Fin n → ℂ) (φ : ℕ → space n),
      (∀ m, IsCuspForm (φ m).val ∧ (φ m).val 1 = 1 ∧
        ∀ p ∉ S, IsUnramified p (φ m).val) ∧
      ∀ r : HeckeConstraint n S, ∃ k, ∀ m ≥ k,
        ∑ᶠ y ∈ MulAction.orbit (maximalCompact n r.p)
          (QuotientGroup.mk (heckeMatrix r.ϖ r.j) : LocalGL r.p n ⧸ maximalCompact n r.p),
          (φ m).val (1 * matrixAt r.p y.out) = r.expected β * (φ m).val 1 := by
  obtain ⟨β,c,L,hc,_,steps⟩ := sampled_forms (n:=n) w hw
  let φ (m : ℕ) := blend w (c m) (source w n)
  have one (m : ℕ) : (φ m).val 1 = 1 :=
    (blend_one w hw (c m) (start w S)).trans (hc m).2
  refine ⟨β,φ,fun m => ?_,fun r => ?_⟩
  · obtain ⟨cont,bd,left,z⟩ := (φ m).property
    refine ⟨⟨?_,cont,bd,left,z⟩,one m,blend_unramified w hw (c m)⟩
    intro h
    exact one_ne_zero ((one m).symm.trans (congrFun h 1))
  obtain ⟨k,hk⟩ := steps r (start w S)
  refine ⟨k,fun m hm => ?_⟩
  let _ := localSheetsGLFintype r.p n r.j r.hj
  let f := fun a : LocalGL r.p n => (φ m).val (1 * matrixAt r.p a)
  have right (a b : LocalGL r.p n) (hb : b ∈ glK r.p n) : f (a*b) = f a := by
    unfold f
    rw [map_mul,← mul_assoc]
    exact blend_unramified w hw (c m) _ r.hp b (by rw [compact_eq]; exact hb) _
  have sum : ∑ᶠ y ∈ MulAction.orbit (maximalCompact n r.p)
      (QuotientGroup.mk (heckeMatrix r.ϖ r.j) : LocalGL r.p n ⧸ maximalCompact n r.p),
      (φ m).val (1 * matrixAt r.p y.out) = (sheets r (φ m)).val 1 := by
    rw [compact_eq,uniformizer_eq _ n r.ϖ r.hϖ r.j,read_sheets]
    exact orbit_sum (glK r.p n) (glHecke r.p n r.j) f right
  rw [sum]
  unfold φ
  rw [blend_sheets w hw]
  exact (blend_one w hw (c m) (action w r (start w S))).trans
    ((hk m hm).trans (congrArg (r.expected β * ·) (blend_one w hw (c m) (start w S)).symm))

omit [NeZero n] in
theorem drop_component (a : G) (p : LocalHecke.Prime) (ha : finite n a ∈ integralLevelGL n)
    (φ : space n) (h : IsUnramified p φ.val) :
    transport a φ = transport (a * (matrixAt p (pr p a))⁻¹) φ := by
  apply Subtype.ext
  funext g
  have mem : (pr p a)⁻¹ ∈ maximalCompact n p := by
    rw [compact_eq]
    exact (glK p n).inv_mem (ha p)
  change φ.val (g*a) = φ.val (g*(a*(matrixAt p (pr p a))⁻¹))
  rw [← mul_assoc,← map_inv,h _ mem]

omit [NeZero n] in
theorem integral_shift (a : G) (ha : finite n a ∈ integralLevelGL n)
    (p : LocalHecke.Prime) (φ : space n) (h : IsUnramified p φ.val) :
    IsUnramified p (transport a φ).val ∧
    ∀ r : HeckeConstraint n S, r.p = p → sheets r (transport a φ) = transport a (sheets r φ) := by
  let t := a * (matrixAt p (pr p a))⁻¹
  have off : pr p t = 1 := by
    unfold pr t
    rw [map_mul (finite n),map_inv (finite n),matrix_at,map_mul,map_inv,projGLAt_embedGLAt_same]
    exact mul_inv_cancel _
  rw [drop_component a p ha φ h]
  constructor
  · intro k hk g
    change φ.val (g * matrixAt p k * t) = φ.val (g*t)
    rw [mul_assoc,commute_at p t off k,← mul_assoc g t]
    exact h k hk (g*t)
  intro r eq
  subst p
  exact (move_sheets r t off φ).trans
    (drop_component a _ ha _ (compact_transport r _ φ h)).symm

omit [NeZero n] in
theorem base_value (g : G) (φ : space n) :
    (transport (cleared g)⁻¹ φ).val g = φ.val 1 := by
  let γ := intFactor (finite n g)
  change φ.val (g * (ratAdele n γ * g)⁻¹) = φ.val 1
  rw [_root_.mul_inv_rev,← mul_assoc,mul_inv_cancel,one_mul,← map_inv]
  exact (congrArg φ.val (mul_one _).symm).trans (φ.property.2.2.1 γ⁻¹ 1)

def goodMoves (n : ℕ) (S : Finset LocalHecke.Prime) : Subgroup (GL (Fin n) 𝔸[ℚ]) :=
  Subgroup.closure {z | ∃ p ∉ S, ∃ k ∈ maximalCompact n p, matrixAt p k = z}

omit [NeZero n] in
theorem same_value (φ : space n) (hu : ∀ p ∉ S, IsUnramified p φ.val)
    (g : G) (γ : GL (Fin n) ℚ) (u : goodMoves n S) :
    φ.val (ratAdele n γ * g * u.val) = φ.val g := by
  rw [mul_assoc,φ.property.2.2.1]
  suffices h : ∀ z ∈ goodMoves n S, ∀ x, φ.val (x*z) = φ.val x from h _ u.property g
  intro z hz
  unfold goodMoves at hz
  induction hz using Subgroup.closure_induction with
  | mem a ha =>
    obtain ⟨p,hp,k,hk,rfl⟩ := ha
    exact hu p hp k hk
  | one => exact fun x => by rw [mul_one]
  | mul a b _ _ ha hb => exact fun x => by rw [← mul_assoc,hb,ha]
  | inv a _ ha =>
    intro x
    have e := ha (x*a⁻¹)
    rw [inv_mul_cancel_right] at e
    exact e.symm

theorem all_centres (hw : w ∈ S) :
    ∃ (β : LocalHecke.Prime → Fin n → ℂ) (Φ : G → ℕ → space n),
      (∀ g m, IsCuspForm (Φ g m).val ∧ (Φ g m).val g = 1 ∧
        ∀ p ∉ S, IsUnramified p (Φ g m).val) ∧
      ∀ r : HeckeConstraint n S, ∃ k, ∀ m ≥ k, ∀ g : G, ∀ γ : GL (Fin n) ℚ, ∀ u : goodMoves n S,
        let z := ratAdele n γ * g * u.val
        ∑ᶠ y ∈ MulAction.orbit (maximalCompact n r.p)
          (QuotientGroup.mk (heckeMatrix r.ϖ r.j) : LocalGL r.p n ⧸ maximalCompact n r.p),
          (Φ g m).val (z * matrixAt r.p y.out) = r.expected β * (Φ g m).val z := by
  obtain ⟨β,φ,laws,read⟩ := primal_samples (n:=n) w hw
  let Φ (g : G) (m : ℕ) := transport (cleared g)⁻¹ (φ m)
  have integral_inv (g : G) : finite n (cleared g)⁻¹ ∈ integralLevelGL n := by
    rw [map_inv]
    apply (integralLevelGL n).inv_mem
    unfold cleared
    rw [map_mul,finite_ratAdele]
    exact intFactor_spec _
  have unr (g : G) (m : ℕ) (p : LocalHecke.Prime) (hp : p ∉ S) :
      IsUnramified p (Φ g m).val :=
    (integral_shift (S:=S) _ (integral_inv g) p (φ m) ((laws m).2.2 p hp)).1
  refine ⟨β,Φ,fun g m => ?_,fun r => ?_⟩
  · have one : (Φ g m).val g = 1 := (base_value g (φ m)).trans (laws m).2.1
    obtain ⟨cont,bd,left,z⟩ := (Φ g m).property
    refine ⟨⟨?_,cont,bd,left,z⟩,one,unr g m⟩
    exact fun h => one_ne_zero (one.symm.trans (congrFun h g))
  obtain ⟨k,hk⟩ := read r
  refine ⟨k,fun m hm g γ u => ?_⟩
  dsimp only
  have mv : sheets r (Φ g m) = transport (cleared g)⁻¹ (sheets r (φ m)) :=
    (integral_shift _ (integral_inv g) r.p (φ m) ((laws m).2.2 r.p r.hp)).2 r rfl
  have ur (p : LocalHecke.Prime) (hp : p ∉ S) :=
    compact_transport r p (Φ g m) (unr g m p hp)
  rw [as_sum r _ (unr g m _ r.hp),same_value _ ur,same_value _ (unr g m),mv,
    base_value,← as_sum r _ ((laws m).2.2 _ r.hp) 1,hk m hm]
  exact congrArg (r.expected β * ·) (base_value g (φ m)).symm

/-- The normalization determines the functional at fixed Satake parameters. -/
theorem dual_unique (α : LocalHecke.Prime → Fin n → ℂ)
    (L M : Module.Dual ℂ ↥(sourceOrbit (n:=n) w S))
    (ln : L (start w S) = 1) (mn : M (start w S) = 1)
    (ll : ∀ r : HeckeConstraint n S, ∀ x, L (action w r x) = r.expected α * L x)
    (ml : ∀ r : HeckeConstraint n S, ∀ x, M (action w r x) = r.expected α * M x) : L = M := by
  apply LinearMap.ext
  intro x
  obtain ⟨m,hx⟩ := covers_orbit w x
  have table (P : Module.Dual ℂ ↥(sourceOrbit (n:=n) w S)) (norm : P (start w S) = 1)
      (law : ∀ r : HeckeConstraint n S, ∀ y, P (action w r y) = r.expected α * P y) :
      ∃ b : readings w α S m, ∀ i, b.val i = P i.val := by
    obtain ⟨c,hc⟩ := finite_readout w P (windowTests n w S m)
    refine ⟨⟨fun i => P i.val,probe w c,⟨c,rfl⟩,
      fun i => (hc _ i.property).symm,?_,?_⟩,fun _ => rfl⟩
    · exact (hc _ (starts _ _ _ m)).trans norm
    · intro r y hy ht
      exact (hc _ ht).trans ((law r y).trans (congrArg (r.expected α * ·) (hc _ hy).symm))
  obtain ⟨b,hb⟩ := table L ln ll
  obtain ⟨d,hd⟩ := table M mn ml
  rw [unique_readings w α m b d] at hb
  exact LinearMap.eqOn_span (f:=L) (g:=M) (s:=↑(windowTests n w S m))
    (fun ⦃a⦄ ha => (hb ⟨a,ha⟩).symm.trans (hd ⟨a,ha⟩)) hx
#print axioms dual_unique
#print axioms primal_samples
#print axioms all_centres
end
end Foundations.NumberTheory.AbelianSurfaces.CyclicCut
