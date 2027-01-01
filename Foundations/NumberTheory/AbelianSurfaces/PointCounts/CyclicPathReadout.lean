import Foundations.NumberTheory.AbelianSurfaces.PointCounts.CyclicPathField

namespace Foundations.NumberTheory.AbelianSurfaces.CyclicCut
open LocalHecke Matrix PointCounts.GlobalGLn PointCounts.GLOrbitTransport
open PointCounts.GlobalGLn.Challenge ATG ATG.Phase Scalar.Places Scalar.Betti
open NumberField RamanujanBound.Statement Foundations.Logic.Survival
open scoped Classical NumberField.AdeleRing
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
variable {n : ℕ} {S : Finset LocalHecke.Prime}
local notation "Rows" => HeckeConstraint n S
local notation "G" => GL (Fin n) 𝔸[ℚ]
local notation "Steps" => List (CentralStep n S)
local notation "Addr" => Address n S

def transient : Submodule ℂ (ℕ → ℂ) where
  carrier := {u | ∃ k, ∀ m ≥ k, u m = 0}
  zero_mem' := ⟨0,fun _ _ => rfl⟩
  add_mem' := by
    rintro x y ⟨k,hk⟩ ⟨l,hl⟩
    refine ⟨max k l,fun m hm => ?_⟩
    rw [Pi.add_apply,hk _ (le_trans (le_max_left _ _) hm),hl _ (le_trans (le_max_right _ _) hm),add_zero]
  smul_mem' := by
    rintro c x ⟨k,hk⟩
    exact ⟨k,fun m hm => by rw [Pi.smul_apply,hk m hm,smul_zero]⟩

/-- An algebraic extension of evaluation on constant sequences modulo
eventually zero sequences. No positivity or continuity is assumed. -/
structure Reader where
  L : Module.Dual ℂ (ℕ → ℂ)
  norm : L 1 = 1
  erase : ∀ x ∈ transient, L x = 0

theorem reader_exists : Nonempty Reader := by
  have nz : (1 : ℕ → ℂ) ∉ transient := by
    rintro ⟨k,hk⟩
    exact one_ne_zero (hk k le_rfl)
  obtain ⟨L,hL,h1⟩ := LinearMap.exists_extend_of_notMem
    (0 : Module.Dual ℂ transient) nz (1:ℂ)
  exact ⟨⟨L,h1,fun x hx => LinearMap.congr_fun hL (⟨x,hx⟩ : transient)⟩⟩

namespace Reader
variable (ρ : Reader)

theorem agrees {x y : ℕ → ℂ} (k : ℕ) (h : ∀ m ≥ k, x m = y m) : ρ.L x = ρ.L y := by
  apply sub_eq_zero.mp
  rw [← map_sub]
  exact ρ.erase _ ⟨k,fun m hm => sub_eq_zero.mpr (h m hm)⟩

theorem constant (c : ℂ) : ρ.L (fun _ => c) = c := by
  have e : (fun _ : ℕ => c) = c • (1:ℕ → ℂ) := funext fun _ => (mul_one c).symm
  rw [e,map_smul,ρ.norm,smul_eq_mul,mul_one]

def field (φ : ℕ → space n) (g : G) := ρ.L (fun m => (φ m).val g)

theorem left (φ : ℕ → space n) (γ : GL (Fin n) ℚ) (g : G) :
    ρ.field φ (ratAdele n γ * g) = ρ.field φ g :=
  congrArg ρ.L (funext fun m => (φ m).property.2.2.1 _ _)

theorem unramified (φ : ℕ → space n) (p : LocalHecke.Prime)
    (h : ∀ m, IsUnramified p (φ m).val) : IsUnramified p (ρ.field φ) :=
  fun k hk g => congrArg ρ.L (funext fun m => h m k hk g)

theorem apply_equation (φ : ℕ → space n) (α : LocalHecke.Prime → Fin n → ℂ)
    (r : Rows) (g : G) (h : ∀ m, IsUnramified r.p (φ m).val)
    (k : ℕ) (valid : ∀ m ≥ k, equation (φ m).val α r g) :
    equation (ρ.field φ) α r g := by
  let _ := localSheetsGLFintype r.p n r.j r.hj
  let f := fun a : LocalGL r.p n => ρ.field φ (g * matrixAt r.p a)
  have right (a b : LocalGL r.p n) (hb : b ∈ glK r.p n) : f (a*b) = f a := by
    unfold f
    rw [map_mul,← mul_assoc,ρ.unramified φ r.p h b (by rw [compact_eq]; exact hb)]
  rw [equation,compact_eq,uniformizer_eq _ n r.ϖ r.hϖ r.j,orbit_sum _ _ f right]
  let seq := fun s : r.Sheet => fun m : ℕ => (φ m).val (g * point r s)
  change (∑ s : r.Sheet, ρ.L (seq s)) = r.expected α • ρ.L (fun m => (φ m).val g)
  rw [← map_sum,← map_smul]
  apply ρ.agrees k
  intro m hm
  rw [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  have e := valid m hm
  rw [equation,as_sum _ _ (h m),read_sheets] at e
  exact e
end Reader

/-- One scalar function on the whole adelic group. The Hecke equations
below are global at top degree and simultaneous at every listed path.
The values on paths are independent of the chosen algebraic extension. -/
theorem path_readout [NeZero n] (w : LocalHecke.Prime) (hw : w ∈ S) :
    ∃ (α : LocalHecke.Prime → Fin n → ℂ) (φ : ℕ → space n),
      (∀ m, IsCuspForm (φ m).val ∧ (φ m).val 1 = 1 ∧
        (∀ p ∉ S, IsUnramified p (φ m).val) ∧
        ∀ r : Rows, r.j = n → ∀ g : G, equation (φ m).val α r g) ∧
      ∀ ρ : Reader, ρ.field φ 1 = 1 ∧
        (∀ γ g, ρ.field φ (ratAdele n γ * g) = ρ.field φ g) ∧
        (∀ p ∉ S, IsUnramified p (ρ.field φ)) ∧
        (∀ r : Rows, r.j = n → ∀ g : G, equation (ρ.field φ) α r g) ∧
        ∀ x : List Addr, (primes x).Nodup →
        ∀ γ : GL (Fin n) ℚ, ∀ u : goodMoves n S, ∀ a : Steps, ∀ r : Rows,
          let z := ratAdele n γ * (endAtPath x * (travel a)⁻¹) * u.val
          ρ.field φ z = profile α (ancestor x) / volume x ∧ equation (ρ.field φ) α r z := by
  obtain ⟨α,b,good,valid⟩ := path_field (n:=n) w hw
  let φ (m : ℕ) := (b.val m).val.val
  have ur (p : LocalHecke.Prime) (hp : p ∉ S) (m : ℕ) :
      IsUnramified p (φ m).val := (good m).2.2.1 p hp
  refine ⟨α,φ,good,fun ρ =>
    ⟨?_,ρ.left φ,fun p hp => ρ.unramified φ p (ur p hp),?_,?_⟩⟩
  · exact (ρ.agrees (x:=fun m => (φ m).val 1) (y:=fun _ => 1) 0
      (fun m _ => (good m).2.1)).trans (ρ.constant 1)
  · intro r top g
    exact ρ.apply_equation φ α r g (ur r.p r.hp) 0 (fun m _ => (good m).2.2.2 r top g)
  intro x dist γ u a r
  obtain ⟨k,hk⟩ := valid (ancestor x) [] r
  let z := ratAdele n γ * (endAtPath x * (travel a)⁻¹) * u.val
  refine ⟨?_,ρ.apply_equation φ α r z (ur r.p r.hp) k
    (fun m hm => (hk m hm x rfl dist γ u a).2)⟩
  refine (ρ.agrees (x:=fun m => (φ m).val z) (y:=fun _ => profile α (ancestor x) / volume x)
    k (fun m hm => ?_)).trans (ρ.constant _)
  exact (hk m hm x rfl dist γ u a).1.trans
    (congrArg (· / volume x) (mul_one _))


/-- On finitely many sites the one readout is a finite linear combination
of representatives above any prescribed level. -/
theorem Reader.window (ρ : Reader) (φ : ℕ → space n) (k : ℕ) (F : Finset G) :
    ∃ c : {m : ℕ // k ≤ m} →₀ ℂ, ∀ g ∈ F,
      c.sum (fun m a => a * (φ m.val).val g) = ρ.field φ g := by
  let seq := fun g : G => fun m : ℕ => (φ m).val g
  let W := Submodule.span ℂ (↑(F.image seq) : Set (ℕ → ℂ))
  let _ : FiniteDimensional ℂ W :=
    FiniteDimensional.span_of_finite ℂ (F.image seq).finite_toSet
  let ev (m : {m : ℕ // k ≤ m}) : Module.Dual ℂ W :=
    { toFun := fun x => x.val m.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have h : ⨅ m, LinearMap.ker (ev m) ≤ LinearMap.ker (ρ.L.domRestrict W) := by
    intro x hx
    apply LinearMap.mem_ker.mpr
    exact ρ.erase x.val ⟨k,fun m hm =>
      LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp hx ⟨m,hm⟩)⟩
  have mem := FiniteDimensional.mem_span_of_iInf_ker_le_ker (L:=ev) (K:=ρ.L.domRestrict W) h
  obtain ⟨c,hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp mem
  refine ⟨c,fun g hg => ?_⟩
  have inW : seq g ∈ W := Submodule.subset_span (Finset.mem_image.mpr ⟨g,hg,rfl⟩)
  have e := LinearMap.congr_fun hc (⟨seq g,inW⟩ : W)
  simp only [Finsupp.sum,LinearMap.sum_apply,LinearMap.smul_apply] at e
  exact e

theorem shared_field [NeZero n] (w : LocalHecke.Prime) (hw : w ∈ S) :
    ∃ (α : LocalHecke.Prime → Fin n → ℂ) (f : G → ℂ),
      f 1 = 1 ∧ (∀ γ g, f (ratAdele n γ * g) = f g) ∧
      (∀ p ∉ S, IsUnramified p f) ∧
      (∀ r : Rows, r.j = n → ∀ g : G, equation f α r g) ∧
      (∀ F : Finset G, ∃ ψ : spherical n S, IsCuspForm ψ.val.val ∧ ψ.val.val 1 = 1 ∧
        (∀ r : Rows, r.j = n → ∀ g : G, equation ψ.val.val α r g) ∧
        ∀ g ∈ F, ψ.val.val g = f g) ∧
      ∀ x : List Addr, (primes x).Nodup →
        ∀ γ : GL (Fin n) ℚ, ∀ u : goodMoves n S, ∀ a : Steps, ∀ r : Rows,
          let z := ratAdele n γ * (endAtPath x * (travel a)⁻¹) * u.val
          f z = profile α (ancestor x) / volume x ∧ equation f α r z := by
  obtain ⟨α,φ,good,read⟩ := path_readout (n:=n) w hw
  obtain ⟨ρ⟩ := reader_exists
  obtain ⟨one,left,unr,top,paths⟩ := read ρ
  let f := ρ.field φ
  let b (m : ℕ) : spherical n S := ⟨φ m,(good m).2.2.1⟩
  refine ⟨α,f,one,left,unr,top,?_,paths⟩
  · intro F
    obtain ⟨c,hc⟩ := ρ.window φ 0 (insert 1 F)
    let ψ : spherical n S := c.sum fun m a => a • b m.val
    have exactF (g) (hg : g ∈ insert (1:G) F) : ψ.val.val g = f g := by
      unfold ψ
      simp only [Finsupp.sum,Submodule.coe_sum,Finset.sum_apply,Submodule.coe_smul_of_tower,
        Pi.smul_apply,smul_eq_mul]
      exact hc g hg
    have norm := (exactF 1 (Finset.mem_insert_self _ _)).trans one
    obtain ⟨co,bd,left,z⟩ := ψ.val.property
    refine ⟨ψ,⟨fun h => one_ne_zero (norm.symm.trans (congrFun h 1)),co,bd,left,z⟩,
      norm,?_,fun g hg => exactF g (Finset.mem_insert_of_mem hg)⟩
    intro r hr g
    have each (m : ℕ) : (sheets r (φ m)).val g = r.expected α * (φ m).val g :=
      (as_sum r (φ m) ((good m).2.2.1 _ r.hp) g).symm.trans ((good m).2.2.2 r hr g)
    rw [equation,as_sum r _ (ψ.property _ r.hp)]
    change (onForms r ψ).val.val g = _
    unfold ψ
    simp only [Finsupp.sum,map_sum,map_smul,Submodule.coe_sum,Finset.sum_apply,
      Submodule.coe_smul_of_tower,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    exact (congrArg (c m * ·) (each m.val)).trans (mul_left_comm _ _ _)
#print axioms shared_field
#print axioms path_readout
end
end Foundations.NumberTheory.AbelianSurfaces.CyclicCut
