import Foundations.NumberTheory.AbelianSurfaces.PointCounts.CyclicReverseGenerator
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


open private secondCountableAdele from Foundations.NumberTheory.AbelianSurfaces.PointCounts.GLOrbitTransport
namespace Individual
local notation "P" => LocalHecke.Prime
namespace FullHistory
open Preselect

attribute [local instance] routeFinite
namespace HeckeGame
namespace Reverse
variable (D X : ℕ → ℕ → ℂ)
open Occupation

/-- Remove all transients and all earlier demands before testing the next row. -/
def previous (k : ℕ) : Submodule ℂ (ℕ → ℂ) :=
  transient ⊔ Submodule.span ℂ (Set.range (InvariantMove.prefixRows D k))

theorem erase_previous (k : ℕ) (ρ : Reader) (prior : Prior D k ρ) :
    previous D k ≤ LinearMap.ker ρ.L := by
  apply sup_le
  · exact fun x hx => LinearMap.mem_ker.mpr (ρ.erase x hx)
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact LinearMap.mem_ker.mpr (prior i)

/-- A forced reading is a multiple of the normalization coordinate in the
actual quotient. This criterion also covers the passing singleton. -/
theorem singleton_iff (k : ℕ) (live : Nonempty (Level D X k)) (z : ℂ) :
    palette D k = {z} ↔
      (previous D k).mkQ (D k) = z • (previous D k).mkQ 1 := by
  obtain ⟨ρ,prior⟩ := (playable D X k).mp live
  have kernel (r : Reader) (pr : Prior D k r) (h : D k - z • (1 : ℕ → ℂ) ∈ previous D k) :
      r.L (D k) = z := by
    have hit := LinearMap.mem_ker.mp (erase_previous D k r pr h)
    rw [map_sub,map_smul,r.norm,smul_eq_mul,mul_one] at hit
    exact sub_eq_zero.mp hit
  conv_rhs => rw [← map_smul,← sub_eq_zero,← map_sub,← LinearMap.mem_ker,Submodule.ker_mkQ]
  constructor
  · intro eq
    have fixed (r : Reader) (pr : Prior D k r) : r.L (D k) = z := by
      have h : r.L (D k) ∈ palette D k := ⟨r,pr,rfl⟩
      rw [eq] at h
      exact Set.mem_singleton_iff.mp h
    by_contra out
    obtain ⟨l,hl,hx⟩ := LinearMap.exists_extend_of_notMem
      (0 : Module.Dual ℂ (previous D k)) out (1 : ℂ)
    have kills (v) (hv : v ∈ previous D k) : l v = 0 :=
      LinearMap.congr_fun hl (⟨v,hv⟩ : previous D k)
    let σ : Reader := {
      L := ρ.L + (l - l 1 • ρ.L)
      norm := by
        rw [LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,
          ρ.norm,smul_eq_mul,mul_one,sub_self,add_zero]
      erase := fun v hv => by
        rw [LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,
          ρ.erase v hv,kills v (Submodule.mem_sup_left hv),smul_zero,sub_zero,add_zero] }
    have pr : Prior D k σ := by
      intro i
      have mem : D i ∈ previous D k :=
        Submodule.mem_sup_right (Submodule.subset_span ⟨i,rfl⟩)
      change ρ.L (D i) + (l (D i) - l 1 * ρ.L (D i)) = 0
      rw [prior i,kills _ mem,mul_zero,sub_zero,add_zero]
    have clash := fixed σ pr
    change ρ.L (D k) + (l (D k) - l 1 * ρ.L (D k)) = z at clash
    rw [fixed ρ prior,add_eq_left] at clash
    rw [map_sub,map_smul,smul_eq_mul,mul_comm z,clash] at hx
    exact one_ne_zero hx.symm
  intro h
  ext y
  constructor
  · rintro ⟨r,pr,rfl⟩
    exact Set.mem_singleton_iff.mpr (kernel r pr h)
  intro hy
  exact ⟨ρ,prior,(kernel ρ prior h).trans (Set.mem_singleton_iff.mp hy).symm⟩

variable (α : LocalHecke.Prime → Fin n → ℂ) (c : ℕ → Sites n)
  (q : ℕ → HeckeConstraint n S) (z : ℕ → GL (Fin n) 𝔸[ℚ])

/-- Filter the indexed sheets before evaluating any stage or deciding any row. -/
def filtered (k l : ℕ) : Set ℂ := {y | ∃ a : {m : ℕ // l ≤ m} →₀ ℂ,
  let d := a.sum fun i t => t • c i.val
  let f := (stage w d).val
  f 1 = 1 ∧ (∀ i : Fin k, rowValue α f (q i) (z i) = 0) ∧
    rowValue α f (q k) (z k) = y}

theorem filtered_eq (hw : w ∈ S) (k l : ℕ) :
    filtered w α c q z k l = generated w α c q z k l := by
  ext y
  unfold filtered generated
  simp only [Set.mem_ofPred_eq]
  apply exists_congr
  intro a
  let d := a.sum fun i t => t • c i.val
  have read (i : ℕ) : rowValue α (stage w d).val (q i) (z i) =
      (residual w (q i) ((q i).expected α) d).val (z i) := by
    rw [rowValue,trace_stage,residual_apply]
  have prior (i : Fin k) : rowValue α (stage w d).val (q i) (z i) = 0 ↔
      CyclicCut.equation (stage w d).val α (q i) (z i) := by
    have ur : IsUnramified (q i).p (stage w d).val := blend_unramified w hw _ _ (q i).hp
    rw [read,CyclicCut.equation,as_sum _ _ ur]
    exact sub_eq_zero
  change ((stage w d).val 1 = 1 ∧
    (∀ i : Fin k, rowValue α (stage w d).val (q i) (z i) = 0) ∧
    rowValue α (stage w d).val (q k) (z k) = y) ↔ _
  rw [forall_congr' prior,read k]

/-- Prior payments are taken modulo the reached, central, recut and
complete sheet equations on the same coefficient space. -/
def paid (F : Finset LocalHecke.Prime) (k : ℕ) : Prop :=
  test w α (q k) (z k) ∈ UnitExclusion.spaceOf w F α S ⊔
    Submodule.span ℂ (Set.range fun i : Fin k => test w α (q i) (z i))

theorem linked_paid (F : Finset LocalHecke.Prime) (k : ℕ) (i : Fin k)
    (same : label (q i) = label (q k)) (h : Link w F S (z k) (z i)) :
    paid w α q z F k := by
  let a := test w α (q k) (z k)
  let b := test w α (q i) (z i)
  have diff : a-b ∈ UnitExclusion.spaceOf w F α S := by
    have eq : a-b = defect w α [q k] (z k) - defect w α [q k] (z i) := by
      obtain ⟨op,val⟩ := same_label (q i) (q k) same
      apply LinearMap.ext
      intro x
      simp only [a,b,test,LinearMap.sub_apply,LinearMap.coe_mk,AddHom.coe_mk,residual,
        op,val,defect,profile,List.map_singleton,List.prod_singleton]
      rfl
    rw [eq]
    exact Submodule.subset_span (UnitExclusion.Row.orbit _ _ h _)
  exact Submodule.mem_sup.mpr ⟨a-b,diff,b,Submodule.subset_span ⟨i,rfl⟩,sub_add_cancel _ _⟩

theorem prior_paid (F : Finset LocalHecke.Prime) (k : ℕ)
    (h : Reached w F S (z k) ∨ (q k).j = n) : paid w α q z F k := by
  apply Submodule.mem_sup_left
  apply Submodule.subset_span
  change UnitExclusion.Row w F S α (test w α (q k) (z k))
  rcases h with live | top
  · have e : test w α (q k) (z k) = defect w α [q k] (z k) := by
      apply LinearMap.ext
      intro x
      simp only [test,defect,LinearMap.coe_mk,AddHom.coe_mk,profile,List.map_singleton,
        List.prod_singleton]
      rfl
    rw [e]
    exact .root _ live _
  exact .central _ _ top

theorem filtration_audit (F : Finset LocalHecke.Prime) (hw : w ∈ S) (hn : 1 < n) :
    ∃ (β : LocalHecke.Prime → Fin n → ℂ) (e : ℕ → Sites n),
      JointRows w F β e S ∧ (∀ m, (stage w (e m)).val 1 = 1) ∧
      ∀ (r : ℕ → Rows) (y : ℕ → G),
        let D := checks w β e r y
        let X := samples w e y
        ∀ k, (∀ l, filtered w β e r y k l = generated w β e r y k l) ∧
          (Nonempty (Level D X k) → paid w β r y F k →
            Nonempty (Level D X (k+1)) ∧ ∀ b, ¬ Relation D k b) ∧
          (FirstEmpty (Level D X) (k+1) →
            ¬ paid w β r y F k ∧ ¬ Reached w F S (y k) ∧ (r k).j < n ∧
            (∀ i : Fin k, label (r i) = label (r k) → ¬ Link w F S (y k) (y i)) ∧
            ∃ t : ℂ, t ≠ 0 ∧
              (∃ cut, ∀ l ≥ cut, filtered w β e r y k l = {t}) ∧
              (previous D k).mkQ (D k) = t • (previous D k).mkQ 1 ∧
              (previous D k).mkQ (D k) ≠ 0) := by
  obtain ⟨β,e,joint,norm,clear,_,_⟩ := UnitExclusion.no_unit_on_history w F hw hn
  refine ⟨β,e,joint,norm,?_⟩
  intro r y V marks k
  have step (live : Nonempty (Level V marks k)) (mem : paid w β r y F k) :
      Nonempty (Level V marks (k+1)) ∧ ∀ b, ¬ Relation V k b := by
    obtain ⟨ρ,prior⟩ := (playable V marks k).mp live
    obtain ⟨x,hx,b,hb,eq⟩ := Submodule.mem_sup.mp mem
    rw [Submodule.mem_span_range_iff_exists_fun] at hb
    obtain ⟨a,ha⟩ := hb
    let weights : Fin (k+1) → ℂ := Fin.snoc (-a) 1
    have decomp : (∑ i : Fin (k+1), weights i • test w β (r i) (y i)) = x := by
      rw [Fin.sum_univ_castSucc]
      simp only [weights,Fin.snoc_last,Fin.snoc_castSucc,Pi.neg_apply,neg_smul,
        Finset.sum_neg_distrib,one_smul]
      change -(∑ i : Fin k, a i • test w β (r i) (y i)) + test w β (r k) (y k) = x
      rw [ha,← eq,add_comm,add_neg_cancel_right]
    obtain ⟨cut,hcut⟩ := clear (k+1) (fun i => r i) (fun i => y i)
    have kills : (∑ i : Fin (k+1), weights i • V i) ∈ transient := by
      refine ⟨cut,?_⟩
      intro m hm
      rw [Finset.sum_apply]
      exact hcut m hm weights (decomp.symm ▸ hx)
    have last := ρ.erase _ kills
    rw [map_sum,Fin.sum_univ_castSucc] at last
    have old : (∑ i : Fin k, ρ.L (weights i.castSucc • V i.castSucc)) = 0 :=
      Finset.sum_eq_zero fun i _ => by
        rw [map_smul,show ρ.L (V i.castSucc) = 0 from prior i,smul_zero]
    rw [old,zero_add,show weights (Fin.last k) = 1 from Fin.snoc_last _ _,one_smul] at last
    have passes : (0 : ℂ) ∈ palette V k := ⟨ρ,prior,last⟩
    refine ⟨(next_iff V marks k).mpr passes,?_⟩
    intro a h
    have clash := recover V k h passes
    rw [mul_zero] at clash
    exact one_ne_zero clash.symm
  refine ⟨filtered_eq w β e r y hw k,step,?_⟩
  intro h
  have live := h.1 k (Nat.lt_succ_self _)
  have fresh : ¬ paid w β r y F k := fun mem =>
    (h.2 _ le_rfl).false (Classical.choice (step live mem).1)
  obtain ⟨t,nz,hp,_,_⟩ := first_missing V marks k h
  have other := fun h => fresh (prior_paid w β r y F k h)
  refine ⟨fresh,fun h => other (.inl h),lt_of_le_of_ne (r k).hj (fun h => other (.inr h)),
    fun i same l => fresh (linked_paid w β r y F k i same l),
    t,nz,?_,(singleton_iff V marks k live t).mp hp,?_⟩
  · obtain ⟨cut,ok⟩ := exact_pool V k
    refine ⟨cut,?_⟩
    intro l hl
    exact (filtered_eq w β e r y hw k l).trans
      ((generated_eq w β e r y hw norm k l).trans ((ok l hl).trans hp))
  intro erased
  have passing : palette V k = {(0:ℂ)} :=
    (singleton_iff V marks k live 0).mpr (by rw [zero_smul]; exact erased)
  exact nz (Set.singleton_injective (hp.symm.trans passing))

#print axioms filtered_eq
#print axioms singleton_iff
#print axioms filtration_audit
end Reverse
end HeckeGame
end FullHistory
end Individual
end
end Foundations.NumberTheory.AbelianSurfaces.CyclicCut

namespace SingletonAudit
open Lean Foundations.NumberTheory.AbelianSurfaces.CyclicCut.Individual
private partial def visit (env : Environment) (root : Name) : StateM NameSet Unit := do
  if (← get).contains root then return
  modify (·.insert root)
  if let some c := env.find? root then
    for n in c.getUsedConstantsAsSet do
      if n.toString.contains "Foundations." || n.toString.startsWith "PisotSpec." then visit env n


set_option maxHeartbeats 5000000 in
run_cmd do
  let env ← getEnv
  let root := ``FullHistory.HeckeGame.Reverse.filtration_audit
  let names := ((visit env root).run {}).2.toList
  for target in [``FullHistory.HeckeGame.UnitExclusion.no_unit_on_history,
      ``FullHistory.HeckeGame.Reverse.singleton_iff, ``FullHistory.HeckeGame.Reverse.filtered_eq,
      ``FullHistory.HeckeGame.Reverse.linked_paid, ``FullHistory.HeckeGame.Reverse.prior_paid,
      ``FullHistory.HeckeGame.Reverse.exact_pool, ``FullHistory.HeckeGame.Reverse.generated_eq,
      ``FullHistory.HeckeGame.Reverse.first_missing, ``FullHistory.InvariantMove.available,
      ``Foundations.Logic.Survival.complete_survival, ``trace_stage,
      ``exact_filter, ``accepted_iff, ``agreesAt_iff, ``FullHistory.word_history] do
    unless names.contains target do throwError "Missing {target} from {root}"
  let hits := names.filter fun name =>
    ["Galois","Faltings","Asymptotics","cusp_test","sample_params","sample_site",
      "same_unipotent","recurrent_zero","scale_read","constant_shear","close_pairs",
      "endpoint_cover","finite_frames","compactLevel"].any fun key => name.toString.contains key
  unless hits.isEmpty do throwError "Unexpected inputs to {root}: {hits}"
  logInfo m!"{root} passed the ATG dependency audit ({names.length} project declarations)."
end SingletonAudit
