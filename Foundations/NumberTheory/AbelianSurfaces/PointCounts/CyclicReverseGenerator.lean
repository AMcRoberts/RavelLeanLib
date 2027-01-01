import Foundations.NumberTheory.AbelianSurfaces.PointCounts.CyclicUnitExclusion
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

def Prior (k : ℕ) (ρ : Reader) : Prop := ∀ i : Fin k, ρ.L (D i) = 0
def palette (k : ℕ) : Set ℂ := {z | ∃ ρ : Reader, Prior D k ρ ∧ ρ.L (D k) = z}
def Relation (k : ℕ) (b : Fin (k+1) → ℂ) : Prop :=
  ∃ l, ∀ m ≥ l, ∑ i, b i * D i m = 1

/-- Before imposing the new row, take two readings of it with the same
earlier constraints. The resulting move keeps the normalization exactly. -/
theorem interpolate (k : ℕ) {x y : ℂ} (hx : x ∈ palette D k)
    (hy : y ∈ palette D k) (ne : x ≠ y) (z : ℂ) : z ∈ palette D k := by
  obtain ⟨a,ha,xa⟩ := hx
  obtain ⟨b,hb,yb⟩ := hy
  let t := (z - y) / (x - y)
  let r : Reader := {
    L := t • (a.L - b.L) + b.L
    norm := by
      rw [LinearMap.add_apply,LinearMap.smul_apply,LinearMap.sub_apply,
        a.norm,b.norm,sub_self,smul_zero,zero_add]
    erase := by
      intro v hv
      rw [LinearMap.add_apply,LinearMap.smul_apply,LinearMap.sub_apply,
        a.erase v hv,b.erase v hv,sub_self,smul_zero,zero_add] }
  refine ⟨r,?_,?_⟩
  · intro i
    change t * (a.L (D i) - b.L (D i)) + b.L (D i) = 0
    rw [ha i,hb i,sub_self,mul_zero,zero_add]
  change t * (a.L (D k) - b.L (D k)) + b.L (D k) = z
  rw [xa,yb,show t = (z-y)/(x-y) from rfl,div_mul_cancel₀ _ (sub_ne_zero.mpr ne),sub_add_cancel]

theorem next_iff (k : ℕ) :
    Nonempty (Level D X (k+1)) ↔ (0 : ℂ) ∈ palette D k := by
  rw [playable]
  constructor
  · rintro ⟨ρ,ok⟩
    exact ⟨ρ,fun i => ok i.castSucc,ok (Fin.last k)⟩
  rintro ⟨ρ,h,eq⟩
  exact ⟨ρ,Fin.lastCases eq (fun i => h i)⟩

/-- Evaluate the proposed relation on a prior reading. None of its
coefficients are fixed in advance. -/
theorem recover (k : ℕ) {b : Fin (k+1) → ℂ} (rel : Relation D k b)
    {z : ℂ} (hz : z ∈ palette D k) : b (Fin.last k) * z = 1 := by
  obtain ⟨ρ,h,eq⟩ := hz
  obtain ⟨l,hl⟩ := rel
  let v := ∑ i : Fin (k+1), b i • D i
  have one : ρ.L v = 1 := by
    refine (ρ.agrees (x:=v) (y:=fun _ => 1) l ?_).trans (ρ.constant 1)
    intro m hm
    unfold v
    rw [Finset.sum_apply]
    exact hl m hm
  have old : (∑ i : Fin k, ρ.L (b i.castSucc • D i.castSucc)) = 0 := by
    exact Finset.sum_eq_zero fun i _ => by
      rw [map_smul,show ρ.L (D i.castSucc) = 0 from h i,smul_zero]
  unfold v at one
  rw [map_sum,Fin.sum_univ_castSucc,old,zero_add,map_smul,smul_eq_mul] at one
  exact (congrArg (b (Fin.last k) * ·) eq.symm).trans one

theorem free_move (k : ℕ) {x y : ℂ} (hx : x ∈ palette D k)
    (hy : y ∈ palette D k) (ne : x ≠ y) :
    Nonempty (Level D X (k+1)) ∧ ∀ b, ¬ Relation D k b := by
  have z := interpolate D k hx hy ne 0
  refine ⟨(next_iff D X k).mpr z,?_⟩
  intro b rel
  have h := recover D k rel z
  rw [mul_zero] at h
  exact one_ne_zero h.symm

theorem first_missing (k : ℕ) (h : FirstEmpty (Level D X) (k+1)) :
    ∃ z : ℂ, z ≠ 0 ∧ palette D k = {z} ∧
      (∃ b, Relation D k b) ∧ ∀ b, Relation D k b → b (Fin.last k) = z⁻¹ := by
  obtain ⟨ρ,prior⟩ := (playable D X k).mp (h.1 k (Nat.lt_succ_self _))
  let z := ρ.L (D k)
  have hz : z ∈ palette D k := ⟨ρ,prior,rfl⟩
  have out : (0 : ℂ) ∉ palette D k := by
    intro hit
    exact (h.2 _ le_rfl).false (Classical.choice ((next_iff D X k).mpr hit))
  have nz : z ≠ 0 := fun eq => out (eq ▸ hz)
  refine ⟨z,nz,?_,certificate D X _ (h.2 _ le_rfl),?_⟩
  · ext y
    exact ⟨fun hy => Classical.byContradiction fun ne =>
      out (interpolate D k hy hz ne 0),fun hy => (Set.mem_singleton_iff.mp hy).symm ▸ hz⟩
  intro b rel
  have eq := recover D k rel hz
  exact (mul_inv_cancel_right₀ nz (b (Fin.last k))).symm.trans
    ((congrArg (· * z⁻¹) eq).trans (one_mul _))

/-- The generator sees the entire original pool from index l onwards.
One finite list of coefficients has to fit every previous row. -/
def mix {l : ℕ} (a : {m : ℕ // l ≤ m} →₀ ℂ) : Module.Dual ℂ (ℕ → ℂ) :=
  a.sum fun m t => t • LinearMap.proj m.val

def pool (k l : ℕ) : Set ℂ := {z | ∃ a : {m : ℕ // l ≤ m} →₀ ℂ,
    mix a 1 = 1 ∧ (∀ i : Fin k, mix a (D i) = 0) ∧ mix a (D k) = z}

theorem descend (k : ℕ) {l m : ℕ} (le : l ≤ m) : pool D k m ⊆ pool D k l := by
  rintro z ⟨a,h1,old,new⟩
  let push := fun i : {j : ℕ // m ≤ j} => (⟨i.val, le.trans i.property⟩ : {j : ℕ // l ≤ j})
  have same : mix (a.mapDomain push) = mix a := by
    unfold mix
    rw [Finsupp.sum_mapDomain_index_inj (show Function.Injective push from
      fun _ _ e => Subtype.ext (congrArg (fun t : {j : ℕ // l ≤ j} => t.val) e))]
  refine ⟨a.mapDomain push,?_⟩
  rw [same]
  exact ⟨h1,old,new⟩

theorem finite_read (k l : ℕ) : palette D k ⊆ pool D k l := by
  rintro z ⟨ρ,hρ,hz⟩
  let v := InvariantMove.prefixRows D (k+1)
  let W := InvariantMove.rows v
  let _ : FiniteDimensional ℂ W :=
    Module.Finite.span_of_finite ℂ ((Set.finite_range v).insert 1)
  let ev (i : {m : ℕ // l ≤ m}) : Module.Dual ℂ W :=
    (LinearMap.proj i.val).domRestrict W
  have h : ⨅ i, LinearMap.ker (ev i) ≤ LinearMap.ker (ρ.L.domRestrict W) := by
    intro x hx
    apply LinearMap.mem_ker.mpr
    exact ρ.erase x.val ⟨l,fun m hm =>
      LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp hx ⟨m,hm⟩)⟩
  have mem := FiniteDimensional.mem_span_of_iInf_ker_le_ker
    (L := ev) (K := ρ.L.domRestrict W) h
  obtain ⟨a,ha⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp mem
  have same (x) (hx : x ∈ W) : mix a x = ρ.L x := by
    have eq := LinearMap.congr_fun ha (⟨x,hx⟩ : W)
    simp only [mix,Finsupp.sum,LinearMap.sum_apply,LinearMap.smul_apply] at eq ⊢
    exact eq
  have one : (1 : ℕ → ℂ) ∈ W := Submodule.subset_span (Set.mem_insert _ _)
  exact ⟨a,(same _ one).trans ρ.norm,
    fun i => (same _ (InvariantMove.coordinate v i.castSucc)).trans (hρ i),
    (same _ (InvariantMove.coordinate v (Fin.last k))).trans hz⟩

/-- The ATG cutoff is chosen from the matrix alone, before asking for
any output value or choosing coefficients. -/
theorem exact_pool (k : ℕ) : ∃ cut, ∀ l ≥ cut, pool D k l = palette D k := by
  let v := InvariantMove.prefixRows D (k+1)
  let W := InvariantMove.rows v
  obtain ⟨cut,stable⟩ := InvariantMove.available v
  refine ⟨cut,?_⟩
  intro l hl
  apply Set.Subset.antisymm _ (finite_read D k l)
  rintro z ⟨a,h1,old,hz⟩
  let p := transient.mkQ.domRestrict W
  let f := (mix a).domRestrict W
  have ker : LinearMap.ker p ≤ LinearMap.ker f := by
    intro x hx
    have ht : x.val ∈ transient := by
      change transient.mkQ x.val = 0 at hx
      rw [← LinearMap.mem_ker,Submodule.ker_mkQ] at hx
      exact hx
    change mix a x.val = 0
    simp only [mix,Finsupp.sum,LinearMap.sum_apply,LinearMap.smul_apply]
    apply Finset.sum_eq_zero
    intro i _
    change a i • x.val i.val = 0
    rw [stable i.val (hl.trans i.property) x.val x.property ht,smul_zero]
  let t := ((LinearMap.ker p).liftQ f ker).comp p.quotKerEquivRange.symm.toLinearMap
  obtain ⟨L,extn⟩ := LinearMap.exists_extend t
  have same (x) (hx : x ∈ W) : L (transient.mkQ x) = mix a x := by
    let y : W := ⟨x,hx⟩
    let u : LinearMap.range p := ⟨p y,y,rfl⟩
    change L u.val = f y
    have e : L u.val = t u := LinearMap.congr_fun extn u
    rw [e]
    change (LinearMap.ker p).liftQ f ker (p.quotKerEquivRange.symm ⟨p y,u.property⟩) = f y
    rw [p.quotKerEquivRange_symm_apply_image]
    rfl
  have one : (1 : ℕ → ℂ) ∈ W := Submodule.subset_span (Set.mem_insert _ _)
  let ρ : Reader := {
    L := L.comp transient.mkQ
    norm := (same _ one).trans h1
    erase := fun x hx => by
      have hit : transient.mkQ x = 0 := by
        rw [← LinearMap.mem_ker,Submodule.ker_mkQ]
        exact hx
      exact (congrArg L hit).trans (map_zero L) }
  exact ⟨ρ,fun i => (same _ (InvariantMove.coordinate v i.castSucc)).trans (old i),
    (same _ (InvariantMove.coordinate v (Fin.last k))).trans hz⟩

variable (α : LocalHecke.Prime → Fin n → ℂ) (c : ℕ → Sites n)
  (q : ℕ → HeckeConstraint n S) (z : ℕ → GL (Fin n) 𝔸[ℚ])

/-- Generate the final reading from all finite combinations of actual
stages. Neither the last residual nor its multiplier is an input. -/
def generated (k l : ℕ) : Set ℂ := {y | ∃ a : {m : ℕ // l ≤ m} →₀ ℂ,
  let d := a.sum fun i t => t • c i.val
  (stage w d).val 1 = 1 ∧ (∀ i : Fin k, CyclicCut.equation (stage w d).val α (q i) (z i)) ∧
    (residual w (q k) ((q k).expected α) d).val (z k) = y}

theorem generated_eq (hw : w ∈ S) (norm : ∀ m, (stage w (c m)).val 1 = 1) (k l : ℕ) :
    generated w α c q z k l = pool (checks w α c q z) k l := by
  ext y
  unfold generated pool
  simp only [Set.mem_ofPred_eq]
  apply exists_congr
  intro a
  let d := a.sum fun i t => t • c i.val
  have one : (stage w d).val 1 = mix a 1 := by
    have h := Individual.combine w (fun i : {m : ℕ // l ≤ m} => c i.val) a 1
    simp only [norm] at h
    refine h.trans ?_
    simp only [mix,Finsupp.sum,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.proj_apply,
      Pi.one_apply,smul_eq_mul]
  have eq (i : ℕ) : (residual w (q i) ((q i).expected α) d).val (z i) =
      mix a (checks w α c q z i) := by
    change test w α (q i) (z i) d = _
    unfold d
    simp only [mix,Finsupp.sum,map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,
      LinearMap.proj_apply]
    rfl
  have prior (i : Fin k) : CyclicCut.equation (stage w d).val α (q i) (z i) ↔
      mix a (checks w α c q z i) = 0 := by
    have ur : IsUnramified (q i).p (stage w d).val := blend_unramified w hw _ _ (q i).hp
    rw [CyclicCut.equation,as_sum _ _ ur,← eq,← sub_eq_zero]
    rfl
  change ((stage w d).val 1 = 1 ∧
    (∀ i : Fin k, CyclicCut.equation (stage w d).val α (q i) (z i)) ∧
    (residual w (q k) ((q k).expected α) d).val (z k) = y) ↔ _
  rw [one,eq k,forall_congr' prior]

theorem reverse_history (F : Finset LocalHecke.Prime) (hw : w ∈ S) (hn : 1 < n) :
    ∃ (β : LocalHecke.Prime → Fin n → ℂ) (e : ℕ → Sites n),
      JointRows w F β e S ∧ (∀ m, (stage w (e m)).val 1 = 1) ∧
      ∀ (r : ℕ → Rows) (y : ℕ → G),
        let V := checks w β e r y
        let L := Arena w β e r y
        CompleteSurvival.{0,0} (L := L) (restrict w β e r y) ∧
        ∀ k, ∃ cut, ∀ l ≥ cut,
          let B := generated w β e r y k l
          B = palette V k ∧
          (∀ m ≥ l, generated w β e r y k m ⊆ B) ∧
          (Nonempty (L (k+1)) ↔ (0 : ℂ) ∈ B) ∧
          (∀ x z, x ∈ B → z ∈ B → x ≠ z →
            Nonempty (L (k+1)) ∧ ∀ b, ¬ Relation V k b) ∧
          (FirstEmpty L (k+1) → ∃ t : ℂ, t ≠ 0 ∧ B = {t} ∧
            (∃ b, Relation V k b) ∧ ∀ b, Relation V k b → b (Fin.last k) = t⁻¹) := by
  obtain ⟨β,e,joint,norm,_,games,_⟩ := normalized_game w F hw hn
  refine ⟨β,e,joint,norm,?_⟩
  intro r y V L
  refine ⟨(games r y).1,?_⟩
  intro k
  obtain ⟨cut,exactAt⟩ := exact_pool V k
  refine ⟨cut,?_⟩
  intro l hl B
  have same : B = palette V k := (generated_eq w β e r y hw norm k l).trans (exactAt l hl)
  refine ⟨same,?_,?_,?_,?_⟩
  · intro m hm
    rw [generated_eq w β e r y hw norm k m,same,← exactAt l hl]
    exact descend V k hm
  · rw [same]
    exact next_iff V (samples w e y) k
  · rw [same]
    exact fun _ _ hx hz ne => free_move V (samples w e y) k hx hz ne
  rw [same]
  exact first_missing V (samples w e y) k

#print axioms exact_pool
#print axioms generated_eq
#print axioms reverse_history
end Reverse
end HeckeGame
end FullHistory
end Individual
end
end Foundations.NumberTheory.AbelianSurfaces.CyclicCut

namespace ReverseAudit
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
  let root := ``FullHistory.HeckeGame.Reverse.reverse_history
  let names := ((visit env root).run {}).2.toList
  for target in [``FullHistory.HeckeGame.normalized_game,
      ``FullHistory.HeckeGame.Reverse.exact_pool, ``FullHistory.HeckeGame.Reverse.generated_eq,
      ``FullHistory.HeckeGame.Reverse.first_missing, ``FullHistory.HeckeGame.Reverse.interpolate,
      ``FullHistory.HeckeGame.Reverse.recover, ``FullHistory.HeckeGame.Reverse.descend,
      ``FullHistory.InvariantMove.available, ``Foundations.Logic.Survival.complete_survival,
      ``FullHistory.word_history, ``FullHistory.keeps, ``FullHistory.JointRows,
      ``FullHistory.HeckeGame.realize, ``FullHistory.HeckeGame.prefix_field,
      ``FullHistory.HeckeGame.all_indices, ``FullHistory.HeckeGame.filtered_total,
      ``FullHistory.HeckeGame.reaches_occupied, ``FullHistory.HeckeGame.certificate,
      ``FullHistory.Occupation.fixed_words, ``FullHistory.PairMove.joint_dual,
      ``Foundations.Logic.CapacityRank.eq_of_rank, ``frame_table, ``joint_cut, ``exact_filter,
      ``Preselect.target_words] do
    unless names.contains target do throwError "Missing {target} from {root}"
  let hits := names.filter fun name =>
    ["Galois","Faltings","Asymptotics","cusp_test","sample_params","sample_site",
      "same_unipotent","recurrent_zero","scale_read","constant_shear","close_pairs",
      "endpoint_cover","finite_frames","compactLevel"].any fun key => name.toString.contains key
  unless hits.isEmpty do throwError "Unexpected inputs to {root}: {hits}"
  logInfo m!"{root} passed the ATG dependency audit ({names.length} project declarations)."
end ReverseAudit
