import Foundations.NumberTheory.AbelianSurfaces.PointCounts.CyclicSelectedField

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
local notation "P" => LocalHecke.Prime
namespace FullHistory
variable {N : ℕ} (c : Fin N → Sites n) (α : LocalHecke.Prime → Fin n → ℂ)

def charts (i : Fin N) := frameChart (stage w (c i)).val
local notation "Pop" => charts w c

theorem extend (i : Fin N) : glAdelicExtend (Pop i) = (stage w (c i)).val :=
  (funext (adelic_eq_glAdelicExtend _ (stage w (c i)).property.2.2.1)).symm

theorem cusp_filtered : cuspKernel Pop = ⊥ := by
  rw [cuspKernel,Submodule.span_eq_bot]
  rintro _ ⟨r,rfl⟩
  funext i
  unfold cuspRowVec
  rw [extend]
  exact @(stage w (c i)).property.2.2.2 r.meas r.borel r.μ r.haar r.k r.lo r.hi r.g

theorem raw (r : Rows) (i : Fin N) :
    heckeRowVec Pop S α r i = Preselect.test w α r r.g (c i) := by
  rw [HeckeConstraint.index_exact]
  simp only [HeckeConstraint.reading,Finset.sum_sub_distrib,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    mul_div_cancel₀ _ (show (r.degree : ℂ) ≠ 0 from Nat.cast_ne_zero.mpr r.degree_pos.ne')]
  change _ = (residual w r (r.expected α) (c i)).val r.g
  unfold adelicEv
  change _ = (sheets r (stage w (c i))).val r.g - r.expected α * (stage w (c i)).val r.g
  rw [sheets_indexed]
  simp only [extend,LinearMap.sum_apply,Submodule.coe_sum,Finset.sum_apply]
  rfl

def combine (l : (Fin N → ℂ) →ₗ[ℂ] ℂ) : Sites n :=
  ∑ i, l (Pi.single i 1) • c i

omit [NeZero n] in
theorem combine_read (l : (Fin N → ℂ) →ₗ[ℂ] ℂ) (t : Sites n →ₗ[ℂ] ℂ) :
    t (combine c l) = l (fun i => t (c i)) := by
  have decomp (x : Fin N → ℂ) : x = ∑ i, x i • Pi.single i (1 : ℂ) := by
    funext j
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.single_apply,
      mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,if_true]
  rw [decomp (fun i => t (c i))]
  simp only [combine,map_sum,map_smul,smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem read (l : (Fin N → ℂ) →ₗ[ℂ] ℂ) (g : G) :
    (stage w (combine c l)).val g = l (adelicEv Pop g) := by
  rw [stage_linear,combine_read]
  apply congrArg l
  funext i
  unfold adelicEv
  rw [extend,stage_linear]

theorem all_arguments (hw : w ∈ S) (x : G) :
    ∃ d : Sites n, Continuous (stage w d).val ∧
      (∃ C, ∀ g : G, ‖(stage w d).val g‖ ≤ C) ∧
      (∀ r : Rows, ∀ g : G, (residual w r (r.expected α) d).val g = 0 ∧
        CyclicCut.equation (stage w d).val α r g) ∧
      ((stage w d).val x ≠ 0 ↔ observed Pop S α x ≠ 0) := by
  obtain ⟨l,kill,sep⟩ := simultaneous_readout Pop S α (mark Pop x)
  let d := combine c l
  refine ⟨d,(stage w d).property.1,(stage w d).property.2.1,?_,?_⟩
  · intro r g
    let q : Rows := {r with g := g}
    have eq : Preselect.test w α q q.g d = 0 := by
      unfold d
      rw [combine_read,← funext (raw w c α q)]
      exact kill q.toEigen
    have van : (residual w r (r.expected α) d).val g = 0 := eq
    refine ⟨van,?_⟩
    have ur : IsUnramified r.p (stage w d).val := blend_unramified w hw _ _ r.hp
    rw [CyclicCut.equation,as_sum _ _ ur]
    exact sub_eq_zero.mp van
  · have detected := (sep true false).trans (mark_survival Pop S α x N)
    simp only [mark,if_true,Bool.false_eq_true,if_false,map_zero] at detected
    unfold d
    rw [read]
    exact detected.trans (joint_action Pop S α x).2.2.2.symm

theorem mark_filter (S : Finset LocalHecke.Prime) (x : G) :
    observed Pop S α x ≠ 0 ↔
      (fun i => (stage w (c i)).val x) ∉ Submodule.span ℂ
        (Set.range fun r : HeckeConstraint n S => fun i => Preselect.test w α r r.g (c i)) := by
  let p := (cuspKernel Pop).mkQ
  have inj : Function.Injective p := by
    unfold p
    rw [← LinearMap.ker_eq_bot,Submodule.ker_mkQ,cusp_filtered]
  let U := Submodule.span ℂ (Set.range (heckeRowVec Pop S α))
  have eq : relations Pop S α N = U.map p := by
    rw [actual_relations,splitHeckeAscent_stabilizes Pop S α _ _ N le_rfl]
    unfold U
    rw [Submodule.map_span,← Set.range_comp]
    rfl
  have rows : (fun r : HeckeConstraint n S => fun i => Preselect.test w α r r.g (c i)) =
      heckeRowVec Pop S α := funext fun r => (funext (raw w c α r)).symm
  have ev : (fun i => (stage w (c i)).val x) = adelicEv Pop x := by
    funext i
    unfold adelicEv
    rw [extend]
  rw [rows,ev]
  apply not_congr
  change (relations Pop S α N).mkQ (p (adelicEv Pop x)) = 0 ↔ adelicEv Pop x ∈ U
  rw [← LinearMap.mem_ker,Submodule.ker_mkQ,eq]
  exact ⟨fun ⟨v,hv,e⟩ => inj e ▸ hv, fun h => ⟨_,h,rfl⟩⟩

theorem basis (hw : w ∈ S) :
    let d := survivingRank Pop S α
    ∃ (x : Fin d → G) (e : Fin d → FormsOfAllRanks.Statement.Eigenform n ℚ),
      (∀ i, (e i).S = S) ∧ (∀ i, (e i).α = α) ∧
      (∀ i j, (e i).φ (x j) = if j = i then 1 else 0) ∧
      LinearIndependent ℂ (fun i => (e i).φ) ∧
      (∀ i, ∃! t : Thread (L := fun k => ↥(differences Pop S α (mark Pop (x i)) k))
        (forgetSwap Pop S α (mark Pop (x i))), ∀ k, (t.val k).val = (true,false)) ∧
      (d = 0 → ∀ g, observed Pop S α g = 0) := by
  apply surviving_basis
  · exact fun i => frame_left _ (stage w (c i)).property.2.2.1
  · exact fun i => frame_continuous (stage w (c i))
  · intro i
    obtain ⟨C,h⟩ := (stage w (c i)).property.2.1
    exact ⟨C,fun a u => h (framePoint a u)⟩
  · exact fun i => frame_good _ (blend_unramified w hw (c i))

theorem capacity (S : Finset LocalHecke.Prime) :
    survivingRank Pop S α +
      Module.finrank ℂ (LinearMap.ker ((relations Pop S α N).mkQ.domRestrict (afterCusp Pop))) =
      width Pop := by
  have h := conservation Pop S α
  have inj : Function.Injective (cuspKernel Pop).mkQ := by
    rw [← LinearMap.ker_eq_bot,Submodule.ker_mkQ,cusp_filtered]
  have ker : LinearMap.ker ((cuspKernel Pop).mkQ.domRestrict (EvSpace Pop)) = ⊥ :=
    LinearMap.ker_eq_bot.mpr (fun _ _ e => Subtype.ext (inj e))
  rw [ker,finrank_bot,add_zero] at h
  exact h

open Preselect

theorem discard (S : Finset LocalHecke.Prime)
    (keep : HeckeConstraint n S → Prop)
    (van : ∀ r : HeckeConstraint n S, ¬ keep r → ∀ i, test w α r r.g (c i) = 0) :
    Submodule.span ℂ (Set.range fun r : HeckeConstraint n S => fun i => test w α r r.g (c i)) =
    Submodule.span ℂ (Set.range fun r : {r : HeckeConstraint n S // keep r} =>
      fun i => test w α r.val r.val.g (c i)) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨r,rfl⟩
    by_cases h : keep r
    · exact Submodule.subset_span ⟨⟨r,h⟩,rfl⟩
    · dsimp only
      rw [show (fun i => test w α r r.g (c i)) = 0 from funext (van r h)]
      exact Submodule.zero_mem _
  · apply Submodule.span_mono
    rintro _ ⟨r,rfl⟩
    exact ⟨r.val,rfl⟩

theorem corrected (F : Finset LocalHecke.Prime) (hw : w ∈ S) (hn : 1 < n) :
    ∃ (β : LocalHecke.Prime → Fin n → ℂ) (b a : ℕ → Sites n),
      (∀ m, Protect w S F (b m) (a m) ∧ (stage w (a m)).val 1 = 1) ∧
      (∀ g, Target w F S g → ∀ r : Rows, ∃ k, ∀ m ≥ k,
        (residual w r (r.expected β) (a m)).val g = 0) ∧
      ∀ T : Finset (HeckeConstraint n S), ∃ k, ∀ (M : ℕ) (idx : Fin M → ℕ),
        (∀ i, k ≤ idx i) →
        let v := a ∘ idx
        let f := charts w v
        let d := survivingRank f S β
        (∃ (x : Fin d → G) (e : Fin d → FormsOfAllRanks.Statement.Eigenform n ℚ),
          (∀ i, (e i).S = S) ∧ (∀ i, (e i).α = β) ∧
          (∀ i j, (e i).φ (x j) = if j = i then 1 else 0) ∧
          LinearIndependent ℂ (fun i => (e i).φ)) ∧
        (d + Module.finrank ℂ (LinearMap.ker
          ((relations f S β M).mkQ.domRestrict (afterCusp f))) = width f) ∧
        ∃ u : Sites n, Continuous (stage w u).val ∧
          (∃ C, ∀ g : G, ‖(stage w u).val g‖ ≤ C) ∧
          (∀ r : Rows, ∀ g : G, (residual w r (r.expected β) u).val g = 0 ∧
            CyclicCut.equation (stage w u).val β r g) ∧
          ((∃ e : FormsOfAllRanks.Statement.Eigenform n ℚ, e.φ = (stage w u).val ∧
            e.S = S ∧ e.α = β ∧ e.φ 1 ≠ 0) ↔ (1 : Fin M → ℂ) ∉ Submodule.span ℂ
            (Set.range fun r : {r : Rows // r.j < n ∧ ¬ (r ∈ T ∧ Target w F S r.g)} =>
              fun i => test w β r.val r.val.g (v i))) := by
  obtain ⟨β,b,a,pr,live,words,ok⟩ := before_projection w F hw hn
  refine ⟨β,b,a,fun m => ⟨(pr m).2,(live m).2.1⟩,?_,?_⟩
  · intro g hg r
    obtain ⟨k,h⟩ := ok g hg r
    exact ⟨k,fun m hm => (h m hm).1⟩
  intro T
  have top (r : Rows) (hr : r.j = n) (m : ℕ) (g : G) :
      (sheets r (stage w (a m))).val g = (stage w (a m)).val g := by
    have ur : IsUnramified r.p (stage w (a m)).val := blend_unramified w hw _ _ r.hp
    exact (central_action r hr _ ur g).trans (blend_global w _ _ _)
  have unit (r : Rows) (hr : r.j = n) : r.expected β = 1 := by
    obtain ⟨k,h⟩ := words [r]
    exact ((h k le_rfl).trans (mul_one _)).symm.trans
      ((top r hr k 1).trans (live k).2.1)
  have cuts (r : Rows) : ∃ k, ∀ m ≥ k, Target w F S r.g →
      test w β r r.g (a m) = 0 := by
    by_cases h : Target w F S r.g
    · obtain ⟨k,hk⟩ := ok r.g h r
      exact ⟨k,fun m hm _ => (hk m hm).1⟩
    · exact ⟨0,fun _ _ hg => (h hg).elim⟩
  choose cut ready using cuts
  refine ⟨T.sup cut,?_⟩
  intro M idx later v f d
  let keep := fun r : Rows => r.j < n ∧ ¬ (r ∈ T ∧ Target w F S r.g)
  have van (r : Rows) (h : ¬ keep r) (i : Fin M) : test w β r r.g (v i) = 0 := by
    by_cases hj : r.j < n
    · have hit : r ∈ T ∧ Target w F S r.g :=
        Classical.byContradiction fun miss => h ⟨hj,miss⟩
      exact ready r (idx i) ((Finset.le_sup hit.1).trans (later i)) hit.2
    · have hr := le_antisymm r.hj (le_of_not_gt hj)
      change (sheets r (stage w (a (idx i)))).val r.g -
        r.expected β * (stage w (a (idx i))).val r.g = 0
      rw [top r hr,unit r hr,one_mul,sub_self]
  obtain ⟨x,e,hs,hβ,mat,ind,_⟩ := basis w v β hw
  obtain ⟨u,ct,bd,eq,readout⟩ := all_arguments w v β hw 1
  refine ⟨⟨x,e,hs,hβ,mat,ind⟩,capacity w v β S,u,ct,bd,eq,?_⟩
  have ones : (fun i => (stage w (v i)).val 1) = (1 : Fin M → ℂ) :=
    funext fun i => (live (idx i)).2.1
  have fil := mark_filter w v β S 1
  rw [ones,discard w v β S keep van] at fil
  rw [← fil,← readout]
  constructor
  · rintro ⟨z,hz,_,_,nz⟩
    rw [← hz]
    exact nz
  intro nz
  have ne : (stage w u).val ≠ 0 := fun h => nz (congrFun h 1)
  refine ⟨⟨(stage w u).val,S,β,⟨ne,ct,bd,(stage w u).property.2.2.1,
    (stage w u).property.2.2.2⟩,?_⟩,rfl,rfl,rfl,nz⟩
  intro p hp
  refine ⟨blend_unramified w hw u p hp,?_⟩
  intro t ht j lo hj g
  exact (eq ⟨p,hp,t,ht,j,lo,hj,g⟩ g).2

#print axioms cusp_filtered
#print axioms raw
#print axioms all_arguments
#print axioms mark_filter
#print axioms basis
#print axioms capacity
#print axioms corrected
end FullHistory
end Individual
end
end Foundations.NumberTheory.AbelianSurfaces.CyclicCut


namespace FullHistoryAudit
open Lean Foundations.NumberTheory.AbelianSurfaces.CyclicCut.Individual
private partial def visit (env : Environment) (root : Name) : StateM NameSet Unit := do
  if (← get).contains root then return
  modify (·.insert root)
  if let some c := env.find? root then
    for n in c.getUsedConstantsAsSet do
      if n.toString.contains "Foundations." then visit env n


set_option maxHeartbeats 5000000 in
run_cmd do
  let env ← getEnv
  let root := ``FullHistory.corrected
  let names := ((visit env root).run {}).2.toList
  for target in [``Foundations.Logic.Survival.complete_survival,
      ``Foundations.Logic.CapacityRank.stabilize, ``Preselect.before_projection,
      ``FullHistory.raw, ``FullHistory.cusp_filtered, ``FullHistory.discard,
      ``FullHistory.all_arguments, ``FullHistory.capacity, ``FullHistory.basis] do
    unless names.contains target do throwError "Missing {target} from {root}"
  for key in ["all_prime_action","simultaneous_readout","surviving_basis",
      "HeckeConstraint.index_exact","HeckeCoincidence.strict_sum"] do
    unless names.any (fun name => name.toString.endsWith key) do
      throwError "Missing {key} from {root}"
  let hits := names.filter fun name =>
    ["Galois","Faltings","Asymptotics","cusp_test","sample_params","sample_site",
      "same_unipotent","recurrent_zero","scale_read","constant_shear","close_pairs",
      "endpoint_cover","finite_frames","compactLevel"].any fun key => name.toString.contains key
  unless hits.isEmpty do throwError "Unexpected inputs to {root}: {hits}"
  logInfo m!"{root} passed the ATG dependency audit ({names.length} project declarations)."
end FullHistoryAudit
