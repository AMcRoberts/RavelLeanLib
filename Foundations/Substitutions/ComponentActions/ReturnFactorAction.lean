import Foundations.Substitutions.Dynamics.OriginalHistoryMemory

/-! Triviality of the driven affine action on an extra original count
component can be tested on indexed returns. The geometry of the return graph
is fixed when the representatives of its visible coordinates change. -/

namespace Foundations.Substitutions.ComponentActions.ReturnFactorAction

open Foundations.Substitutions.Dynamics.OriginalHistoryMemory

variable {R G V E : Type*} [Ring R] [AddCommGroup G] [Module R G]

/-- There is no driven action relative to a choice of origin at each
visible vertex when every indexed edge preserves those origins. -/
def HasInvariantOrigins (source target : E → V)
    (C : G →ₗ[R] G) (digit : E → G) : Prop :=
  ∃ origin : V → G, ∀ e, C (origin (source e)) + digit e = origin (target e)

theorem run_of_invariant_origins {source target : E → V}
    (C : G →ₗ[R] G) (digit : E → G) (origin : V → G)
    (h : ∀ e, C (origin (source e)) + digit e = origin (target e))
    {s t : V} {w : List E} (hw : Walk source target s w t) :
    run C digit w (origin s) = origin t := by
  induction hw with
  | nil => rfl
  | cons e hw ih =>
      change run C digit _ (C (origin (source e)) + digit e) = _
      rw [h e, ih]

private theorem run_injective (C : G →ₗ[R] G) (hC : Function.Injective C)
    (digit : E → G) (w : List E) : Function.Injective (run C digit w) := by
  induction w with
  | nil => exact Function.injective_id
  | cons e w ih =>
      intro a b hab
      exact hC (add_right_cancel (ih hab))

/-- When the homogeneous action on the extra component is injective,
testing closure of every return at one vertex is equivalent to the
existence of invariant origins on the whole strongly connected class. -/
theorem invariant_origins_iff_common_return_fixed
    (source target : E → V) (C : G →ₗ[R] G) (digit : E → G)
    (hC : Function.Injective C) (root : V)
    (connected : ∀ s t, ∃ w, Walk source target s w t) :
    HasInvariantOrigins source target C digit ↔
      ∃ seed : G, ∀ w, Walk source target root w root → run C digit w seed = seed := by
  classical
  constructor
  · rintro ⟨origin, h⟩
    exact ⟨origin root, fun _ hw => run_of_invariant_origins C digit origin h hw⟩
  · rintro ⟨seed, hseed⟩
    choose go hgo using connected root
    choose back hback using fun v => connected v root
    let origin (v : V) := run C digit (go v) seed
    have independent (v : V) (w : List E) (hw : Walk source target root w v) :
        run C digit w seed = origin v := by
      apply run_injective C hC digit (back v)
      have h₁ := hseed _ (hw.append (hback v))
      have h₂ := hseed _ ((hgo v).append (hback v))
      rw [run_append] at h₁ h₂
      exact h₁.trans h₂.symm
    refine ⟨origin, fun e => ?_⟩
    have he := independent (target e) _ ((hgo (source e)).append
      (Walk.cons e (Walk.nil (target e))))
    rw [run_append] at he
    exact he

/-- Changing references changes the driven digits by an affine
coboundary. The existence of invariant origins is intrinsic to the action. -/
theorem invariant_origins_iff_change_reference
    (source target : E → V) (C : G →ₗ[R] G) (digit : E → G) (ref : V → G) :
    HasInvariantOrigins source target C digit ↔
      HasInvariantOrigins source target C
        (fun e => digit e + C (ref (source e)) - ref (target e)) := by
  constructor
  · rintro ⟨origin, h⟩
    refine ⟨fun v => origin v - ref v, fun e => ?_⟩
    rw [map_sub]
    exact (by abel : C (origin (source e)) - C (ref (source e)) +
      (digit e + C (ref (source e)) - ref (target e)) =
      (C (origin (source e)) + digit e) - ref (target e)).trans (by rw [h e])
  · rintro ⟨origin, h⟩
    refine ⟨fun v => origin v + ref v, fun e => ?_⟩
    rw [map_add]
    calc
      _ = (C (origin (source e)) +
        (digit e + C (ref (source e)) - ref (target e))) + ref (target e) := by abel
      _ = _ := by rw [h e]

section Dual

variable {F A J : Type*} [Field F] [AddCommGroup A] [Module F A]

/-- The homogeneous return motions that every stationary linear probe
must ignore. The input family can include all legal return words. -/
def returnMotionSpan (L : J → A →ₗ[F] A) : Submodule F A :=
  Submodule.span F {z | ∃ j x, z = L j x - x}

/-- An affine exchange difference is detectable by a homogeneous
return-invariant probe exactly when it survives the return quotient. -/
theorem invariant_probe_iff_outside_returnMotionSpan (L : J → A →ₗ[F] A) (delta : A) :
    (∃ φ : A →ₗ[F] F, (∀ j x, φ (L j x) = φ x) ∧ φ delta = 1) ↔
      delta ∉ returnMotionSpan L := by
  constructor
  · rintro ⟨φ, hφ, hdelta⟩ hmem
    have hker : returnMotionSpan L ≤ LinearMap.ker φ := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨j, x, rfl⟩
      change L j x - x ∈ LinearMap.ker φ
      rw [LinearMap.mem_ker, map_sub, hφ j x, sub_self]
    exact one_ne_zero (hdelta.symm.trans (LinearMap.mem_ker.mp (hker hmem)))
  · intro hdelta
    let Q := returnMotionSpan L
    have hq : Q.mkQ delta ≠ 0 := by
      intro hz
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hz
      exact hdelta hz
    obtain ⟨ψ, hψ⟩ := Module.Projective.exists_dual_eq_one F hq
    refine ⟨ψ.comp Q.mkQ, ?_, hψ⟩
    intro j x
    have hm : L j x - x ∈ Q := Submodule.subset_span ⟨j, x, rfl⟩
    have hz : Q.mkQ (L j x - x) = 0 := by
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact hm
    have he : Q.mkQ (L j x) = Q.mkQ x := by
      rw [map_sub, sub_eq_zero] at hz
      exact hz
    exact congrArg ψ he

/-- Relations on the complete indexed edge graph for a compatible
family of linear probes. Singular edge maps are allowed. -/
noncomputable def edgeMotionSpan (source target : E → V) (L : E → A →ₗ[F] A) :
    Submodule F (V →₀ A) :=
  Submodule.span F {z | ∃ e x,
    z = Finsupp.single (target e) (L e x) - Finsupp.single (source e) x}

/-- A native affine discrepancy can be read by one scalar phase family
precisely if its class in the complete edge quotient is nonzero. -/
theorem compatible_probe_iff_outside_edgeMotionSpan (source target : E → V)
    (L : E → A →ₗ[F] A) (root : V) (delta : A) :
    (∃ φ : V → A →ₗ[F] F, (∀ e x, φ (target e) (L e x) = φ (source e) x) ∧
      φ root delta = 1) ↔
      Finsupp.single root delta ∉ edgeMotionSpan source target L := by
  classical
  constructor
  · rintro ⟨φ, transport, separate⟩ hin
    let eval := Finsupp.lsum F φ
    have hker : edgeMotionSpan source target L ≤ LinearMap.ker eval := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨e, x, rfl⟩
      change Finsupp.single (target e) (L e x) - Finsupp.single (source e) x ∈ LinearMap.ker eval
      rw [LinearMap.mem_ker, map_sub]
      simpa [eval] using sub_eq_zero.mpr (transport e x)
    have h := LinearMap.mem_ker.mp (hker hin)
    simp [eval, separate] at h
  · intro hin
    let Q := edgeMotionSpan source target L
    have hdelta : Q.mkQ (Finsupp.single root delta) ≠ 0 := by
      intro h
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h
      exact hin h
    obtain ⟨ψ, hψ⟩ := Module.Projective.exists_dual_eq_one F hdelta
    let φ (v : V) : A →ₗ[F] F := ψ.comp (Q.mkQ.comp (Finsupp.lsingle v))
    refine ⟨φ, ?_, hψ⟩
    intro e x
    have hin : Finsupp.single (target e) (L e x) - Finsupp.single (source e) x ∈ Q :=
      Submodule.subset_span ⟨e, x, rfl⟩
    have hz : Q.mkQ (Finsupp.single (target e) (L e x) - Finsupp.single (source e) x) = 0 := by
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact hin
    rw [map_sub, sub_eq_zero] at hz
    exact congrArg ψ hz

/-- An affine register run with occurrence-dependent homogeneous maps. -/
def affineRun (L : E → A →ₗ[F] A) (c : E → A) : List E → A → A
  | [], x => x
  | e :: es, x => affineRun L c es (L e x + c e)

/-- The scalar phase obtained from a compatible probe transports the
actual affine offsets. Its return product comes from the literal
walk, without reading its intervening lift. -/
theorem compatible_probe_affineRun {source target : E → V}
    (L : E → A →ₗ[F] A) (c : E → A) (φ : V → A →ₗ[F] F)
    (compat : ∀ e x, φ (target e) (L e x) = φ (source e) x)
    {v w : V} {es : List E} (walk : Walk source target v es w) (x : A) :
    φ w (affineRun L c es x) =
      φ v x + (es.map fun e => φ (target e) (c e)).sum := by
  induction walk generalizing x with
  | nil => simp [affineRun]
  | cons e path ih =>
    simp only [affineRun, List.map_cons, List.sum_cons]
    rw [ih, map_add, compat e, add_assoc]

/-- A surviving affine defect gives different accumulated scalar
phases on the two literal returns. For parity registers these scalar
phases give different sign products. -/
theorem affineReturn_separates_compatible_phase {source target : E → V}
    (L : E → A →ₗ[F] A) (c : E → A)
    {root : V} {u w : List E} (hu : Walk source target root u root)
    (hw : Walk source target root w root) (x : A)
    (separate : Finsupp.single root (affineRun L c u x - affineRun L c w x) ∉
      edgeMotionSpan source target L) :
    ∃ φ : V → A →ₗ[F] F,
      (∀ e y, φ (target e) (L e y) = φ (source e) y) ∧
      (u.map fun e => φ (target e) (c e)).sum ≠
        (w.map fun e => φ (target e) (c e)).sum := by
  obtain ⟨φ, compat, hphase⟩ :=
    (compatible_probe_iff_outside_edgeMotionSpan source target L root _).mpr separate
  refine ⟨φ, compat, fun h => ?_⟩
  rw [map_sub, compatible_probe_affineRun L c φ compat hu,
    compatible_probe_affineRun L c φ compat hw, h, sub_self] at hphase
  exact zero_ne_one hphase

/-- The linear part of the equations for invariant origins, one
equation for each indexed edge. -/
def originBoundary (source target : E → V) (L : E → A →ₗ[F] A) :
    (V → A) →ₗ[F] (E → A) where
  toFun z e := z (target e) - L e (z (source e))
  map_add' x y := by
    funext e
    simp only [Pi.add_apply, map_add]
    abel
  map_smul' r x := by
    funext e
    simp only [Pi.smul_apply, map_smul, RingHom.id_apply, smul_sub]

/-- Failure of the affine equations gives a dual edge current. It
annihilates every change of vertex origins and pairs nontrivially with
the actual edge input. No scalar phase section is assumed. -/
theorem no_affine_origins_iff_edge_obstruction (source target : E → V)
    (L : E → A →ₗ[F] A) (c : E → A) :
    (¬ ∃ z : V → A, ∀ e, L e (z (source e)) + c e = z (target e)) ↔
      ∃ current : (E → A) →ₗ[F] F,
        current.comp (originBoundary source target L) = 0 ∧ current c = 1 := by
  let B := originBoundary source target L
  have hsol : (∃ z : V → A, ∀ e, L e (z (source e)) + c e = z (target e)) ↔ c ∈ B.range := by
    constructor
    · rintro ⟨z, hz⟩
      refine ⟨z, funext fun e => ?_⟩
      change z (target e) - L e (z (source e)) = c e
      rw [← hz e]
      abel
    · rintro ⟨z, hz⟩
      refine ⟨z, fun e => ?_⟩
      have h := congrFun hz e
      change z (target e) - L e (z (source e)) = c e at h
      rw [← h]
      abel
  rw [hsol]
  let Q := B.range
  constructor
  · intro hc
    have hq : Q.mkQ c ≠ 0 := by
      intro h
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h
      exact hc h
    obtain ⟨ψ, hψ⟩ := Module.Projective.exists_dual_eq_one F hq
    refine ⟨ψ.comp Q.mkQ, ?_, hψ⟩
    ext z
    have h : Q.mkQ (B z) = 0 := by
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact ⟨z, rfl⟩
    simp only [LinearMap.comp_apply, LinearMap.zero_apply]
    change ψ (Q.mkQ (B z)) = 0
    rw [h, map_zero]
  · rintro ⟨current, hcurrent, hc⟩ ⟨z, hz⟩
    have h := LinearMap.congr_fun hcurrent z
    change current (B z) = 0 at h
    rw [hz, hc] at h
    exact one_ne_zero h

/-- Two legal closed walks with different affine outputs for every
initial register value rule out an invariant origin assignment. -/
theorem edge_obstruction_of_uniform_return_separation {source target : E → V}
    (L : E → A →ₗ[F] A) (c : E → A)
    {root : V} {u w : List E} (hu : Walk source target root u root)
    (hw : Walk source target root w root)
    (different : ∀ x, affineRun L c u x ≠ affineRun L c w x) :
    ∃ current : (E → A) →ₗ[F] F,
      current.comp (originBoundary source target L) = 0 ∧ current c = 1 := by
  apply (no_affine_origins_iff_edge_obstruction source target L c).mp
  rintro ⟨z, hz⟩
  have fixed {v t : V} {es : List E} (walk : Walk source target v es t) :
      affineRun L c es (z v) = z t := by
    induction walk with
    | nil => rfl
    | cons e rest ih =>
      simp only [affineRun]
      rw [hz, ih]
  exact different (z root) ((fixed hu).trans (fixed hw).symm)

/-- On a finite indexed graph the dual obstruction is a conserved
family on edges. At a vertex, incoming probes balance outgoing probes
pulled back by the actual homogeneous transport. -/
theorem edge_obstruction_has_vertex_balance [Fintype E]
    (source target : E → V) (L : E → A →ₗ[F] A) (c : E → A)
    (obstruction : ∃ current : (E → A) →ₗ[F] F,
      current.comp (originBoundary source target L) = 0 ∧ current c = 1) :
    ∃ J : E → A →ₗ[F] F,
      (∀ z : V → A, (∑ e, J e (z (target e))) = ∑ e, J e (L e (z (source e)))) ∧
      (∑ e, J e (c e)) = 1 := by
  classical
  obtain ⟨current, hcurrent, hc⟩ := obstruction
  let J := (LinearMap.lsum F (fun _ : E => A) F).symm current
  have read (x : E → A) : current x = ∑ e, J e (x e) := by
    have hr : LinearMap.lsum F (fun _ : E => A) F J = current :=
      (LinearMap.lsum F (fun _ : E => A) F).apply_symm_apply current
    rw [← hr]
    simp [LinearMap.sum_apply]
  refine ⟨J, fun z => ?_, (read c).symm.trans hc⟩
  have h := LinearMap.congr_fun hcurrent z
  change current ((originBoundary source target L) z) = 0 at h
  rw [read] at h
  change (∑ e, J e (z (target e) - L e (z (source e)))) = 0 at h
  simp only [map_sub, Finset.sum_sub_distrib, sub_eq_zero] at h
  exact h

/-- A projected readout that admits invariant origins cannot carry a
nonzero edge pairing. This tests descent of a current to a proposed
original-coordinate action. -/
theorem projected_gauge_kills_edge_pairing [Fintype E]
    (source target : E → V)
    (c : E → A) {B : Type*} [AddCommGroup B] [Module F B]
    (P : V → A →ₗ[F] B) (M : E → B →ₗ[F] B)
    (origin : V → B)
    (fixed : ∀ e, M e (origin (source e)) + P (target e) (c e) = origin (target e))
    (J : E → B →ₗ[F] F)
    (balance : ∀ z : V → B, (∑ e, J e (z (target e))) = ∑ e, J e (M e (z (source e)))) :
    (∑ e, J e (P (target e) (c e))) = 0 := by
  have h (e : E) : P (target e) (c e) = origin (target e) - M e (origin (source e)) := by
    rw [← fixed e]
    abel
  simp_rw [h, map_sub]
  rw [Finset.sum_sub_distrib, balance origin, sub_self]

end Dual

end Foundations.Substitutions.ComponentActions.ReturnFactorAction
