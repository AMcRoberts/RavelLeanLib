import Mathlib

/-! Loss along a path of isometric transports, and its weighted loop comparison. -/

namespace Foundations.Spectral.TransportLoss

open scoped BigOperators

universe u v w

variable {Vertex : Type u} {Edge : Type v} {Fibre : Type w}
variable [NormedAddCommGroup Fibre] [NormedSpace ℝ Fibre]

/-- A path keeps its endpoint types and each occurrence of an edge. -/
inductive Path (source target : Edge → Vertex) : Vertex → Vertex → Type (max u v) where
  | nil (v : Vertex) : Path source target v v
  | cons (e : Edge) {v : Vertex} (tail : Path source target (target e) v) :
      Path source target (source e) v

variable {source target : Edge → Vertex} {a b : Vertex}

def Path.edges : {a b : Vertex} → Path source target a b → List Edge
  | _, _, .nil _ => []
  | _, _, .cons e tail => e :: tail.edges

/-- Compose transports from the end of a path back to its start. -/
def Path.transport (U : Edge → Fibre ≃ₗᵢ[ℝ] Fibre) :
    {a b : Vertex} → Path source target a b → Fibre → Fibre
  | _, _, .nil _ => id
  | _, _, .cons e tail => fun x => U e (tail.transport U x)

def edgeLoss (U : Edge → Fibre ≃ₗᵢ[ℝ] Fibre) (f : Vertex → Fibre) (e : Edge) : ℝ :=
  ‖f (source e) - U e (f (target e))‖

theorem path_defect_le_sum (U : Edge → Fibre ≃ₗᵢ[ℝ] Fibre) (f : Vertex → Fibre)
    (p : Path source target a b) :
    ‖f a - p.transport U (f b)‖ ≤ (p.edges.map (edgeLoss (source := source) (target := target) U f)).sum := by
  induction p with
  | nil v =>
      simp [Path.transport, Path.edges]
  | @cons e v tail ih =>
      change ‖f (source e) - U e (tail.transport U (f v))‖ ≤
        edgeLoss U f e + (tail.edges.map (edgeLoss (source := source) (target := target) U f)).sum
      calc
        _ ≤ ‖f (source e) - U e (f (target e))‖ +
              ‖U e (f (target e)) - U e (tail.transport U (f v))‖ := by
          rw [norm_sub_rev (U e (f (target e))) (U e (tail.transport U (f v)))]
          simpa using norm_sub_le (f (source e) - U e (f (target e)))
            (U e (tail.transport U (f v)) - U e (f (target e)))
        _ = edgeLoss U f e + ‖f (target e) - tail.transport U (f v)‖ := by
          rw [← map_sub, LinearIsometryEquiv.norm_map]
          rfl
        _ ≤ _ := add_le_add_right ih _

/-- The length factor counts repeated visits to an edge separately. -/
theorem path_defect_sq_le (U : Edge → Fibre ≃ₗᵢ[ℝ] Fibre) (f : Vertex → Fibre)
    (p : Path source target a b) :
    ‖f a - p.transport U (f b)‖ ^ 2 ≤ (p.edges.length : ℝ) *
      (p.edges.map fun e => edgeLoss (source := source) (target := target) U f e ^ 2).sum := by
  let loss := edgeLoss (source := source) (target := target) U f
  have h := path_defect_le_sum U f p
  calc
    _ ≤ ((p.edges.map loss).sum) ^ 2 := by
      nlinarith [norm_nonneg (f a - p.transport U (f b))]
    _ = (∑ i : Fin p.edges.length, loss p.edges[i.val]) ^ 2 := by
      rw [← List.ofFn_getElem_eq_map, List.sum_ofFn]
    _ ≤ (p.edges.length : ℝ) * ∑ i : Fin p.edges.length, loss p.edges[i.val] ^ 2 := by
      simpa using sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin p.edges.length)))
        (f := fun i => loss p.edges[i.val])
    _ = _ := by rw [← List.ofFn_getElem_eq_map, List.sum_ofFn]

/-- Weighted return witnesses bound the total loss by their use of the underlying paths. -/
theorem weighted_loop_loss {Witness : Type*} (s : Finset Witness)
    (root : Witness → Vertex) (loop : ∀ i, Path source target (root i) (root i))
    (weight : Witness → ℝ) (nonneg : ∀ i ∈ s, 0 ≤ weight i)
    (U : Edge → Fibre ≃ₗᵢ[ℝ] Fibre) (f : Vertex → Fibre) :
    (∑ i ∈ s, weight i * ‖f (root i) - (loop i).transport U (f (root i))‖ ^ 2) ≤
      ∑ i ∈ s, weight i * ((loop i).edges.length : ℝ) *
        ((loop i).edges.map fun e => edgeLoss (source := source) (target := target) U f e ^ 2).sum := by
  apply Finset.sum_le_sum
  intro i hi
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (path_defect_sq_le U f (loop i)) (nonneg i hi)

private lemma weighted_list_sum [Fintype Edge] [DecidableEq Edge] (l : List Edge) (g : Edge → ℝ) :
    (l.map g).sum = ∑ e : Edge, (l.count e : ℝ) * g e := by
  induction l with
  | nil => simp
  | cons a l ih =>
      simp only [List.map_cons, List.sum_cons, ih, List.count_cons, beq_iff_eq, Nat.cast_add]
      have e (b : Edge) : ((if a = b then 1 else 0 : ℕ) : ℝ) = if a = b then 1 else 0 := by
        split_ifs <;> norm_num
      simp_rw [e, add_mul, Finset.sum_add_distrib]
      simp [add_comm]

/-- A lower loss on the selected loops transfers to the edge energy when their weighted
edge counts are bounded by the edge capacities. -/
theorem weighted_loop_coercivity [Fintype Edge] [DecidableEq Edge] {Witness : Type*}
    (s : Finset Witness) (root : Witness → Vertex) (loop : ∀ i, Path source target (root i) (root i))
    (weight : Witness → ℝ) (nonneg : ∀ i ∈ s, 0 ≤ weight i)
    (U : Edge → Fibre ≃ₗᵢ[ℝ] Fibre) (f : Vertex → Fibre) (capacity : Edge → ℝ) (mass : ℝ)
    (lower : mass ≤ ∑ i ∈ s, weight i * ‖f (root i) - (loop i).transport U (f (root i))‖ ^ 2)
    (counts : ∀ e : Edge,
      (∑ i ∈ s, weight i * ((loop i).edges.length : ℝ) * ((loop i).edges.count e : ℝ)) ≤ capacity e) :
    mass ≤ ∑ e : Edge, capacity e * edgeLoss (source := source) (target := target) U f e ^ 2 := by
  calc
    _ ≤ ∑ i ∈ s, weight i * ‖f (root i) - (loop i).transport U (f (root i))‖ ^ 2 := lower
    _ ≤ ∑ i ∈ s, weight i * ((loop i).edges.length : ℝ) *
        ((loop i).edges.map fun e => edgeLoss (source := source) (target := target) U f e ^ 2).sum :=
      weighted_loop_loss s root loop weight nonneg U f
    _ = ∑ e : Edge, (∑ i ∈ s, weight i * ((loop i).edges.length : ℝ) * ((loop i).edges.count e : ℝ)) *
        edgeLoss (source := source) (target := target) U f e ^ 2 := by
      simp_rw [weighted_list_sum, Finset.mul_sum, Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
    _ ≤ _ := Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_right (counts e) (sq_nonneg _)

/-- A path whose edges have different response costs can be charged to
the underlying losses without replacing those costs by a path count. -/
theorem path_response_budget (U : Edge → Fibre ≃ₗᵢ[ℝ] Fibre) (f : Vertex → Fibre)
    (cost loss : Edge → ℝ) (hc : ∀ e, 0 ≤ cost e) (hl : ∀ e, 0 ≤ loss e)
    (edge : ∀ e, edgeLoss (source := source) (target := target) U f e ^ 2 ≤ cost e * loss e)
    (p : Path source target a b) :
    ‖f a - p.transport U (f b)‖ ^ 2 ≤ (p.edges.map cost).sum * (p.edges.map loss).sum := by
  let grade := edgeLoss (source := source) (target := target) U f
  have h := path_defect_le_sum U f p
  calc
    _ ≤ ((p.edges.map grade).sum) ^ 2 := by
      nlinarith [norm_nonneg (f a - p.transport U (f b))]
    _ = (∑ i : Fin p.edges.length, grade p.edges[i.val]) ^ 2 := by
      rw [← List.ofFn_getElem_eq_map, List.sum_ofFn]
    _ ≤ (∑ i : Fin p.edges.length, cost p.edges[i.val]) *
        ∑ i : Fin p.edges.length, loss p.edges[i.val] := by
      exact Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
        (fun i _ => hc p.edges[i.val]) (fun i _ => hl p.edges[i.val])
        (fun i _ => edge p.edges[i.val])
    _ = _ := by simp only [← List.ofFn_getElem_eq_map, List.sum_ofFn]

/-- A family of open comparison paths covers its endpoint differences.
Every occurrence of a response is charged to the edge where it was read. -/
theorem weighted_response_coverage [Fintype Edge] [DecidableEq Edge] {Witness : Type*}
    (s : Finset Witness) (left right : Witness → Vertex)
    (path : ∀ i, Path source target (left i) (right i))
    (weight : Witness → ℝ) (nonneg : ∀ i ∈ s, 0 ≤ weight i)
    (U : Edge → Fibre ≃ₗᵢ[ℝ] Fibre) (f : Vertex → Fibre)
    (cost loss capacity : Edge → ℝ) (hc : ∀ e, 0 ≤ cost e) (hl : ∀ e, 0 ≤ loss e)
    (edge : ∀ e, edgeLoss (source := source) (target := target) U f e ^ 2 ≤ cost e * loss e)
    (load : ∀ e : Edge, (∑ i ∈ s, weight i * ((path i).edges.map cost).sum *
      ((path i).edges.count e : ℝ)) ≤ capacity e) :
    (∑ i ∈ s, weight i * ‖f (left i) - (path i).transport U (f (right i))‖ ^ 2) ≤
      ∑ e : Edge, capacity e * loss e := by
  calc
    _ ≤ ∑ i ∈ s, weight i * (((path i).edges.map cost).sum * ((path i).edges.map loss).sum) :=
      Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
        (path_response_budget U f cost loss hc hl edge (path i)) (nonneg i hi)
    _ = ∑ e : Edge, (∑ i ∈ s, weight i * ((path i).edges.map cost).sum *
            ((path i).edges.count e : ℝ)) * loss e := by
      simp_rw [weighted_list_sum (g := loss), Finset.mul_sum, Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
    _ ≤ _ := Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_right (load e) (hl e)

/-- Coverage by a random family of legal paths with continuous state
spaces. The cost is charged to the law of the actual path occurrences;
the set of edges need not be enumerated. -/
theorem integrated_response_coverage {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) (left right : Ω → Vertex)
    (path : ∀ x, Path source target (left x) (right x))
    (U : Edge → Fibre ≃ₗᵢ[ℝ] Fibre) (f : Vertex → Fibre) (weight : Ω → ℝ)
    (nonneg : ∀ x, 0 ≤ weight x)
    (cost loss : Edge → ℝ) (hc : ∀ e, 0 ≤ cost e) (hl : ∀ e, 0 ≤ loss e)
    (edge : ∀ e, edgeLoss (source := source) (target := target) U f e ^ 2 ≤ cost e * loss e)
    (hi : MeasureTheory.Integrable (fun x => weight x *
      ‖f (left x) - (path x).transport U (f (right x))‖ ^ 2) μ)
    (hj : MeasureTheory.Integrable (fun x => weight x *
      (((path x).edges.map cost).sum * ((path x).edges.map loss).sum)) μ) :
    (∫ x, weight x * ‖f (left x) - (path x).transport U (f (right x))‖ ^ 2 ∂μ) ≤
      ∫ x, weight x * (((path x).edges.map cost).sum * ((path x).edges.map loss).sum) ∂μ := by
  exact MeasureTheory.integral_mono hi hj fun x =>
    mul_le_mul_of_nonneg_left (path_response_budget U f cost loss hc hl edge (path x)) (nonneg x)

end Foundations.Spectral.TransportLoss
