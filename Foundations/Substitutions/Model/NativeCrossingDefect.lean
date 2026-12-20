import Mathlib

/-! Iteration 7. Standalone algebraic verification of the actual normalized
prefix crossing. The existing `NativeOrderedDefect_fixed` branch equivalence,
Pisot transience and reflected contraction are external results for applying
this algebra to the native packet. No physical Wilson identification is assumed.
-/
namespace NativeCrossingDefect

variable {G : Type*} [Group G]

def cellCross (u v : G) : G := v⁻¹ * u * v

theorem cross_product (u v : G) : u * v = v * cellCross u v := by
  unfold cellCross
  group

theorem cell_pasting (u v w : G) :
    cellCross (u * w) v = cellCross u v * cellCross w v := by
  unfold cellCross
  group

theorem signal_pasting (u v w : G) :
    cellCross u (v * w) = cellCross (cellCross u v) w := by
  unfold cellCross
  group

def seam (l r k : G) : G := l⁻¹ * k * r

def sourceRecord (l r s : G) : G := l * s * r⁻¹

theorem source_seam (l r k : G) : sourceRecord l r (seam l r k) = k := by
  unfold sourceRecord seam
  group

theorem seam_source (l r s : G) : seam l r (sourceRecord l r s) = s := by
  unfold seam sourceRecord
  group

def cross (s a b : G) : G := a⁻¹ * s * b

def holonomy (s t a b : G) : G := a * t * b⁻¹ * s⁻¹

theorem cross_comp (s a b c d : G) :
    cross (cross s a b) c d = cross s (a * c) (b * d) := by
  unfold cross
  group

theorem canonical_seam_step (l r a b : G) :
    seam (l * a) (r * b) 1 = cross (seam l r 1) a b := by
  unfold seam cross
  group

theorem canonical_flat (l r a b : G) :
    holonomy (seam l r 1) (seam (l * a) (r * b) 1) a b = 1 := by
  unfold holonomy seam
  group

/-- All of the extra seam curvature is the change of the source-frame record. -/
theorem general_seam_curvature (l r a b k k' : G) :
    holonomy (seam l r k) (seam (l * a) (r * b) k') a b =
      l⁻¹ * (k' * k⁻¹) * l := by
  unfold holonomy seam
  group

theorem flat_iff_source_constant (l r a b k k' : G) :
    holonomy (seam l r k) (seam (l * a) (r * b) k') a b = 1 ↔ k' = k := by
  rw [general_seam_curvature]
  constructor
  · intro h
    calc
      k' = l * (l⁻¹ * (k' * k⁻¹) * l) * l⁻¹ * k := by group
      _ = k := by rw [h]; group
  · intro h
    rw [h]
    group

def exterior (l r : G) : G := r * l⁻¹

theorem exterior_increment (l r a b : G) :
    exterior (l * a) (r * b) * (exterior l r)⁻¹ =
      r * (b * a⁻¹) * r⁻¹ := by
  unfold exterior
  group

/-- Squaring the canonical seam retains the exterior-return change, but
this identity alone is not a Wilson force law. -/
theorem squared_seam_curvature (l r a b : G) :
    holonomy (seam l r 1 * seam l r 1)
      (seam (l * a) (r * b) 1 * seam (l * a) (r * b) 1) a b =
      l⁻¹ * (exterior (l * a) (r * b) * (exterior l r)⁻¹) * l := by
  unfold holonomy seam exterior
  group

end NativeCrossingDefect

#print axioms NativeCrossingDefect.cross_product
#print axioms NativeCrossingDefect.cell_pasting
#print axioms NativeCrossingDefect.signal_pasting
#print axioms NativeCrossingDefect.source_seam
#print axioms NativeCrossingDefect.seam_source
#print axioms NativeCrossingDefect.cross_comp
#print axioms NativeCrossingDefect.canonical_seam_step
#print axioms NativeCrossingDefect.canonical_flat
#print axioms NativeCrossingDefect.general_seam_curvature
#print axioms NativeCrossingDefect.flat_iff_source_constant
#print axioms NativeCrossingDefect.exterior_increment
#print axioms NativeCrossingDefect.squared_seam_curvature
