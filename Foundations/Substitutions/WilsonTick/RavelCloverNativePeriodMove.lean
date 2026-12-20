import Foundations.Substitutions.WilsonTick.RavelCloverNativeRecutCarrier

/-! # The adjoint of one Wilson insertion at a moving cut -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

namespace Recut
variable {l : ℕ+} {n b N p c : ℕ}

variable {d H k : ℕ}


structure Chain (l : ℕ+) where
  count : ℕ
  sites : Fin count → Site l

def push (c : ℕ) (x : Site l) (y : Chain l) : Chain l :=
  ⟨1+y.count,attach c (fun _ : Fin 1 => x) y.sites⟩

def overlap (g : GaugeGroup) (slope : ℝ) (N p : ℕ)
    (y z : Chain (ravelLattice g slope N p)) :=
  (moment g slope N p (join y.sites z.sites)).re

theorem move_product (f : Site l → ℝ) (c : ℕ) (x : Site l) (y z : Chain l) :
    (∏ i, f (join (push c x y).sites z.sites i)) =
    ∏ i, f (advance (join y.sites (push c (turn c x) z).sites) c i) := by
  have a : reflSite (turn c x) + tsite l c = x := by
    rw [turn,reflSite_reflSite,sub_add_cancel]
  change (∏ i : Fin ((1+y.count)+z.count),
    f (join (attach c (fun _ : Fin 1 => x) y.sites) z.sites i)) =
    ∏ i : Fin (y.count+(1+z.count)),
      f (advance (join y.sites (attach c (fun _ : Fin 1 => turn c x) z.sites)) c i)
  unfold join attach advance
  simp only [Fin.prod_univ_add,Fin.append_left,Fin.append_right,
    Fin.prod_univ_one,a,past]
  ring

theorem move_one (hz : 0 < traceNormalization g slope N)
    (c : ℕ) (x : Site (ravelLattice g slope N p)) (y z : Chain (ravelLattice g slope N p)) :
    overlap g slope N p (push c x y) z = overlap g slope N p y (push c (turn c x) z) := by
  unfold overlap
  rw [← moment_shift hz (join y.sites _) c,field_integral hz,field_integral hz,
    Complex.ofReal_re,Complex.ofReal_re]
  apply integral_congr_ae
  filter_upwards with U
  exact move_product (fun u => scale g slope N p *
    (cloverEnergy u U - sliceMean (law g slope N p))) c x y z

theorem turn_invol (c : ℕ) (x : Site l) : turn c (turn c x) = x := by
  have e : turn c x = reflSite x + tsite l c := by
    have q := past (x-tsite l c) c
    rw [sub_add_cancel] at q
    exact q.symm
  rw [e,turn,add_sub_cancel_right,reflSite_reflSite]

def side (c : ℕ) (x : Site l) (i : ℕ) :=
  if i % 2 = 0 then x else turn c x

def walk (c : ℕ) (x : Site l) (y : Chain l) : ℕ → Chain l
  | 0 => y
  | j+1 => push c (side c x j) (walk c x y j)

theorem walk_count (c : ℕ) (x : Site l) (y : Chain l) (i : ℕ) :
    (walk c x y i).count = i + y.count := by
  induction i with
  | zero => simp [walk]
  | succ i ih => simp only [walk,push,ih]; omega

theorem move_walk (hz : 0 < traceNormalization g slope N)
    (c : ℕ) (x : Site (ravelLattice g slope N p)) (y : Chain (ravelLattice g slope N p))
    (i j : ℕ) (par : (i+1)%2 = j%2) :
    overlap g slope N p (walk c x y (i+1)) (walk c x y j) =
    overlap g slope N p (walk c x y i) (walk c x y (j+1)) := by
  have e : turn c (side c x i) = side c x j := by
    unfold side
    split_ifs <;> first | exact turn_invol _ _ | rfl | omega
  rw [walk,move_one hz,e,walk.eq_2 c x y j]

def profile (g : GaugeGroup) (slope : ℝ) (N p c : ℕ)
    (x : Site (ravelLattice g slope N p)) (y : Chain (ravelLattice g slope N p)) (i : ℕ) :=
  diag g slope N p (walk c x y i).sites

theorem walk_gram (hz : 0 < traceNormalization g slope N)
    (c : ℕ) (x : Site (ravelLattice g slope N p)) (y : Chain (ravelLattice g slope N p))
    {i j k : ℕ} (eq : i+j = 2*k) :
    overlap g slope N p (walk c x y i) (walk c x y j) = profile g slope N p c x y k := by
  have go (a b : ℕ) (par : a%2 = b%2) :
      overlap g slope N p (walk c x y a) (walk c x y b) =
        overlap g slope N p y (walk c x y (a+b)) := by
    induction a generalizing b with
    | zero => rw [walk,zero_add]
    | succ a ih =>
      rw [move_walk hz c x y a b par,ih (b+1) (by omega),show a+(b+1)=a+1+b by omega]
  exact (go i j (by omega)).trans (by rw [show i+j=k+k by omega]; exact (go k k rfl).symm)

end Recut

end
end Foundations.Substitutions.WilsonTick.CloverNative
