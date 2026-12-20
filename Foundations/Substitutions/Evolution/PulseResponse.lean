import Std

/-! Timing and signed face response on a two-direction slab.
x and y below index the joint interior from zero. The physical
indices of the roots are (1,0) and (0,1), outside this interior. -/
namespace Foundations.Substitutions.Evolution.PulseResponse

def fired (date tick : Nat) : Int := if date ≤ tick then 1 else 0

def joint (base left right both tick : Nat) : Int :=
  fired both tick - fired left tick - fired right tick + fired base tick

theorem early (d t : Nat) :
    joint (d+1) (d+1) (d+1) d t = if t=d then 1 else 0 := by
  unfold joint fired
  repeat' first | omega | split

theorem held (d t : Nat) :
    joint (d+1) (d+1) (d+1) (d+1) t = 0 := by
  unfold joint
  omega

theorem constant_hold (d t : Nat) :
    joint (d+2) (d+2) (d+2) (d+1) t = if t=d+1 then 1 else 0 :=
  early (d+1) t

/-- A shared face is the difference of the two completed-cell indicators. -/
theorem two_lobes (d t : Nat) :
    joint (d+1) (d+1) (d+1) d t - joint (d+2) (d+2) (d+2) (d+1) t =
      if t=d then 1 else if t=d+1 then -1 else 0 := by
  rw [early,constant_hold]
  repeat' first | omega | split

def arrival (x y : Nat) := x+y+1
def probed (g x y : Nat) := arrival x y + if g ≤ x then 1 else 0

/-- On the source-side boundary of the joint grid, a single hold is
passed forward by the latest-parent rule. -/
theorem bottom (g x : Nat) :
    probed g (x+1) 0 = max (x+2) (probed g x 0+1) +
      if x+1=g then 1 else 0 := by
  unfold probed arrival
  repeat' first | omega | split

theorem interior (g x y : Nat) :
    probed g (x+1) (y+1) =
      max (probed g (x+1) y) (probed g x (y+1)) + 1 := by
  unfold probed arrival
  repeat' first | omega | split

theorem side (g y : Nat) :
    probed g 0 (y+1) = max (y+2) (probed g 0 y+1) := by
  unfold probed arrival
  repeat' first | omega | split

theorem survivor (g x y t : Nat) :
    let d := arrival x y
    joint (d+1) (d+1) (d+1) (probed g x y) t =
      if x < g ∧ t=d then 1 else 0 := by
  dsimp only [probed]
  split
  · rw [held,if_neg (by omega)]
  · simp only [Nat.add_zero,early]
    repeat' first | omega | split

/-- Holding the second cell of the bottom row leaves one responsive
site per tick until the far edge is reached. -/
theorem ray (x y t : Nat) :
    let d := arrival x y
    joint (d+1) (d+1) (d+1) (probed 1 x y) t =
      if x=0 ∧ t=y+1 then 1 else 0 := by
  dsimp only
  rw [survivor]
  unfold arrival
  repeat' first | omega | split

end Foundations.Substitutions.Evolution.PulseResponse
