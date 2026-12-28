module

public import SmalePugh.Proof.RadialInverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Removing the apparent pole of the positive height driver

Only the graph restriction is used. The difference from the graph
value is divisible by z − k(t) even at both corners.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace SmalePugh.Proof.Lens
open Support Support.Lens Support.Planar Support.Flow
@[expose] public section

def ev (R : BiPoly) (x : Plane) := val R x.1 x.2

@[fun_prop] theorem ev_smooth (R : BiPoly) : ContDiff ℝ 1 (ev R) :=
  (polynomial_smooth R).of_le (by simp)

@[fun_prop] theorem ev_cont (R : BiPoly) : Continuous (ev R) := (ev_smooth R).continuous

theorem polynomial_difference (R : BiPoly) :
    ∃ P : Plane → ℝ, ContDiff ℝ 1 P ∧ ∀ x,
      ev R x = val R x.1 (k x.1) + (x.2-k x.1)*P x := by
  induction R using MvPolynomial.induction_on with
  | C a =>
    exact ⟨fun _ => 0,contDiff_const,fun x => by simp [ev,val]⟩
  | add p q hp hq =>
    obtain ⟨P,hP,he⟩ := hp
    obtain ⟨Q,hQ,he'⟩ := hq
    refine ⟨P+Q,hP.add hQ,fun x => ?_⟩
    simp only [ev,val,map_add,Pi.add_apply] at *
    rw [he,he']
    ring
  | mul_X p i hp =>
    obtain ⟨P,hP,he⟩ := hp
    fin_cases i
    · refine ⟨fun x => P x*x.1,hP.mul contDiff_fst,fun x => ?_⟩
      simp [ev,val] at *
      rw [he]; ring
    · refine ⟨fun x => P x*k x.1+ev p x,?_,fun x => ?_⟩
      · unfold k; fun_prop
      · simp [ev,val] at *
        rw [he]; ring

def difference (R : BiPoly) := (polynomial_difference R).choose
@[fun_prop] theorem difference_smooth (R : BiPoly) : ContDiff ℝ 1 (difference R) :=
  (polynomial_difference R).choose_spec.1
@[fun_prop] theorem difference_cont (R : BiPoly) : Continuous (difference R) :=
  (difference_smooth R).continuous

def reduced (α : ℝ) (R S : BiPoly) (B : Polynomial ℝ) (x : Plane) (q : ℝ) :=
  -B.eval x.1 + dk x.1*(q-1)*difference R x -
    ((1+α)*q-α)*ev S x + ev S (x.1,k x.1)

theorem reduced_eq {R S : BiPoly} {B : Polynomial ℝ} {r : ℕ} {α q : ℝ} {x : Plane}
    (h : Restrict r R S (fun t => -k t * B.eval t)) (he : x.2 = k x.1*q) :
    k x.1 * reduced α R S B x q = dk x.1 * ev R x - w α x * ev S x := by
  have hd : ev R x = val R x.1 (k x.1) + (x.2-k x.1)*difference R x :=
    (polynomial_difference R).choose_spec.2 x
  rw [reduced,w,hd,he]
  unfold ev val
  have hg := h.2.2 x.1
  unfold val at hg
  linear_combination -hg

theorem reduced_top (α : ℝ) (R S : BiPoly) (B : Polynomial ℝ) (t : ℝ) :
    reduced α R S B (t,k t) 1 = -B.eval t := by
  simp only [reduced]
  ring

structure Frame where
  p : Pair
  pos : Bool
  α : ℝ
  M : ℝ
  r : ℕ
  c : Coefficients
  mode : Mode pos α M
  data : Data p pos r c

namespace Frame

theorem positive (A : Frame) : 0 < A.α := by
  have h := A.mode
  unfold Mode at h
  split at h
  · obtain ⟨_,l,hl,he⟩ := h
    rw [he]
    positivity
  · rw [h.1]; exact zero_lt_one

theorem simple (A : Frame) (h : A.pos = false) : A.α = 1 := by
  have hm := A.mode
  simp [Mode,h] at hm
  exact hm.1

theorem unshifted (A : Frame) (h : A.pos = true) : A.M = 0 := by
  have hm := A.mode
  simp [Mode,h] at hm
  exact hm.1

def invV (A : Frame) (x : Plane) (κ : ℝ) :=
  if A.pos then κ*x.2^A.α else κ/(1-κ*A.M)

def R (A : Frame) (x : Plane) (κ : ℝ) := ev A.c.R₀ x + A.invV x κ * ev A.c.R₁ x
def S (A : Frame) (x : Plane) (κ : ℝ) := ev A.c.S₀ x + A.invV x κ * ev A.c.S₁ x

def numerator (A : Frame) (x : Plane) (q κ : ℝ) :=
  if A.pos then x.2^A.α *
    (reduced A.α A.c.R₀ A.c.S₀ A.p.2 x q +
      A.invV x κ * reduced A.α A.c.R₁ A.c.S₁ A.p.1 x q)
  else q * (dk x.1 * A.R x κ - w A.α x * A.S x κ)

def denominator (A : Frame) (x : Plane) (q κ : ℝ) :=
  D₀ A.α x.1 q + κ*x.2^A.α*(1-q)*
    ((x.2-starZ A.α)*A.R x κ - (x.1-1/2)*x.2*A.S x κ)

theorem numerator_eq (A : Frame) {x : Plane} {q : ℝ} (κ : ℝ) (he : x.2 = k x.1*q) :
    k x.1 * A.numerator x q κ =
      x.2^A.α * (dk x.1 * A.R x κ - w A.α x * A.S x κ) := by
  rw [numerator]
  split
  next h =>
    have hd := A.data
    simp only [Data,h,ite_true] at hd
    rw [mul_left_comm, mul_add,mul_left_comm (k x.1) (A.invV _ _),
      reduced_eq hd.1 he,reduced_eq hd.2 he,R,S]
    ring
  next h =>
    rw [A.simple (Bool.eq_false_iff.mpr h), Real.rpow_one, he]
    ring

theorem denominator_eq (A : Frame) {x : Plane} {q κ e : ℝ}
    (he : x.2 = k x.1*q) (hκ : κ*level A.α x = e) :
    k x.1 * A.denominator x q κ = D A.α x +
      e*((x.2-starZ A.α)*A.R x κ - (x.1-1/2)*x.2*A.S x κ) := by
  rw [denominator,D_eq A.positive he,← hκ,level,he]
  ring

end Frame
end
end SmalePugh.Proof.Lens
end
