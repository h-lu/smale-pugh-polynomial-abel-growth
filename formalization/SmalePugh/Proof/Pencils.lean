module

public import SmalePugh.Proof.ReturnVariation
import Mathlib.Tactic.Linarith

/-!
# Three coefficient perturbations preserving the separate constraints
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Generic
open SmalePugh.Support SmalePugh.Support.Growth
@[expose] public section


open Polynomial Arc

def line (P W : Polynomial ℝ) (s : ℝ) := P + C s * W

def window (g : Polynomial ℝ) : Polynomial ℝ := X*(1-X)*g

def free (p : Pair) (s : ℝ) : Pair := (p.1,line p.2 1 s)

def preserveA (g B : Polynomial ℝ) (s : ℝ) : Pair := (g,line B (window g).derivative s)

def preserveB (g P : Polynomial ℝ) (s : ℝ) := RationalPair g (line P (window g) s)

@[simp] theorem line_zero (P W : Polynomial ℝ) : line P W 0 = P := by simp [line]
@[simp] theorem free_zero (p : Pair) : free p 0 = p := by simp [free]

@[simp] theorem lift_add (P Q : Polynomial ℝ) : lift (P+Q) = lift P + lift Q := by
  ext t; simp
@[simp] theorem lift_mul (P Q : Polynomial ℝ) : lift (P*Q) = lift P * lift Q := by
  ext t; simp
@[simp] theorem lift_neg (P : Polynomial ℝ) : lift (-P) = -lift P := by
  ext t; simp
@[simp] theorem lift_one : lift 1 = 1 := by ext t; simp

theorem lift_line (P W : Polynomial ℝ) (s : ℝ) : lift (line P W s) = lift P + s • lift W := by
  ext t; simp [line]

theorem line_derivative (P W : Polynomial ℝ) (s : ℝ) :
    (line P W s).derivative = line P.derivative W.derivative s := by
  simp [line]

theorem deriv_lift (P W : Polynomial ℝ) (s : ℝ) :
    HasDerivAt (fun t => lift (line P W t)) (lift W) s := by
  simp_rw [lift_line]
  simpa using! (((hasDerivAt_id' s).smul_const (lift W)).const_add (lift P))

theorem analytic_line (P W : Polynomial ℝ) (a b s : ℝ) :
    AnalyticAt ℝ (fun u => Arc.coeff (K := ℝ) a b (line P W u)) s := by
  have he (u : ℝ) : Arc.coeff (K := ℝ) a b (line P W u) =
      Arc.coeff a b P + u • Arc.coeff a b W := by
    ext t
    simp [line]
  simp_rw [he]
  exact analyticAt_const.add (analyticAt_id.smul analyticAt_const)

theorem free_family (p : Pair) : Family (free p) :=
  fun a b s => ⟨analyticAt_const (v := Arc.coeff (K := ℝ) a b p.1),analytic_line p.2 1 a b s⟩

theorem preserveA_family (g B : Polynomial ℝ) : Family (preserveA g B) :=
  fun a b s => ⟨analyticAt_const (v := Arc.coeff (K := ℝ) a b g),analytic_line B (window g).derivative a b s⟩

theorem preserveB_family (g P : Polynomial ℝ) : Family (preserveB g P) := by
  intro a b s
  let W := window g
  refine ⟨?_,analyticAt_const (v := Arc.coeff (K := ℝ) a b g)⟩
  have he (u : ℝ) : Arc.coeff (K := ℝ) a b (preserveB g P u).1 =
      -Arc.coeff a b (line P W u) * (Arc.coeff a b (line P.derivative W.derivative u) +
        Arc.coeff a b g) := by
    ext t
    simp [preserveB,RationalPair,W,line_derivative]
  simp_rw [he]
  exact (analytic_line _ _ _ _ _).neg.mul ((analytic_line _ _ _ _ _).add analyticAt_const)

theorem preserveB_deriv (g P : Polynomial ℝ) (s : ℝ) :
    let H := line P (window g) s
    HasDerivAt (fun t => lift (preserveB g P t).1)
      (-lift (window g) * (lift H.derivative + lift g) - lift H * lift (window g).derivative) s := by
  simp only [preserveB,RationalPair,lift_mul,lift_neg,lift_add,line_derivative]
  convert (deriv_lift P (window g) s).neg.mul
    ((deriv_lift P.derivative (window g).derivative s).add_const (lift g)) using 1
  simp only [Pi.neg_apply]
  ring

variable {s x : ℝ}

theorem free_hyperbolic {p : Pair} (h : RegularAt (free p) s)
    (hx : x ∈ closed (free p s) 0) (hn : x ≠ 0) : Hyperbolic (free p s) 0 x := by
  apply h x hx
  obtain ⟨U,V,hU,hV,hv,he⟩ := (free_family p).variation hx.1
    (hasDerivAt_const s (lift p.1)) (deriv_lift p.2 1 s)
  rw [he]
  simp only [lift_one,zero_mul,zero_add,one_mul] at hv
  exact (finish_pos hV hv (fun t => by simp [sq_nonneg])
    ⟨initial 0 1,by simp [hU.1,sq_pos_of_ne_zero hn]⟩).ne'

end
end SmalePugh.Proof.Generic
end
