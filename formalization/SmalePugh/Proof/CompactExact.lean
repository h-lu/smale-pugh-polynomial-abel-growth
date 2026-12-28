module

public import SmalePugh.Proof.CompactIntegrals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp

/-!
# Polynomial identities for integration by parts in the three periods
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.PF
open SmalePugh.Support
@[expose] public section

open Bern


open Cubic

def H : Idx → ℝ → Fin 4 → ℝ :=
  ![(fun x =>
      ![-2208*x^5 + 11040*x^4 - 28104*x^3 + 40152*x^2 - 19912*x - 968,
        -6416*x^5 + 32080*x^4 - 26808*x^3 - 47896*x^2 + 38392*x + 10648,
        6008*x^5 - 30040*x^4 + 64168*x^3 - 72344*x^2 + 32208*x,
        10824*x^5 - 54120*x^4 + 58520*x^3 + 40920*x^2 - 56144*x]),
    (fun x =>
      ![-984*x^5 + 4920*x^4 - 7288*x^3 + 2184*x^2 + 6272*x - 5104,
        -6144*x^5 + 30720*x^4 - 49384*x^3 + 25272*x^2 + 504*x - 968,
        3424*x^5 - 17120*x^4 + 26392*x^3 - 10696*x^2 - 12648*x + 10648,
        9944*x^5 - 49720*x^4 + 85448*x^3 - 57464*x^2 + 11792*x]),
    (fun x =>
      ![-904*x^5 + 4520*x^4 - 9576*x^3 + 10648*x^2 - 5760*x + 1072,
        -4600*x^5 + 23000*x^4 - 38360*x^3 + 23080*x^2 + 1984*x - 5104,
        2896*x^5 - 14480*x^4 + 28296*x^3 - 26968*x^2 + 11224*x - 968,
        7040*x^5 - 35200*x^4 + 57464*x^3 - 31592*x^2 - 8360*x + 10648])]

def head (i : Idx) (x t : ℝ) : ℝ :=
  H i x 0 + H i x 1*t + H i x 2*t^2 + H i x 3*t^3

def head₁ (i : Idx) (x t : ℝ) : ℝ := H i x 1 + 2*H i x 2*t + 3*H i x 3*t^2

theorem head_deriv (i : Idx) (x t : ℝ) : HasDerivAt (head i x) (head₁ i x t) t := by
  have hd := hasDerivAt_id' t
  convert (((((hd.const_mul (H i x 1)).const_add (H i x 0))).add
    ((hd.fun_pow 2).const_mul (H i x 2))).add ((hd.fun_pow 3).const_mul (H i x 3))) using 1
  · rfl
  unfold head₁; norm_num; ring

theorem W_rate (t : ℝ) : Cubic.W.derivative.eval t = -44*t^3+12*t^2+20*t-4 := by
  simp [W,U,Polynomial.derivative_pow]; ring

theorem ev_cons {x : ℝ} (hx : x < 1) (n : ℕ) (a : ℤ) (l : Co) :
    ev (n+1) (a :: l) x = (a:ℝ)*(1-x)^(n+1) + x*ev n l x := by
  simp only [ev,pol_cons,Polynomial.eval_add,Polynomial.eval_C,Polynomial.eval_mul,Polynomial.eval_X,
    pow_succ,arg]
  have hn := (sub_pos.mpr hx).ne'
  field_simp

theorem ev_last (x : ℝ) (a : ℤ) : ev 0 [a] x = a := by simp [ev,pol,Sample.form]

theorem ev_nil (x : ℝ) : ev 0 [] x = 0 := by simp [ev,pol,Sample.form]

def combine (x : ℝ) (i : Idx) (t : ℝ) := A x i 0 + A x i 1*t + A x i 2*t^2

set_option maxHeartbeats 2000000

theorem head_ends (i : Idx) {x : ℝ} (hx : x < 1) :
    head i x 1 - head i x (-1) = (1-x)*b x i := by
  fin_cases i <;>
    simp only [b,bData,head,H,Matrix.cons_val,Fin.reduceFinMk,ev_cons hx 6,ev_cons hx 5,
      ev_cons hx 4,ev_cons hx 3,ev_cons hx 2,ev_cons hx 1,ev_cons hx 0,ev_last] <;>
    push_cast <;> ring

theorem differential_identity (i : Idx) {x : ℝ} (hx : x < 1) (t : ℝ) :
    x*p x*((1-x)*(1-W.eval t/2)*t^i.val) - combine x i t*rad x t =
      head₁ i x t * rad x t - head i x t * (x*(2-x)*W.derivative.eval t/2)/2 := by
  fin_cases i <;>
    simp only [combine,p,A,aData,pData,rad,W_eval,W_rate,head,head₁,H,Matrix.cons_val,
      Fin.reduceFinMk,ev_cons hx 6,ev_cons hx 5,
      ev_cons hx 4,ev_cons hx 3,ev_cons hx 2,ev_cons hx 1,ev_cons hx 0,ev_last,ev_nil] <;>
    push_cast <;> ring

end
end SmalePugh.Proof.PF
end
