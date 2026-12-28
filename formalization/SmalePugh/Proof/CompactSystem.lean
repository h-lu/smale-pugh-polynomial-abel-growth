module

public import SmalePugh.Proof.BernsteinEval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

/-!
# A polynomial system on the compactified reciprocal interval
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.PF
open SmalePugh.Support
@[expose] public section

open Bern


abbrev Idx := Fin 3
abbrev Vec := Idx → ℝ
abbrev Curves := Idx → ℝ → ℝ

def dot (v w : Vec) := v 0*w 0 + v 1*w 1 + v 2*w 2

def cross (v w : Vec) := v 0*w 1 - w 0*v 1
def det (v w u : Vec) :=
  cross v w * u 2 + (v 1*w 2 - w 1*v 2)*u 0 + (v 2*w 0 - w 2*v 0)*u 1

def pData : Co := [42592, 328752, 853760, 1125696, 868480, 412352, 114688, 14336]
def aData : Idx → Idx → Co :=
  ![![
    [-10648, -89696, -210576, -236512, -147608, -53088, -8848],
    [0, -10208, -53808, -105280, -97040, -42432, -7072],
    [0, 56144, 295944, 579040, 533720, 233376, 38896]],
    ![
    [968, 16480, 45840, 54624, 34936, 12768, 2128],
    [-21296, -151584, -347600, -392384, -248816, -90432, -15072],
    [0, -11792, -13288, 24992, 46728, 24288, 4048]],
    ![
    [5104, 31600, 69784, 76384, 47096, 16800, 2800],
    [1936, 12032, 25792, 26688, 15312, 5184, 864],
    [-31944, -219904, -491872, -534624, -324536, -114528, -19088]]]
def bData : Idx → Co := ![
    [21296, 134864, 333808, 426704, 311840, 137632, 37632, 5376],
    [-1936, 9104, 53552, 93840, 82080, 41504, 12544, 1792],
    [11088, 75952, 204176, 289200, 241120, 123488, 37632, 5376]]

def p (x : ℝ) := ev 7 pData x
def A (x : ℝ) (i j : Idx) := ev 7 (aData i j) x
def b (x : ℝ) (i : Idx) := ev 7 (bData i) x
def p₁ (x : ℝ) := ev 7 (diff 7 pData) x
def A₁ (x : ℝ) (i j : Idx) := ev 7 (diff 7 (aData i j)) x

theorem p_deriv {x : ℝ} (hx : x < 1) : HasDerivAt p (p₁ x) x := ev_deriv hx _ _
theorem A_deriv {x : ℝ} (hx : x < 1) (i j : Idx) :
    HasDerivAt (fun z => A z i j) (A₁ x i j) x := ev_deriv hx _ _

def bound (N : ℤ) (n : ℕ) (a : Co) :=
  let m := times N (binom n)
  ok (minus m a) && ok (plus m a)

theorem bound.abs {x : ℝ} (hx : x ∈ Ico (0:ℝ) 1) {N : ℤ} {n : ℕ} {a : Co}
    (h : bound N n a = true) : |ev n a x| ≤ (N:ℝ) := by
  have hh := ev_abs hx n (Bool.and_eq_true_iff.mp h)
  simpa only [ev_times,ev_binom hx.2,mul_one] using hh

theorem p_lower {x : ℝ} (hx : x ∈ Ico (0:ℝ) 1) : 10000 ≤ p x := by
  have hh : ok (minus pData (times 10000 (binom 7))) = true := by decide +kernel
  have hn := ev_le hx 7 hh
  rw [ev_times,ev_binom hx.2,mul_one] at hn
  norm_num at hn
  exact hn

theorem p₁_bound {x : ℝ} (hx : x ∈ Ico (0:ℝ) 1) : |p₁ x| ≤ 1000000 := by
  have hh : bound 1000000 7 (diff 7 pData) = true := by decide +kernel
  simpa only [p₁,Int.cast_ofNat] using bound.abs hx hh

theorem A₁_bound {x : ℝ} (hx : x ∈ Ico (0:ℝ) 1) (i j : Idx) : |A₁ x i j| ≤ 1000000 := by
  have hh (u v : Idx) : bound 1000000 7 (diff 7 (aData u v)) = true := by
    fin_cases u <;> fin_cases v <;> decide +kernel
  simpa only [A₁,Int.cast_ofNat] using bound.abs hx (hh i j)

end
end SmalePugh.Proof.PF
end
