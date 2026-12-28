module

public import SmalePugh.Proof.RootLevels
import Mathlib.Tactic.Linarith

/-!
# A quintic test polynomial with no positive even powers
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Radical
open SmalePugh.Support SmalePugh.Support.Cubic
@[expose] public section

open Polynomial Cub

structure Test where
  p : ℝ
  q : ℝ
  r : ℝ
  hp : 0 < p
  hq : 0 < q
  hr : 0 < r

namespace Test
variable (t : Test)

def a := t.p+t.q+t.r
def b := t.p*t.q+t.q*t.r+t.r*t.p
def c := t.p*t.q*t.r
def d := t.a*t.b - t.c

def extra (z : ℝ) := t.a*z^2+t.a^2*z+t.d
def R (z : ℝ) := (z-t.p)*(z-t.q)*(z-t.r)*t.extra z

def A := t.a/6
def B := (2*t.a*t.b-t.c-t.a^3)/4
def C₁ := (t.b*t.d-t.a^2*t.c)/2
def D₁ := -(t.c*t.d)
def T (z : ℝ) := t.A*z^6 + t.B*z^4 + t.C₁*z^2 + t.D₁*z

theorem d_pos : 0 < t.d := by
  have := t.hp
  have := t.hq
  have := t.hr
  unfold d a b c
  ring_nf
  positivity

theorem D_ne : t.D₁ ≠ 0 := by
  exact neg_ne_zero.mpr (mul_pos (mul_pos (mul_pos t.hp t.hq) t.hr) t.d_pos).ne'

theorem extra_pos {z : ℝ} (hz : 0 ≤ z) : 0 < t.extra z := by
  have ha : 0 < t.a := add_pos (add_pos t.hp t.hq) t.hr
  exact add_pos_of_nonneg_of_pos (by positivity) t.d_pos

theorem contR : Continuous t.R := by unfold R extra; fun_prop
theorem contT : Continuous t.T := by unfold T; fun_prop

theorem derivative (z : ℝ) : HasDerivAt t.T (t.R z) z := by
  have hz := hasDerivAt_id' z
  refine (((((hz.fun_pow 6).const_mul t.A).fun_add
    ((hz.fun_pow 4).const_mul t.B)).fun_add
      ((hz.fun_pow 2).const_mul t.C₁)).fun_add (hz.const_mul t.D₁)).congr_deriv ?_
  unfold A B C₁ D₁ R extra d a b c
  ring

end Test

variable {h : Hills} {d : Inverses h} (s : Scale h) (m : Nodes d)

def test : Test :=
  ⟨s.rad m.u,s.rad m.v,s.rad m.w,
    s.rad_pos ⟨m.hu,m.huv.trans (m.hvw.trans m.hw)⟩,
    s.rad_pos ⟨m.hu.trans m.huv,m.hvw.trans m.hw⟩,
    s.rad_pos ⟨(m.hu.trans m.huv).trans m.hvw,m.hw⟩⟩

theorem signed_test {y : ℝ} (hy : y ∈ Icc 0 (Y h.l)) :
    0 ≤ s.b * (d.diff y * (test s m).R (s.rad y)) := by
  have hu : m.u ∈ Ioo 0 (Y h.l) := ⟨m.hu,m.huv.trans (m.hvw.trans m.hw)⟩
  have hv : m.v ∈ Ioo 0 (Y h.l) := ⟨m.hu.trans m.huv,m.hvw.trans m.hw⟩
  have hw : m.w ∈ Ioo 0 (Y h.l) := ⟨(m.hu.trans m.huv).trans m.hvw,m.hw⟩
  have hp : 0 ≤ s.rad y := Real.sqrt_nonneg _
  change 0 ≤ s.b * (d.diff y * ((s.rad y-s.rad m.u)*(s.rad y-s.rad m.v)*
    (s.rad y-s.rad m.w)*(test s m).extra (s.rad y)))
  rw [s.rootside hy hu,s.rootside hy hv,s.rootside hy hw]
  have ha := s.rad_pos hu
  have hb := s.rad_pos hv
  have hc := s.rad_pos hw
  have ht := m.sign y hy
  have he := (test s m).extra_pos hp
  calc
    _ ≤ s.b^4 * (d.diff y*(y-m.u)*(y-m.v)*(y-m.w)) * (test s m).extra (s.rad y) /
      ((s.rad y+s.rad m.u)*(s.rad y+s.rad m.v)*(s.rad y+s.rad m.w)) := by positivity
    _ = _ := by rw [div_eq_mul_inv]; simp only [div_eq_mul_inv,mul_inv]; ring

end
end SmalePugh.Proof.Radical
end
