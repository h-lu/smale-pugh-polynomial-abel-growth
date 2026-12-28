module

public import SmalePugh.Proof.StrictTest
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith

/-!
# Change of variable through a quartic branch by a continuous primitive
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Radical
open SmalePugh.Support SmalePugh.Support.Cubic
@[expose] public section

open Polynomial Cub

def coord (t : ℝ) := 11*t-1
def time (x : ℝ) := (x+1)/11

@[simp] theorem time_coord (t : ℝ) : time (coord t) = t := by unfold time coord; ring
@[simp] theorem coord_time (x : ℝ) : coord (time x) = x := by unfold time coord; ring

theorem level_L (x : ℝ) : 1331*77*L.eval (time x) = G x+7*Y x := by
  obtain ⟨h,e⟩ := level (time x)
  rw [show 11*time x-1 = x by exact coord_time _] at h e
  linear_combination -e - 7*h

theorem level_interior {p q l r : ℝ} (d : Branch p q l r)
    (he : Y p = l ∧ Y q = r ∨ Y p = r ∧ Y q = l)
    {x : ℝ} (hx : x ∈ Ioo p q) : Y x ∈ Ioo l r := by
  have hm := Ioo_subset_Icc_self hx
  have ha : Y p ≠ Y x := fun e =>
    hx.1.ne (d.inj (left_mem_Icc.mpr (hx.1.trans hx.2).le) hm e)
  have hb : Y q ≠ Y x := fun e =>
    hx.2.ne' (d.inj (right_mem_Icc.mpr (hx.1.trans hx.2).le) hm e)
  have hd := d.range hm
  rcases he with ⟨hp,hq⟩|⟨hp,hq⟩ <;> rw [hp] at ha <;> rw [hq] at hb
  · exact ⟨hd.1.lt_of_ne ha,hd.2.lt_of_ne hb.symm⟩
  · exact ⟨hd.1.lt_of_ne hb,hd.2.lt_of_ne ha.symm⟩

namespace Scale
variable {h : Hills} (s : Scale h) (k : Test)

def height (t : ℝ) := s.rad (Y (coord t))

def pulled (X : ℝ → ℝ) (z : ℝ) :=
  L.eval (time (X (s.levelAt z))) * k.R z

def field (t : ℝ) := L.derivative.eval t * k.T (s.height t)
def boundary (x : ℝ) := L.eval (time x) * k.T (s.rad (Y x))

theorem height_cont : Continuous s.height := s.cont.comp (contY.comp (by unfold coord; fun_prop))
theorem pulled_cont {X : ℝ → ℝ} (hc : Continuous X) : Continuous (s.pulled k X) := by
  have := s.level_cont
  have := k.contR
  unfold pulled time; fun_prop

theorem field_cont : Continuous (s.field k) := by
  have := s.height_cont
  have := k.contT
  unfold field; fun_prop

theorem dheight {t : ℝ} (ht : Y (coord t) ∈ Ioo 0 (Y h.l)) :
    DifferentiableAt ℝ s.height t := by
  have he : DifferentiableAt ℝ (fun v => s.a+s.b*Y (coord v)) t := by
    unfold Y coord; fun_prop
  exact (HasDerivAt.sqrt he.hasDerivAt (s.pos ht).ne').differentiableAt

theorem branch {p q l r : ℝ} (d : Branch p q l r) (hp : p ≤ q)
    (hl : 0 ≤ l) (hr : r ≤ Y h.l) (he : Y p = l ∧ Y q = r ∨ Y p = r ∧ Y q = l) :
    (∫ t in time p..time q, s.field k t) =
      s.boundary k q - s.boundary k p -
      ∫ z in s.rad (Y p)..s.rad (Y q), s.pulled k d.inv z := by
  let J := accum (s.pulled k d.inv)
  let F := fun t => L.eval t * k.T (s.height t) - J (s.height t)
  have hc := s.pulled_cont k d.cont
  have hJ : Continuous J := continuous_accum hc
  have hh := s.height_cont
  have hf : Continuous F := L.continuous.mul (k.contT.comp hh) |>.sub (hJ.comp hh)
  have hd (t : ℝ) (ht : t ∈ Ioo (time p) (time q)) :
      HasDerivAt F (s.field k t) t := by
    have hx : coord t ∈ Ioo p q := by
      unfold coord; unfold time at ht
      constructor <;> linarith [ht.1,ht.2]
    have hv : Y (coord t) ∈ Ioo 0 (Y h.l) :=
      Ioo_subset_Ioo hl hr (level_interior d he hx)
    have hd := (s.dheight hv).hasDerivAt
    have hu : s.pulled k d.inv (s.height t) = L.eval t * k.R (s.height t) := by
      simp only [pulled,height,s.back (Ioo_subset_Icc_self hv),d.recover (Ioo_subset_Icc_self hx),
        time_coord]
    refine (((L.hasDerivAt t).fun_mul ((k.derivative _).comp t hd)).fun_sub
      ((d_accum hc _).comp t hd)).congr_deriv ?_
    rw [hu]
    simp only [Function.comp_apply,field]
    ring
  have hab : time p ≤ time q := by unfold time; linarith
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hf.continuousOn hd
    ((s.field_cont k).intervalIntegrable _ _)]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => d_accum hc t)
    (hc.intervalIntegrable _ _)]
  simp only [F,J,height,coord_time,boundary]
  ring

end Scale

end
end SmalePugh.Proof.Radical
end
