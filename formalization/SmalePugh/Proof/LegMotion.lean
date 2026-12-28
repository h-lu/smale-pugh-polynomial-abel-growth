module

public import SmalePugh.Proof.Strip
import Mathlib.Tactic.FieldSimp

/-!
# Height equation on the moving cuts

On the outer leg both components are scaled by e. On the active leg
the time component is retained without division by V.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Compress
open Support Support.Flow Support.Lens Support.Compression Support.Planar
@[expose] public section

def branchU (σ : ℝ) (o : Bool) (x : ℝ) := 1+σ*root o (σ*x)
def scale (o : Bool) (e : ℝ) := if o then e else 1

variable {o : Bool} {σ t e h δ s : ℝ}

theorem scale_pos (o : Bool) (he : 0 < e) : 0 < scale o e := by
  unfold scale; split <;> positivity

theorem branchU_near (hσ : σ ∈ signs) (hh : Good o (σ*h)) :
    |branchU σ o h - centerU σ o| < 1/4 := (in_window hσ).mpr hh.1

theorem branchU_F (hσ : σ ∈ signs) (hh : Good o (σ*h)) : F (branchU σ o h) = h := by
  rw [branchU,F_cubic hσ,hh.2,sign_twice hσ]

theorem branchU_deriv (hσ : σ ∈ signs) (hh : Good o (σ*h)) :
    HasDerivAt (branchU σ o) (slope (root o (σ*h)))⁻¹ h := by
  have hi := (hh.derivative.comp h ((hasDerivAt_id' h).const_mul σ)).const_mul σ
  convert hi.const_add 1 using 1
  · rfl
  rw [mul_one,mul_left_comm σ,sign_sq hσ,mul_one]

theorem branchU_smooth (hh : Good o (σ*h)) : ContDiffAt ℝ 1 (branchU σ o) h :=
  contDiffAt_const.add (contDiffAt_const.mul
    (hh.smooth.comp h (f := fun x => σ*x) (contDiffAt_const.mul contDiffAt_id)))

theorem branchU_limit (σ : ℝ) (o : Bool) :
    Tendsto (branchU σ o) (𝓝 0) (𝓝 (centerU σ o)) := by
  have hc := branchU_smooth (σ := σ) (h := 0) (o := o) (by rw [mul_zero]; exact good_zero o)
  simpa only [branchU,mul_zero,root_zero,centerU_eq] using hc.continuousAt.tendsto

namespace Design
variable (D : Design)

def legV (σ : ℝ) (o : Bool) (e t h : ℝ) :=
  let r := root o (σ*(e*h))
  D.G t * (if o then σ*r else h/(1-r^2))

def legX (σ : ℝ) (o : Bool) (e t h : ℝ) :=
  let u := branchU σ o (e*h)
  D.B e t u*D.legV σ o e t h - scale o e * Lens.ev D.Q (D.place t u)

def legY (σ : ℝ) (o : Bool) (e t h : ℝ) :=
  let u := branchU σ o (e*h)
  D.W t u*D.legV σ o e t h - scale o e * Lens.ev D.A (D.place t u)

def motion (σ : ℝ) (o : Bool) (e δ s h : ℝ) :=
  let t := time o δ s
  let u := branchU σ o (e*h)
  slope (root o (σ*(e*h))) / D.G t *
    (rate o δ s * D.legY σ o e t h -
      kick o δ s / e * dk t * D.C t u * D.legV σ o e t h) / D.legX σ o e t h

def Safe (σ : ℝ) (o : Bool) (e δ s h : ℝ) : Prop :=
  Good o (σ*(e*h)) ∧ 0 < turnSign o * (σ * D.legX σ o e (time o δ s) h)

theorem legV_eq (hσ : σ ∈ signs) (he : 0 < e) (hh : Good o (σ*(e*h))) (t : ℝ) :
    D.legV σ o e t h = scale o e*D.V e t (branchU σ o (e*h)) := by
  let r := root o (σ*(e*h))
  have hr : r*(1-r^2) = σ*(e*h) := hh.2
  rw [legV,scale,V,branchU,add_sub_cancel_left]
  cases o
  · have hn : 1-r^2 ≠ 0 := by
      have hw : -(1/4) < r ∧ r < 1/4 := window_bounds hh.1
      nlinarith [hw.1,hw.2]
    change D.G t * (h/(1-r^2)) = 1*(D.G t * (σ*r)/e)
    field_simp
    have hp := congrArg (σ*·) hr
    rw [sign_twice hσ] at hp
    linear_combination -D.G t*hp
  · simp only [ite_true,mul_div_cancel₀ _ he.ne']

theorem legX_eq (hσ : σ ∈ signs) (he : 0 < e) (hh : Good o (σ*(e*h))) (t : ℝ) :
    D.legX σ o e t h = scale o e*D.X e t (branchU σ o (e*h)) := by
  simp only [legX,X,D.legV_eq hσ he hh]
  ring

theorem legY_eq (hσ : σ ∈ signs) (he : 0 < e) (hh : Good o (σ*(e*h))) (t : ℝ) :
    D.legY σ o e t h = scale o e*D.Y e t (branchU σ o (e*h)) := by
  simp only [legY,Y,D.legV_eq hσ he hh]
  ring

theorem X_signed (hσ : σ ∈ signs) (he : 0 < e) (hs : D.Safe σ o e δ s h) :
    0 < turnSign o * (σ * D.X e (time o δ s) (branchU σ o (e*h))) := by
  have h := hs.2
  rw [D.legX_eq hσ he hs.1,mul_left_comm σ,mul_left_comm (turnSign o)] at h
  exact pos_of_mul_pos_right h (scale_pos o he).le

theorem motion_eq (hη : 0 < D.η) (hσ : σ ∈ signs) (he : 0 < e) (hδ : Small δ)
    (hs : D.Safe σ o e δ s h) :
    let t := time o δ s
    let u := branchU σ o (e*h)
    (slope (root o (σ*(e*h))))⁻¹ * (e*D.motion σ o e δ s h) =
      rate o δ s / D.X e t u * D.U e δ t u := by
  have ht := time_inside hδ o s
  have hk := (Lens.k_pos ht).ne'
  have hg := (D.G_pos hη ht.1.le).ne'
  have hc := (scale_pos o he).ne'
  have hm := slope_ne hs.1.1
  simp only [motion,D.legV_eq hσ he hs.1,D.legY_eq hσ he hs.1,D.legX_eq hσ he hs.1,U,kick]
  generalize slope (root o (σ*(e*h))) = R at hm ⊢
  field_simp
  ring

end Design
end
end SmalePugh.Proof.Compress
end
