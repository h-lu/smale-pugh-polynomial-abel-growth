module

public import SmalePugh.Proof.OvalControls

/-!
# An analytic equation through the limiting path

The four controls are independent variables in a product Banach space.
In particular analyticity in these variables does not require analytic
dependence of the taper on η at the pinched oval.
-/

set_option autoImplicit false
noncomputable section
open Set Real Filter Topology
open scoped ContDiff
namespace SmalePugh.Proof.Oval
open Arc
@[expose] public section

def c : ℝ →L[ℝ] Path := const 0 (2*π)
@[simp] theorem c_apply (r : ℝ) (t : Segment) : c r t = r := const_apply _ _

def scale (q : Control) (x : Path) := 1 + c q.2.1 * x
def correction (q : Control) (x : Path) := 1 - q.2.2.2*x
def longAxis (q : Control) (x : Path) := -root (scale q x)*cosine
def shortAxis (q : Control) (x : Path) := root (scale q x)*sine
def width (q : Control) (x : Path) := q.2.2.1 * root (correction q x)
def argument (q : Control) (x : Path) :=
  c (1/2) + c (3/4)*longAxis q x - c (1/4)*longAxis q x ^ 3
def driver (p : Pair) (q : Control) (x : Path) :=
  let a := width q x
  (shortAxis q x*a + a^2)*a*
    (c (3/8) * (law (poly p.1 (argument q x)) (poly p.2 (argument q x)) x + c q.1))

@[simp] theorem scale_seed (δ : ℝ) (x : Path) : scale (seed δ) x = 1 := by
  simp [scale,seed]
@[simp] theorem correction_seed (δ : ℝ) (x : Path) : correction (seed δ) x = 1 := by
  simp [correction,seed]

theorem seed_driver (p : Pair) (δ : ℝ) (x : Path) :
    driver p (seed δ) x = law (weighted p.1) (weighted p.2) x + c δ * rate := by
  ext t
  have hw : width (seed δ) x t = |sin t| := by
    rw [width,correction_seed,ContinuousMap.mul_apply,root_apply,ContinuousMap.one_apply,
      sqrt_one,mul_one]
    simp only [seed,taper_apply,zero_add,sqrt_sq_eq_abs]
  have hx : argument (seed δ) x t = phi (-cos t) := by
    simp [argument,longAxis,cosine,phi]
  have hz : shortAxis (seed δ) x t = sin t := by simp [shortAxis,sine]
  simp only [driver,law,ContinuousMap.add_apply,ContinuousMap.mul_apply,ContinuousMap.pow_apply,
    hz,hw,hx,c_apply,poly_apply]
  change (sin t*|sin t| + |sin t|^2)*|sin t| * ((3/8)*(_ + _)) =
    (weight t * p.1.eval (phi (-cos t))*x t^3 + weight t * p.2.eval (phi (-cos t))*x t^2) +
    δ*weight t
  rw [show (seed δ).1 = δ from rfl]
  unfold weight
  ring

@[simp] theorem zero_driver (p : Pair) :
    driver p (seed 0) = law (weighted p.1) (weighted p.2) := by
  funext x
  rw [seed_driver,map_zero,zero_mul,add_zero]

theorem actual_driver (p : Pair) {δ η : ℝ} (hη : 0 < η) (x : Path) (t : Segment)
    (hs : 0 < scale (control δ η) x t) (hr : 0 < correction (control δ η) x t) :
    0 < 1+η^2*x t ∧ 0 < k η (X (η^2) t (x t)) ∧
      driver p (control δ η) x t = angular p δ η (η^2) t (x t) := by
  have hs' : 0 < 1+η^2*x t := by simpa [scale,control] using hs
  obtain ⟨hk,he⟩ := actual_factor hη t hs' (by simpa [correction,control] using hr)
  have hw : width (control δ η) x t = A η (η^2) t (x t) := by
    rw [he]
    simp only [width,control,correction,ContinuousMap.mul_apply,root_apply,
      ContinuousMap.sub_apply,ContinuousMap.one_apply]
  have ha : A η (η^2) t (x t) ^ 2 = k η (X (η^2) t (x t)) := sq_sqrt hk.le
  have hx : argument (control δ η) x t = phi (X (η^2) t (x t)) := by
    simp [argument,longAxis,control,scale,cosine,X,radius,phi]
  have hz : shortAxis (control δ η) x t = Z (η^2) t (x t) := by
    simp [shortAxis,control,scale,sine,Z,radius]
  refine ⟨hs',hk,?_⟩
  simp only [driver,law,ContinuousMap.add_apply,ContinuousMap.mul_apply,ContinuousMap.pow_apply,
    hz,hw,hx,c_apply,poly_apply,ha]
  rfl

theorem driver_regular (p : Pair) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : E} {q : E → Control} {x : E → Path} (hq : ContDiffAt ℝ ω q u)
    (hx : ContDiffAt ℝ ω x u) (he : q u = seed 0) :
    ContDiffAt ℝ ω (fun z => driver p (q z) (x z)) u := by
  have hs : ContDiffAt ℝ ω (fun z => scale (q z) (x z)) u :=
    contDiffAt_const.add ((c.contDiff.comp_contDiffAt _ hq.snd.fst).mul hx)
  have hr : ContDiffAt ℝ ω (fun z => correction (q z) (x z)) u :=
    contDiffAt_const.sub (hq.snd.snd.snd.mul hx)
  have hR := root_comp hs (by rw [he,scale_seed])
  have hA : ContDiffAt ℝ ω (fun z => width (q z) (x z)) u :=
    hq.snd.snd.fst.mul (root_comp hr (by rw [he,correction_seed]))
  have hX : ContDiffAt ℝ ω (fun z => longAxis (q z) (x z)) u := hR.neg.mul contDiffAt_const
  have hZ : ContDiffAt ℝ ω (fun z => shortAxis (q z) (x z)) u := hR.mul contDiffAt_const
  have ht : ContDiffAt ℝ ω (fun z => argument (q z) (x z)) u :=
    (contDiffAt_const.add (contDiffAt_const.mul hX)).sub (contDiffAt_const.mul (hX.pow 3))
  have hF := ((poly_comp p.1 ht).mul (hx.pow 3)).add ((poly_comp p.2 ht).mul (hx.pow 2))
  exact (((hZ.mul hA).add (hA.pow 2)).mul hA).mul
    (contDiffAt_const.mul (hF.add (c.contDiff.comp_contDiffAt _ hq.fst)))

end
end SmalePugh.Proof.Oval
end
