module

public import SmalePugh.Proof.WordGerms
import Mathlib.Tactic.Linarith
public import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# Analytic substitution and the action on leading coefficients
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Fusion
open SmalePugh.Support.Growth
@[expose] public section


variable {z : ℝ} {p q : ℕ} {F G A B X Y : GermFn} {f g : ℝ → ℝ}

def translate (F : GermFn) (t : (ℝ × ℝ) × ℝ) := F (t.1.1,t.1.2+t.2)
def quotient (F A B : GermFn) (w : ℝ × ℝ) :=
  Secant.diff (translate F) ((w.1,B w),A w-B w)

theorem quotient_eq (F A B : GermFn) (w : ℝ × ℝ) :
    act A F w - act B F w = (A w - B w) * quotient F A B w := by
  have he := Secant.diff_spec (translate F) ((w.1,B w),A w-B w)
  simpa only [quotient,act,smul_eq_mul,translate,add_sub_cancel,add_zero] using! he.symm

theorem quotient_analytic (h : AnalyticAt ℝ F (0,z)) (a : Motion z A) (b : Motion z B) :
    AnalyticAt ℝ (quotient F A B) (0,z) := by
  have ht : AnalyticAt ℝ (translate F) ((0,z),0) := by
    have hx : AnalyticAt ℝ F (0,z+0) := by rwa [add_zero]
    exact hx.comp (f := fun t : (ℝ × ℝ) × ℝ => (t.1.1,t.1.2+t.2))
      ((analyticAt_fst.comp analyticAt_fst).prod
        ((analyticAt_snd.comp analyticAt_fst).add analyticAt_snd))
  have hu : AnalyticAt ℝ (Secant.diff (translate F)) (((0:ℝ),B (0,z)),A (0,z)-B (0,z)) := by
    rw [a.base,b.base,sub_self]
    exact Secant.analytic_diff_zero ht
  exact hu.comp (f := fun w : ℝ × ℝ => ((w.1,B w),A w-B w))
    ((analyticAt_fst.prod b.1).prod (a.1.sub b.1))

theorem quotient_atZero (F : GermFn) (a : Motion z A) (b : Motion z B) :
    atZero (quotient F A B) =ᶠ[𝓝 z] deriv (atZero F) := by
  filter_upwards [a.2,b.2] with x hx hy
  change A (0,x) = x at hx
  change B (0,x) = x at hy
  change Secant.diff (translate F) ((0,B (0,x)),A (0,x)-B (0,x)) = _
  rw [hx,hy,sub_self,Secant.diff,dslope_same]
  change deriv (fun s => atZero F (x+s)) 0 = _
  rw [deriv_comp_const_add,add_zero]

theorem Head.subst (h : Head z p f (A-B)) (a : Motion z A) (b : Motion z B)
    (k : Head z q g F) : Head z (p+q) (f * deriv g) (act A F - act B F) := by
  obtain ⟨D,hD,he,hd⟩ := h
  obtain ⟨H,hH,ke,kd⟩ := k
  refine ⟨D * quotient H A B,hD.mul (quotient_analytic hH a b),
    he.mul ((quotient_atZero H a b).trans ke.deriv),?_⟩
  filter_upwards [hd,a.shift.eventually kd,b.shift.eventually kd] with w hw ha hb
  change act A F w - act B F w = _
  change act A F w = w.1^q * act A H w at ha
  change act B F w = w.1^q * act B H w at hb
  change A w - B w = _ at hw
  rw [ha,hb,← mul_sub,quotient_eq,hw,Pi.mul_apply,pow_add]
  ring

theorem Head.follow (h : Head z p f (A-B)) (a : Motion z A) (b : Motion z B)
    (k : Motion z X) : Head z p f (act A X - act B X) := by
  have hd : Head z 0 id X := ⟨X,k.1,k.2,Eventually.of_forall fun w => by simp⟩
  simpa only [add_zero,deriv_id',show (fun _ : ℝ => (1:ℝ)) = 1 from rfl,mul_one] using h.subst a b hd

theorem Head.concat (h : Head z p f (A-B)) (a : Motion z A) (b : Motion z B)
    (x : Motion z X) (k : Head z p g (X-Y)) :
    Head z p (f+g) (act A X - act B Y) := by
  have ht : Head z p g (act B X - act B Y) := k.post b
  simpa only [sub_add_sub_cancel] using (h.follow a b x).add ht

end
end SmalePugh.Proof.Fusion
end
