module

public import SmalePugh.Proof.AdaptMoments
import Mathlib.Tactic.Linarith

/-!
# Continuity and coefficient extraction for the divided inverse
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Cub
open SmalePugh.Support SmalePugh.Support.Cubic
@[expose] public section

open Polynomial

open Inverse

theorem tay_congr {f g : ℂ → ℂ} {z : ℂ} (hg : f =ᶠ[𝓝 z] g) (j : ℕ) :
    tay f z j = tay g z j := by
  rw [tay,tay,hg.iteratedDeriv_eq j]

theorem tay_mul {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z) (c : ℂ) (j : ℕ) :
    tay (fun w => c * f w) z j = c * tay f z j := by
  rw [tay,tay,iteratedDeriv_const_mul c hf.contDiffAt,mul_div_assoc]

theorem K_continuous (j : ℕ) : Continuous (fun x => K x j) :=
  continuous_iff_continuousAt.mpr fun x => ((I₂_family x).taylor (j-2)).continuousAt

theorem K_ident {x : Chart} {p : Pair}
    (he : I p =ᶠ[𝓝 0] fun z => (x 2:ℂ)*x.beta*I₂ x z) (j : ℕ) (hj : 2 ≤ j) :
    (jet p j 1 : ℂ) = x 2*x.beta*K x j := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' hj
  rw [← tay_I,tay_congr he,tay_mul (I₂_family x).slice,K,Nat.add_sub_cancel]

theorem K_spec (x : Chart) (hx : x 0^2+x 1^2 = 1)
    (hα : x 6 = 0) (ha : x 7 = 0) (hb : x 8 = 0) (j : ℕ) (hj : 2 ≤ j) :
    (jet x.data j 1 : ℂ) = x 2*x.beta*K x j :=
  K_ident (transverse_I x hx hα ha hb) j hj

def frame (u n q w g h : ℝ) : Chart := ![u,n,q,w,g,h,0,0,0]

theorem K_frame (x : Chart) (j : ℕ) :
    K x j = K (frame (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) j := rfl

def frameP (u q w g : ℝ) : Polynomial ℝ := C u*primitive q w 0 + C g*L

theorem ends_frame (u q w g : ℝ) : Moments.ends (-1) (frameP u q w g) := by
  simp [Moments.ends,frameP,(primitive_ends q w 0).1,(primitive_ends q w 0).2,ml_end.1,ml_end.2]

theorem frame_eq (u n q w g h : ℝ) :
    slice (frame u n q w g h) q 0 (u*h-n*g) =
      frame u n q w ((u^2+n^2)*g) ((u^2+n^2)*h) := by
  funext i; fin_cases i <;> simp [frame,slice] <;> ring

theorem frame_data (u n q w g h : ℝ) :
    (frame u n q w g h).data = fromPQ (frameP u q w g) (frameP n q w h) 0 0 := by
  obtain ⟨hp,hq⟩ := chart_primitives (frame u n q w g h) rfl
  rw [Chart.data,hp,hq]
  rfl

theorem frame_jet (u n q w g h : ℝ) (j : ℕ) (hj : 2 ≤ j) :
    (jet (fromPQ (frameP u q w ((u^2+n^2)*g)) (frameP n q w ((u^2+n^2)*h)) 0 0) j 1 : ℂ) =
      q*(u*h-n*g : ℝ)*K (frame u n q w g h) j := by
  let x := frame u n q w g h
  rw [← frame_data,← frame_eq]
  refine K_ident (x := x) ?_ j hj
  filter_upwards [(tendsto_const_nhds.prodMk_nhds tendsto_id).eventually (transverse x)] with z hz
  have h6 : x 6 = 0 := rfl
  dsimp only [id] at hz
  rw [h6,Complex.ofReal_zero,zero_mul,zero_add,← mul_assoc] at hz
  exact hz

theorem extend_nonzero {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g)
    (he : ∀ s, s ≠ 0 → f s = g s) (x : ℝ) : f x = g x := by
  by_cases hx : x = 0
  · subst x
    exact tendsto_nhds_unique_of_eventuallyEq (hf.continuousWithinAt (s := {0}ᶜ) (x := 0))
      hg.continuousWithinAt (by filter_upwards [self_mem_nhdsWithin] with y hy; exact he y hy)
  exact he x hx

end
end SmalePugh.Proof.Cub
end
