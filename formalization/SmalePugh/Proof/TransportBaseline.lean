module

public import SmalePugh.Proof.MatchedPatches
import Mathlib.Tactic.Linarith

/-!
# Cancellation at negative sites in arbitrary space and height scales
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Second
open SmalePugh.Support SmalePugh.Support.Growth
@[expose] public section


open Kinetics Generic Gaps Nodes Polynomial Real

namespace Matched
variable {g : Polynomial ℝ} {n q m : ℕ} {d : Design g n q m} (a : Matched d)

def center (j : Bool) (δ : ℝ) := baseline g q (a.R j) (d.s.x (false,j)) δ

def subtractor (j : Bool) (δ t : ℝ) :=
  let c := d.s.x (false,j)
  let G := (integratedAt g c).eval t
  a.Y δ c + δ^q*a.R j δ * G - δ^(2*q)/2 * G^2

def template (j : Bool) (δ t : ℝ) :=
  a.U δ (d.s.x (false,j)) + a.E j δ t * (2*a.center j δ t + a.E j δ t)

theorem sub_deriv (j : Bool) (δ t : ℝ) :
    HasDerivAt (a.subtractor j δ) (g.eval t * a.center j δ t) t := by
  have hg := from_deriv g (d.s.x (false,j)) t
  convert ((hg.const_mul (δ^q*a.R j δ)).const_add (a.Y δ (d.s.x (false,j)))).sub
    ((hg.pow 2).const_mul (δ^(2*q)/2)) using 1
  · rfl
  simp only [center,baseline]
  ring

theorem sub_eq (j : Bool) (δ t : ℝ) :
    (negative g (a.P δ)).U (δ^(2*q)) (a.subtractor j δ) t = a.template j δ t := by
  simp only [template,subtractor,E,center,a.U_eq,a.down_value,Drive.U,negative,eval_pow,baseline]
  ring

def factor (q : ℕ) (δ r W : ℝ) := r*δ^(2*q)/W

def Bscale (g : Polynomial ℝ) (c : ℝ) (q : ℕ) (δ r W v : ℝ) :=
  2 * factor q δ r W * g.eval (readAt c r v)

variable {α : Type} {l : Filter α} {δ r W : α → ℝ}

theorem move (j : Bool) (hδ : Tendsto δ l pointFilter) (hr : Tendsto r l (𝓝 0))
    (hw : ∀ᶠ i in l, 0 < W i) (ht : Tendsto (fun i => (δ i)^(2*q+2)/W i) l (𝓝 0))
    {u u' : ℝ → ℝ} (hu : u 0 = 0) (hd : ∀ v, HasDerivAt u (u' v) v) :
    let c := d.s.x (false,j)
    Moving l (fun i => (δ i)^(2*q+2)/W i)
      (fun i => rescaled (a.U (δ i)) c (r i) (W i))
      (fun i v => rescaled (a.template j (δ i)) c (r i) (W i) v + u v)
      (fun i v => Bscale g c q (δ i) (r i) (W i) v *
        (a.E j (δ i) (readAt c (r i) v)/W i) - u' v)
      (fun i => Bscale g c q (δ i) (r i) (W i)) := by
  have hh := moving_of_correction (d.s.inside (false,j)) hr hw ht
    (D := fun i => negative g (a.P (δ i))) (h := fun i => (δ i)^(2*q))
    (Y := fun i => a.Y (δ i)) (τ := fun i => (δ i)^(2*q+2))
    (hδ.eventually a.EQ) (f := fun i => a.subtractor j (δ i))
    (f' := fun i t => g.eval t * a.center j (δ i) t)
    (Eventually.of_forall fun i => by simp [subtractor]) (fun i => a.sub_deriv j (δ i))
    (u := fun _ => u) (u' := fun _ => u') (fun _ => hu) (fun _ => hd)
  have he (δ : ℝ) : (negative g (a.P δ)).U (δ^(2*q)) (a.subtractor j δ) = a.template j δ :=
    funext (a.sub_eq j δ)
  simp only [he] at hh
  dsimp only
  convert hh using 1
  · rfl
  · funext i v
    simp only [negative,eval_mul,Bscale,factor,E,center]
    ring
  · funext i v
    simp only [negative,Bscale,factor]
    ring
end Matched

end
end SmalePugh.Proof.Second
end
