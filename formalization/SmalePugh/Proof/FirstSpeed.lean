module

public import SmalePugh.Proof.TwinHeights
import Mathlib.Tactic.Linarith

/-!
# The first kernel away from the matching branch and near the opposite sites
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Nodes
open SmalePugh.Support SmalePugh.Support.Growth
@[expose] public section


open Polynomial Kinetics

def firstSpeed (g : Polynomial ℝ) (δ t : ℝ) := -δ⁻¹ * g.eval t

def firstD (g : Polynomial ℝ) (s : Sites) (u : Tag) := -g.eval (s.x u)

variable {n q : ℕ} {s : Sites} (p : Data true n q) (f : Bumps s)
  (g : Polynomial ℝ)

theorem first_zoom {δ : ℝ} (hd : 0 < δ) (t : ℝ) :
    δ * firstSpeed g δ t = -g.eval t := by
  rw [firstSpeed,← mul_assoc,mul_neg,mul_inv_cancel₀ hd.ne',neg_one_mul]

theorem first_limit (c : ℝ) :
    LocalLimit (𝓝[>] 0) (Kinetics.peak id c (firstSpeed g)) (fun _ => -g.eval c) := by
  intro v
  have hh := (g.continuous.tendsto _).comp (read_limit (δ := id)
    (l := 𝓝[>] 0) tendsto_id c v)
  exact hh.neg.congr' ((pos_param v).mono fun _ hz => (first_zoom g hz _).symm)

theorem first_exterior (i : Bool) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (he : ∀ u, t ≠ s.x u) :
    Quiet (𝓝[>] 0) t (firstSpeed g) (fun δ => (twin p f (firstD g s) i δ).eval) := by
  apply quiet_of_scaled (u := fun δ => δ^(q+2)) _ (twin_limit p f _ i t)
    (f.weight_positive (by positivity) i ht he)
  · filter_upwards [self_mem_nhdsWithin] with δ hδ using pow_pos (show 0 < δ from hδ) _
  have hh := ((small_param t).pow (q+1)).mul ((g.continuous.tendsto _).comp (local_time t)).neg
  rw [zero_pow (by omega),zero_mul] at hh
  refine hh.congr' ?_
  filter_upwards [pos_param t] with z hz
  rw [pow_succ _ (q+1),mul_assoc,first_zoom g hz]
  rfl

theorem other_height (i j : Bool) :
    Tendsto (fun z : ℝ × ℝ => z.1^(q+2) *
      (twin p f (firstD g s) i z.1).eval z.2) (approach (s.x (!i,j))) (𝓝 1) := by
  have h := twin_limit p f (firstD g s) i (s.x (!i,j))
  rwa [f.weight_one (by positivity)] at h

theorem other_quiet (i j : Bool) (v : ℝ) :
    Quiet (𝓝[>] 0) v (Kinetics.peak id (s.x (!i,j)) (firstSpeed g))
      (closeUp id (s.x (!i,j)) (fun δ => (twin p f (firstD g s) i δ).eval)) := by
  apply quiet_of_scaled (u := fun δ => δ^(q+2)) _
    ((other_height p f g i j).comp (at_site _ v)) one_pos
  · filter_upwards [self_mem_nhdsWithin] with δ hδ using pow_pos (show 0 < δ from hδ) _
  have hh := ((small_param v).pow (q+2)).mul (first_limit g (s.x (!i,j)) v)
  rwa [zero_pow (by omega),zero_mul] at hh

theorem other_tail (i j : Bool) :
    TailBound (𝓝[>] 0) id (s.x (!i,j)) (firstSpeed g)
      (fun δ => (twin p f (firstD g s) i δ).eval) := by
  let c := s.x (!i,j)
  have hh := (((small_param c).pow q).mul
    ((g.continuous.tendsto c).comp (local_time c)).abs).mul (((local_time c).sub_const c).pow 2)
  rw [sub_self,zero_pow (by decide : 2 ≠ 0),mul_zero] at hh
  refine ⟨1,0,one_pos,?_⟩
  filter_upwards [hh.eventually_lt (other_height p f g i j) zero_lt_one,
    pos_param c] with z hz he _
  have hu : 0 < z.1^(q+2) := by positivity
  change z.1^q * |g.eval z.2| * (z.2-c)^2 <
    z.1^(q+2) * (twin p f (firstD g s) i z.1).eval z.2 at hz
  refine ⟨(pos_of_mul_pos_right ((by positivity : 0 ≤ z.1^q * |g.eval z.2| * (z.2-c)^2).trans_lt hz)
    hu.le).le,?_⟩
  rw [id_eq,first_zoom _ he,abs_neg,one_mul]
  apply le_of_mul_le_mul_left _ hu
  refine le_trans (le_of_eq ?_) hz.le
  unfold zoom c
  rw [pow_add]
  field_simp

end
end SmalePugh.Proof.Nodes
end
