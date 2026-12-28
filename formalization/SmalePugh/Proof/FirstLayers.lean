module

public import SmalePugh.Proof.FirstSpeed
import Mathlib.Tactic.Linarith

/-!
# Lower growth on the scaled tails for the prescribed cubic coefficient
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Nodes
open SmalePugh.Support SmalePugh.Support.Growth
@[expose] public section


open Polynomial Kinetics

theorem tail_from_profile {Q : Polynomial ℝ} {r c v : ℝ} {A H : ℝ → ℝ → ℝ}
    (hp : Profile Q) (hr : 0 < r)
    (ha : Tendsto (fun z : ℝ × ℝ => z.1 * A z.1 z.2) (approach c) (𝓝 v))
    (hh : ∀ᶠ z in approach c, r * Q.eval (zoom c z.1 z.2) ≤ H z.1 z.2) :
    TailBound (𝓝[>] 0) id c A H := by
  obtain ⟨a,T,h₁,_,he⟩ := profile_tail hp
  refine ⟨(|v|+1)/(r*a),T,by positivity,?_⟩
  filter_upwards [ha.abs.eventually (gt_mem_nhds (lt_add_one _)),hh] with z hz hu ht
  refine ⟨(mul_nonneg hr.le (hp.2.2 _)).trans hu,?_⟩
  have hb : r*a*(zoom c z.1 z.2)^2 ≤ H z.1 z.2 := by
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left (he _ ht) hr.le).trans hu
  refine (mul_le_mul_of_nonneg_right hz.le (sq_nonneg _)).trans ?_
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_assoc,mul_comm _ (r*a)]
  exact mul_le_mul_of_nonneg_left hb (by positivity)

variable {n q : ℕ} {s : Sites} (p : Data true n q) (f : Bumps s)
  {g : Polynomial ℝ} {y : Bool → ℝ}

theorem Marks.first_across (h : Marks g s y) : Across (firstD g s) :=
  fun i => by simp only [firstD,neg_mul_neg]; exact h.sites i

theorem across_nonzero {D : Tag → ℝ} (hd : Across D) (i : Tag) : D i ≠ 0 := by
  rcases i with ⟨i,_|_⟩
  · exact right_ne_zero_of_mul (hd i).ne
  exact left_ne_zero_of_mul (hd i).ne

theorem active_height (D : Tag → ℝ) (i j : Bool) :
    ∀ᶠ z in approach (s.x (i,j)), (1:ℝ)/2 * (localQ p D (i,j)).eval
      (zoom (s.x (i,j)) z.1 z.2) ≤ (twin p f D i z.1).eval z.2 := by
  have hc := (((anchor s (i,j)).continuous.tendsto _).comp
    (local_time (s.x (i,j)))).pow (2*(q+2))
  rw [anchor_self,one_pow] at hc
  have ht := s.inside (i,j)
  filter_upwards [hc.eventually (lt_mem_nhds (by norm_num : (1:ℝ)/2 < 1)),
    tendsto_fst.eventually (twin_ge p f D i),tendsto_snd.eventually
      (Icc_mem_nhds ht.1 ht.2)] with z hz he hu
  apply le_trans _ ((piece_le p s D i j _ _).trans (he _ hu))
  rw [piece_eval]
  exact mul_le_mul_of_nonneg_right hz.le (localQ_pos p D _ _).le

theorem first_layers (h : Marks g s y) (i : Bool) :
    Layers (𝓝[>] 0) id s (firstD g s) p.Q i (firstSpeed g)
      (fun δ => (twin p f (firstD g s) i δ).eval) := by
  refine ⟨tendsto_id,profiles p,h.first_across,?_,?_,fun j => first_limit _ _,
    ?_,other_quiet p f g i,first_exterior p f g i⟩
  · filter_upwards [twin_nonneg p f (firstD g s) i] with δ hδ
    exact ⟨(continuous_const.mul g.continuous).continuousOn,
      (twin p f (firstD g s) i δ).continuous.continuousOn,hδ⟩
  · rintro ⟨k,j⟩
    by_cases hk : k = i
    · subst k
      have hv : Tendsto (fun z : ℝ × ℝ => z.1 * firstSpeed g z.1 z.2) (approach (s.x (i,j)))
          (𝓝 (firstD g s (i,j))) :=
        ((g.continuous.tendsto _).comp (local_time (s.x (i,j)))).neg.congr'
          ((pos_param _).mono fun z hz => (first_zoom _ hz _).symm)
      exact tail_from_profile (tilt_profile (profiles p j) (across_nonzero h.first_across (i,j)))
        (by norm_num) hv (active_height p f (firstD g s) i j)
    have he : k = !i := by cases i <;> cases k <;> simp_all
    subst k
    exact other_tail p f g i j
  · intro j
    simpa only [localQ,eval_tilt] using twin_local p f (firstD g s) i j

end
end SmalePugh.Proof.Nodes
end
