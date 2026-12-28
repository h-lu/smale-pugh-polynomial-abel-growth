module

public import SmalePugh.Proof.OriginOrder
import Mathlib.Tactic.Linarith

/-!
# Algebra of parameter families and preservation of limits on shrinking discs
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof
open SmalePugh.Support SmalePugh.Support.Cubic
@[expose] public section


variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {p : P} {z : ℂ}
    {f g : P → ℂ → ℂ}

namespace HolomorphicFamily

theorem real_mul (h : HolomorphicFamily f p z) {c : P → ℝ} (hc : AnalyticAt ℝ c p) :
    HolomorphicFamily (fun x w => (c x:ℂ)*f x w) p z :=
  (constant (v := fun x => (c x:ℂ)) ((Complex.ofRealCLM.analyticAt (c p)).comp hc) z).mul h

theorem subst (h : HolomorphicFamily f p (g p z)) (hg : HolomorphicFamily g p z) :
    HolomorphicFamily (fun x w => f x (g x w)) p z := by
  have ha : AnalyticAt ℝ (fun y : P × ℂ => (y.1,g y.1 y.2)) (p,z) :=
    analyticAt_fst.prod hg.joint
  refine ⟨h.joint.comp (x := (p,z)) (f := fun y : P × ℂ => (y.1,g y.1 y.2)) ha,?_⟩
  filter_upwards [ha.continuousAt.tendsto.eventually h.2,hg.2] with y hy ht
  exact hy.comp ht

theorem state (p : P) (z : ℂ) : HolomorphicFamily (fun _ : P => id) p z :=
  ⟨analyticAt_snd,Eventually.of_forall fun _ => analyticAt_id⟩

theorem num (p : P) (c z : ℂ) : HolomorphicFamily (fun _ : P => fun _ => c) p z :=
  constant analyticAt_const z

theorem pow (h : HolomorphicFamily f p z) (j : ℕ) :
    HolomorphicFamily (fun x w => f x w ^ j) p z :=
  ⟨h.joint.pow j,h.2.mono fun _ hx => hx.pow j⟩

theorem neg (h : HolomorphicFamily f p z) :
    HolomorphicFamily (fun x w => -f x w) p z := ⟨h.joint.neg,h.2.mono fun _ hx => hx.neg⟩

end HolomorphicFamily

open Metric
theorem limit_congr {R : ℝ} {u v : ℕ → ℂ → ℂ} {F : ℂ → ℂ}
    (hu : LimitOn R u F) (h : ∀ᶠ n in atTop, EqOn (u n) (v n) (ball 0 R))
    {r : ℝ} (hr : 0 < r) (hr' : r < R) : LimitOn r v F := by
  have hsub : disc r ⊆ ball (0:ℂ) R := closedBall_subset_ball hr'
  have ht : disc r ⊆ disc R := closedBall_subset_closedBall hr'.le
  refine ⟨hr,hu.2.1.mono ht,?_,fun ε hε => ?_⟩
  · filter_upwards [hu.2.2.1,h] with n hn he z hz
    exact (hn z (ht hz)).congr (he.eventuallyEq_of_mem (isOpen_ball.mem_nhds (hsub hz)))
  filter_upwards [hu.2.2.2 ε hε,h] with n hn he z hz
  rw [← he (hsub hz)]
  exact hn z (ht hz)

theorem extract_limit {u : ℕ → P} {v : ℕ → ℂ → ℂ}
    (hf : HolomorphicFamily f p 0) (hu : Tendsto u atTop (𝓝 p))
    (he : ∀ᶠ y : P × ℂ in 𝓝 (p,0), ∀ n, y.1 = u n → f y.1 y.2 = v n y.2) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), LimitOn r v (f p) := by
  obtain ⟨s,hs,hf'⟩ := family_limit hf hu
  obtain ⟨t,ht,h⟩ := family_radius he
  have hm := lt_min hs ht
  have ha : ∀ᶠ n in atTop, EqOn (f (u n)) (v n) (ball 0 (min s t)) := by
    filter_upwards [hu.eventually (ball_mem_nhds _ ht)] with n hn w hw
    exact h _ hn _ (ball_subset_closedBall (ball_subset_ball (min_le_right _ _) hw)) n rfl
  filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds hm)] with r hr hr'
  exact limit_congr (hf' _ hm (min_le_left _ _)) ha hr hr'

end
end SmalePugh.Proof
end
