module

public import SmalePugh.Proof.StableCorrections
import Mathlib.Tactic.Linarith

/-!
# Stability on expanding intervals for the square-root correction
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Gaps
open SmalePugh.Support SmalePugh.Support.Growth
@[expose] public section


open Kinetics Real Scalar

theorem root_loose (τ a b : ℝ) : floorRoot τ (a+b) ≤ 1 + |τ| + |a| + |b| := by
  let s := 1 + |τ| + |a| + |b|
  have hh : 1 ≤ s := by unfold s; linarith [abs_nonneg τ,abs_nonneg a,abs_nonneg b]
  apply (sq_le_sq₀ (floor_nonneg _ _) (show 0 ≤ s by linarith)).mp
  rw [floor_sq]
  apply max_le
  · have ha : a+b ≤ s := by unfold s; linarith [le_abs_self a,le_abs_self b,abs_nonneg τ]
    exact ha.trans (by nlinarith)
  exact sq_le_sq.mpr ((show |τ| ≤ s by unfold s; linarith [abs_nonneg a,abs_nonneg b]).trans
    (le_abs_self _))

variable {α : Type} {l : Filter α} {Y V : α → ℝ → ℝ}

theorem local_zero_limit (hd : ∀ a b : ℝ, ∀ᶠ i in l, Derives (Y i) (V i) (Icc a b))
    (hi : ∀ᶠ i in l, Y i 0 = 0)
    (he : ∀ a b : ℝ, ∃ K : ℝ, ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, ∀ t ∈ Icc a b,
      |V i t| ≤ K*|Y i t| + ε) : LocalLimit l Y (fun _ => 0) := by
  intro t
  let a := min (-1) (t-1)
  let b := max 1 (t+1)
  have ht : Icc a b ∈ 𝓝 t := Icc_mem_nhds
    (lt_of_le_of_lt (min_le_right _ _) (by linarith)) (lt_of_lt_of_le (by linarith)
      (le_max_right _ _))
  have h₀ : 0 ∈ Icc a b := ⟨(min_le_left _ _).trans (by norm_num),zero_le_one.trans
    (le_max_left _ _)⟩
  obtain ⟨K,hK⟩ := he a b
  have hh : Tendsto (fun i => Y i 0) l (𝓝 0) := tendsto_const_nhds.congr' (hi.mono
    fun _ h => h.symm)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [tendsto_fst.eventually (small_segment h₀ (hd a b) hh hK ε hε),
    tendsto_snd.eventually (eventually_mem_set.mpr ht)] with z hz hu
  rw [Real.dist_eq,sub_zero]
  exact hz _ hu

/-- All functions use the rescaled time. The correction is taken relative
to a prescribed comparison curve which may itself vary with the scale. -/
structure Moving (l : Filter α) (τ : α → ℝ) (Z J A B : α → ℝ → ℝ) : Prop where
  small : Tendsto τ l (𝓝 0)
  initial : ∀ᶠ i in l, Z i 0 = J i 0
  law : ∀ a b : ℝ, ∀ᶠ i in l, Derives (fun v => Z i v - J i v)
    (fun v => A i v + B i v * floorRoot (τ i) (Z i v)) (Icc a b)

variable {τ : α → ℝ} {Z J A B : α → ℝ → ℝ} {j : ℝ → ℝ} {β : ℝ}

theorem Moving.finish (h : Moving l τ Z J A B) (hj : LocalLimit l J j)
    (he : ∀ a b : ℝ, ∃ K : ℝ, ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, ∀ t ∈ Icc a b,
      |A i t+B i t*floorRoot (τ i) (Z i t)| ≤ K*|Z i t-J i t| + ε) :
    LocalLimit l Z j := by
  have ht := local_zero_limit h.law (h.initial.mono fun _ hi => sub_eq_zero.mpr hi) he
  intro t
  simpa only [zero_add,sub_add_cancel] using (ht t).add (hj t)

theorem Moving.quiet (h : Moving l τ Z J A B) (hj : LocalLimit l J j)
    (ha : LocalLimit l A (fun _ => 0)) (hb : LocalLimit l B (fun _ => 0)) :
    LocalLimit l Z j := by
  apply h.finish hj
  intro a b
  refine ⟨1,fun ε he => ?_⟩
  apply filter_uniform isCompact_Icc
  intro t _
  have hc := (ha t).abs.add ((hb t).abs.mul
    ((((h.small.comp tendsto_fst).abs.const_add 1)).add (hj t).abs))
  rw [abs_zero,zero_mul,zero_add] at hc
  filter_upwards [hc.eventually (gt_mem_nhds he),
    (hb t).abs.eventually (gt_mem_nhds (by norm_num : |(0:ℝ)| < 1))] with z hz hb'
  rcases z with ⟨i,u⟩
  simp only [Function.comp_apply] at hz hb'
  have hr := root_loose (τ i) (J i u) (Z i u-J i u)
  rw [add_sub_cancel] at hr
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_nonneg (floor_nonneg _ _)]
  have hs := mul_le_mul_of_nonneg_left hr (abs_nonneg (B i u))
  linarith [mul_le_mul_of_nonneg_right hb'.le (abs_nonneg (Z i u-J i u))]


theorem Moving.active (h : Moving l τ Z J A B) {Q : ℝ → ℝ} (hc : Continuous Q)
    (hp : ∀ t, 0 < Q t) (hj : LocalLimit l J (fun t => Q t^2))
    (ha : LocalLimit l A (fun t => -(β*Q t))) (hb : LocalLimit l B (fun _ => β)) :
    LocalLimit l Z (fun t => Q t^2) := by
  apply h.finish hj
  intro a b
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((hc.inv₀ fun t => (hp t).ne').continuousOn (s := Icc a b))
  let K := |β| * M+1
  refine ⟨K,fun ε he => ?_⟩
  apply filter_uniform isCompact_Icc
  intro t ht
  have hr := floor_limit (h.small.comp tendsto_fst) (hj t)
  rw [floorRoot,zero_pow (by decide : 2 ≠ 0),max_eq_left (sq_nonneg _),sqrt_sq (hp t).le] at hr
  have hz := ((ha t).add ((hb t).mul hr)).abs
  rw [neg_add_cancel,abs_zero] at hz
  have hq : |β|/(Q t) < K := by
    have hh := hM t ht
    simp only [Pi.inv_apply,Real.norm_eq_abs,abs_inv,abs_of_pos (hp _)] at hh
    rw [div_eq_mul_inv]
    exact (mul_le_mul_of_nonneg_left hh (abs_nonneg _)).trans_lt (lt_add_one _)
  filter_upwards [hz.eventually (gt_mem_nhds he),hr.eventually (lt_mem_nhds (hp t)),
    ((hb t).abs.div hr (hp t).ne').eventually (gt_mem_nhds hq)] with z hz' hr' hb'
  rcases z with ⟨i,u⟩
  change |A i u+B i u*floorRoot (τ i) (J i u)| < ε at hz'
  change 0 < floorRoot (τ i) (J i u) at hr'
  change |B i u|/floorRoot (τ i) (J i u) < K at hb'
  rw [show A i u + B i u * floorRoot (τ i) (Z i u) =
    B i u * (floorRoot (τ i) (Z i u) - floorRoot (τ i) (J i u)) +
      (A i u + B i u * floorRoot (τ i) (J i u)) by ring]
  apply (abs_add_le _ _).trans (add_le_add _ hz'.le)
  rw [abs_mul]
  apply le_trans _ (mul_le_mul_of_nonneg_right hb'.le (abs_nonneg _))
  rw [div_mul_eq_mul_div,le_div_iff₀ hr',mul_assoc]
  exact mul_le_mul_of_nonneg_left (floor_error _ _ _) (abs_nonneg _)


end
end SmalePugh.Proof.Gaps
end
