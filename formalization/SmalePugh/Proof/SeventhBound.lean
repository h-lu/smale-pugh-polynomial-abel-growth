module

public import SmalePugh.Proof.WeightData
public import SmalePugh.Proof.JointBound
import Mathlib.Tactic.Linarith

/-!
# Uniform order seven at every nonzero real root in a fixed disc
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Weight
open SmalePugh.Support SmalePugh.Support.Cubic
@[expose] public section

open Cub Inverse Polynomial
open scoped ContDiff


theorem no_eighth {a : ℕ → Adapt} {r : ℕ → ℝ} {q σ : ℝ}
    (ha : ExtremeSeq a q σ) (hr : Tendsto r atTop (𝓝 0)) (hne : ∀ i, r i ≠ 0)
    (ho : ∀ᶠ n in atTop, 8 ≤ analyticOrderAt (D (a n).pair) (r n)) : False := by
  obtain ⟨f,hf⟩ := local_inverse ha.ne ha.sign
  let u (n : ℕ) := raw (a n) (r n)
  have hn (n : ℕ) : u n 7 ≠ 0 := hne n
  obtain ⟨hd,t,ht,s,hs,hs'⟩ := divide_limit (raw_limit ha hr) hn
  let y (n : ℕ) : Parameters := (a (s n) 0,size (u (s n)),trim (divideTuple (u (s n))))
  let z (n : ℕ) := divideTuple (u (s n)) 7
  have hy : Tendsto y atTop (𝓝 (q,0,trim t)) :=
    ((tendsto_pi_nhds.mp ha.limit 0).comp hs.tendsto_atTop).prodMk_nhds
      ((hd.comp hs.tendsto_atTop).prodMk_nhds ((trim_continuous.tendsto _).comp hs'))
  have hz : Tendsto z atTop (𝓝 (t 7)) := tendsto_pi_nhds.mp hs' 7
  have hlim : 8 ≤ analyticOrderAt (expand f (q,0,trim t)) (t 7) := by
    apply order_limit (j := 8) (expand_family ha.ne hf (trim t) (t 7)) hy
      (Complex.continuous_ofReal.continuousAt.tendsto.comp hz)
    filter_upwards [(hy.prodMk_nhds hz).eventually (scaled_real ha.ne hf (trim t) (t 7)),
      hs.tendsto_atTop.eventually (can_recover hf ha),hs.tendsto_atTop.eventually ho]
      with n hv hm he
    have hp := size_pos (hn (s n))
    obtain ⟨hw,hw',hw''⟩ := recovery (t := divideTuple (u (s n))) (z := r (s n)) hm.1
      hm.2.1 hp hm.2.2 (fun _ => rfl)
    have ht' : analyticOrderAt (D (coords f (y n)).pair) ((y n).2.1*z n) =
        analyticOrderAt (expand f (y n)) (z n) := hv.2 hp.ne' hw''
    change 8 ≤ analyticOrderAt (expand f (y n)) (z n)
    rw [← ht',show coords f (y n) = a (s n) from hw,show (y n).2.1*z n = r (s n) from hw']
    exact he
  rw [expand_zero hf ha.sign] at hlim
  obtain ⟨h₁,h₂⟩ := eighth ha.ne ha.sign hlim
  rw [trim_zero h₂ h₁,norm_zero] at ht
  exact zero_ne_one ht

theorem seventh_bound :
    ∀ᶠ ρ in 𝓝[>] (0:ℝ), ∀ p, NormalizedNoncenter p → ∀ z ∈ realZeros p,
      z ≠ 0 → |z| ≤ ρ → analyticOrderAt (D p) z ≤ 7 := by
  by_contra h
  obtain ⟨s,hs,hbad⟩ := frequently_iff_seq_forall.mp (not_eventually.mp h)
  push Not at hbad
  choose p hp r hm hn hl ho using hbad
  have ht : Tendsto r atTop (𝓝 0) :=
    squeeze_zero_norm (by simpa only [Real.norm_eq_abs] using hl)
      (tendsto_nhds_of_tendsto_nhdsWithin hs)
  have h₈ (n : ℕ) : 8 ≤ analyticOrderAt (D (p n)) (r n) := by
    exact (ENat.add_one_le_iff (by decide : (7:ENat) ≠ ⊤)).mpr (ho n)
  have hsh : Shrinking p 7 := by
    refine ⟨s,hs,?_⟩
    filter_upwards [hs.eventually common_disc] with i hi
    refine ⟨(hi _ (hp i)).1,((ho i).le.trans ?_)⟩
    rw [← order_real (hm i).1]
    apply order_le_zeros
    simpa [disc,Metric.mem_closedBall] using hl i
  obtain ⟨l,u,x,_,_,_,h₁,h₂,h₃,_⟩ := commonRadius.2 p hp hsh
  obtain ⟨he,q,σ,ha⟩ := extreme_seq h₃ (fun i => (h₂ i).1) (fun i => (h₂ i).2.2)
  refine no_eighth ha (ht.comp h₁.tendsto_atTop) (fun i => hn _) ?_
  filter_upwards [he] with i hi
  simpa only [Function.comp_apply,hi,(h₂ i).2.1] using h₈ (l i)

end
end SmalePugh.Proof.Weight
end
