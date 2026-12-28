module

public import SmalePugh.Proof.TurnBarrier
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Endpoint asymptotics for the logarithmic barriers
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Compress
open Support Support.Flow Support.Lens Support.Compression Support.Planar
@[expose] public section

namespace Turn

def drift (l e : ℝ) := l / Real.log (1/e)
def lift (o : Bool) (l h : ℝ) := Real.log h + pole o*l/2
def level (o : Bool) (l C e h : ℝ) :=
  pot (drift l e) (C*e) (root o (e*h)) - Real.log e

variable {ι : Type} {f : Filter ι} {E H : ι → ℝ} {h : ℝ}

theorem drift_zero (l : ℝ) : Tendsto (drift l) (𝓝[>] 0) (𝓝 0) :=
  tendsto_const_nhds.div_atTop log_limit

theorem drift_log (l : ℝ) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), drift l e * Real.log e = -l := by
  filter_upwards [log_limit.eventually (eventually_gt_atTop 0)] with e he
  have hn := he.ne'
  rw [drift,← neg_neg (Real.log e),← Real.log_inv,← one_div, mul_neg,div_mul_cancel₀ _ hn]

theorem scaled_log (C : ℝ) : Tendsto (fun e : ℝ => C*e*Real.log e) (𝓝[>] 0) (𝓝 0) := by
  have h := tendsto_log_mul_rpow_nhdsGT_zero zero_lt_one
  simp only [Real.rpow_one] at h
  simpa only [mul_zero] using (h.const_mul C).congr (show ∀ x, C*(Real.log x*x)=C*x*Real.log x by intro x; ring)

theorem root_data (o : Bool) (he : Tendsto E f (𝓝[>] 0)) (hh : Tendsto H f (𝓝 h))
    (hp : 0 < h) :
    ∀ᶠ i in f, 0 < E i ∧ 0 < H i ∧ Good o (E i*H i) := by
  have ht := (he.mono_right nhdsWithin_le_nhds).mul hh
  rw [zero_mul] at ht
  exact (he.eventually self_mem_nhdsWithin).and
    ((hh.eventually (lt_mem_nhds hp)).and (ht.eventually (good_near o)))

theorem root_tendsto (o : Bool) (he : Tendsto E f (𝓝[>] 0)) (hh : Tendsto H f (𝓝 h)) :
    Tendsto (fun i => root o (E i*H i)) f (𝓝 (pole o)) := by
  have ht := (he.mono_right nhdsWithin_le_nhds).mul hh
  rw [zero_mul] at ht
  exact (root_limit o).comp ht

theorem log_root (o : Bool) (he : Tendsto E f (𝓝[>] 0)) (hh : Tendsto H f (𝓝 h))
    (hp : 0 < h) :
    ∃ b, Tendsto (fun i => Real.log (root o (E i*H i)) - (1-pole o)*Real.log (E i)) f (𝓝 b) := by
  have ht := root_tendsto o he hh
  cases o
  · have hq := ((ht.pow 2).const_sub 1).log (by norm_num [pole])
    refine ⟨_,((hh.log hp.ne').sub hq).congr' ?_⟩
    filter_upwards [root_data false he hh hp] with i hi
    obtain ⟨hei,hhi,hg⟩ := hi
    have hr := hg.inside (mul_pos hei hhi)
    have hne : 1-root false (E i*H i)^2 ≠ 0 :=
      (show 0 < 1-root false (E i*H i)^2 by nlinarith [hr.1,hr.2]).ne'
    have hh' := congrArg Real.log hg.2
    rw [cubic,Real.log_mul hr.1.ne' hne,Real.log_mul hei.ne' hhi.ne'] at hh'
    simp only [pole,Bool.false_eq_true,ite_false,sub_zero,one_mul]
    linarith
  · refine ⟨Real.log 1,?_⟩
    simpa only [pole,ite_true,sub_self,zero_mul,sub_zero] using ht.log (by simp [pole])

theorem level_limit (o : Bool) (l C : ℝ) (he : Tendsto E f (𝓝[>] 0))
    (hh : Tendsto H f (𝓝 h)) (hp : 0 < h) :
    Tendsto (fun i => level o l C (E i) (H i)) f (𝓝 (lift o l h)) := by
  have hd := (drift_zero l).comp he
  have hc := (he.mono_right nhdsWithin_le_nhds).const_mul C
  rw [mul_zero] at hc
  have hl := ((root_tendsto o he hh).const_add 1).log (by cases o <;> norm_num [pole])
  obtain ⟨b,hb⟩ := log_root o he hh hp
  have hk := (scaled_log C).comp he
  have hu := (((((hd.add hc).div_const 2).const_sub 1).mul (hh.log hp.ne')).add
    (hd.mul hl)).add (((hd.add (hc.const_mul 3)).div_const 2).mul hb)
  have hv := (hu.add ((hk.const_mul (1-3*pole o/2)))).add_const (pole o*l/2)
  simp only [zero_mul,mul_zero,add_zero,zero_div,sub_zero,one_mul] at hv
  apply hv.congr'
  filter_upwards [root_data o he hh hp,he.eventually (drift_log l)] with i hi hlog
  obtain ⟨hei,hhi,hg⟩ := hi
  simp only [Function.comp_apply,level,pot,hg.2,Real.log_mul hei.ne' hhi.ne']
  linear_combination (pole o/2) * hlog

end Turn

end
end SmalePugh.Proof.Compress
end
