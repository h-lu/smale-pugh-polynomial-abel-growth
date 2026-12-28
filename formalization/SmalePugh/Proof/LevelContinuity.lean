module

public import SmalePugh.Proof.EvaluationLimit
public import SmalePugh.Proof.RegularBand
import Mathlib.Tactic.Linarith

/-!
# Continuity of the sampled response under bounded-degree perturbations
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Scales
open SmalePugh.Support
@[expose] public section


open Polynomial Real Support.Moments

variable {α : Type} {l : Filter α} {n k M : ℕ} {z : ℝ}
  {A : α → Polynomial ℝ} {H : Polynomial ℝ} {v : α → ℝ} {t : ℝ}

theorem integral_limit {F : α → ℝ → ℝ} {f : ℝ → ℝ}
    (hF : ∀ i, Continuous (F i)) (hf : Continuous f)
    (h : ∀ t ∈ seg, Tendsto (fun p : α × ℝ => F p.1 p.2)
      (l ×ˢ 𝓝 t) (𝓝 (f t))) :
    Tendsto (fun i => ∫ t in (0:ℝ)..1, F i t) l (𝓝 (∫ t in (0:ℝ)..1, f t)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have he : ∀ᶠ i in l, ∀ t ∈ seg, ‖F i t - f t‖ ≤ ε/2 := by
    apply filter_uniform isCompact_Icc
    intro t ht
    have hu := ((h t ht).sub ((hf.tendsto t).comp tendsto_snd)).norm
    rw [sub_self,norm_zero] at hu
    exact hu.eventually (ge_mem_nhds (half_pos hε))
  filter_upwards [he] with i hi
  rw [dist_eq_norm,← intervalIntegral.integral_sub
    ((hF i).intervalIntegrable _ _) (hf.intervalIntegrable _ _)]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ε/2) ?_).trans_lt
    (by simpa using half_lt_self hε)
  intro t ht
  apply hi
  simpa only [uIcc_of_le zero_le_one] using uIoc_subset_uIcc ht

theorem vec_limit {x : α → Vec n} {y : Vec n}
    (hx : Tendsto x l (𝓝 y)) (hv : Tendsto v l (𝓝 t)) :
    Tendsto (fun i => (poly (x i)).eval (v i)) l (𝓝 ((poly y).eval t)) := by
  simp only [poly,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X]
  exact tendsto_finsetSum _ fun j _ => (tendsto_pi_nhds.mp hx j).mul (hv.pow _)

theorem frame_limit {x : α → Vec n} {y : Vec n}
    (hx : Tendsto x l (𝓝 y)) (hv : Tendsto v l (𝓝 t)) :
    Tendsto (fun i => (frame n (x i)).eval (v i)) l (𝓝 ((frame n y).eval t)) := by
  simp only [frame_value,eval_mul,eval_X,eval_sub,eval_one]
  exact (hv.mul (hv.const_sub 1)).mul (vec_limit hx hv)

@[fun_prop] theorem density_cont (H U : Polynomial ℝ) : Continuous (density H U) := by
  unfold density; fun_prop

theorem resp_cont (H U : Polynomial ℝ) (hz : 0 < z) :
    Continuous (fun t => density H U t / √(z+H.eval t ^ 2)) :=
  (density_cont _ _).div (by fun_prop) (fun _ => (sqrt_pos.mpr (by positivity)).ne')

def sampleMap (H : Polynomial ℝ) {z : ℝ} (hz : 0 < z) :
    Polynomial ℝ →ₗ[ℝ] ℝ where
  toFun U := response H U z
  map_add' U V := by
    unfold response
    rw [← intervalIntegral.integral_add ((resp_cont H U hz).intervalIntegrable _ _)
      ((resp_cont H V hz).intervalIntegrable _ _)]
    exact intervalIntegral.integral_congr fun t _ => by simp [density,mul_add,add_div]
  map_smul' a U := by
    simp only [response,RingHom.id_apply,smul_eq_mul,← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun t _ => by simp [density,eval_smul]; ring

theorem response_limit (hH : PolyLimit l A H M) {x : α → Space n} {y : Space n}
    (hx : Tendsto x l (𝓝 y)) (k : ℕ) (hz : 0 < z) :
    Tendsto (fun i => response (A i) (direction (A i) k n (x i)) z) l
      (𝓝 (response H (direction H k n y) z)) := by
  apply integral_limit (fun i => resp_cont _ _ hz) (resp_cont _ _ hz)
  intro t _
  simp only [density,dir_value,eval_sub,eval_mul,eval_pow]
  have hh : Tendsto (fun p : α × ℝ => (A p.1).eval p.2) (l ×ˢ 𝓝 t) (𝓝 (H.eval t)) :=
    (hH.comp tendsto_fst).along tendsto_snd
  have ht : Tendsto (fun p : α × ℝ => x p.1) (l ×ˢ 𝓝 t) (𝓝 y) := hx.comp tendsto_fst
  have hu := ((hh.pow k).mul (frame_limit ht.fst_nhds tendsto_snd)).sub
    (frame_limit ht.snd_nhds tendsto_snd)
  exact ((((hH.derivative.comp tendsto_fst).along tendsto_snd).mul (hh.pow 3)).mul hu).div
    (((hh.pow 2).const_add z).sqrt) (sqrt_pos.mpr (by positivity)).ne'

end
end SmalePugh.Proof.Scales
end
