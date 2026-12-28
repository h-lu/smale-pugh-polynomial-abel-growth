module

public import SmalePugh.Proof.SecondLimits
import Mathlib.Tactic.Linarith

/-!
# Convergence of the negative reference shots before imposing matching
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Second
open SmalePugh.Support SmalePugh.Support.Growth
@[expose] public section


open Kinetics Generic Gaps Nodes Polynomial Real

def negative (g P : Polynomial ℝ) : Drive := ⟨P^2,g*P,g⟩

variable {g H : Polynomial ℝ} {α : Type} {l : Filter α} {P : α → Polynomial ℝ}

theorem negative_varies (g : Polynomial ℝ) (hp : LocalLimit l (fun i => (P i).eval) H.eval) :
    Drive.Varies l (fun i => negative g (P i)) (negative g H) := by
  constructor
  · intro t
    simp only [negative,eval_pow]
    exact (hp t).pow 2
  · intro t
    simp only [negative,eval_mul]
    exact ((g.continuous.tendsto _).comp tendsto_snd).mul (hp t)
  exact fun t => (g.continuous.tendsto _).comp tendsto_snd

namespace Design
variable {g : Polynomial ℝ} {n q m : ℕ} (d : Design g n q m)

def drive (δ : ℝ) (p : Knobs) := negative g (d.P δ p)

def shoot (δ : ℝ) (p : Knobs) (c r : ℝ) := (d.drive δ p).Y δ (δ^(2*q)) (δ^(2*q+2)) c r

def main (δ : ℝ) (p : Knobs) := d.shoot δ p 0 (-d.b.a)

variable {δ r : α → ℝ} {p : α → Knobs} {v : Knobs} {c z : ℝ}

theorem drive_limit (hδ : Tendsto δ l pointFilter) (hp : Tendsto p l (𝓝 v))
    (hr : ∀ j, 0 < d.b.level v j) :
    Drive.Varies l (fun i => d.drive (δ i) (p i)) (negative g (d.b.H v)) :=
  negative_varies _ (P := fun i => d.P (δ i) (p i)) fun _ =>
    d.P_limit ((hδ.mono_right nhdsWithin_le_nhds).comp tendsto_fst)
      (hp.comp tendsto_fst) tendsto_snd hr

theorem shot_at (hδ : Tendsto δ l pointFilter) (hp : Tendsto p l (𝓝 v))
    (hv : ∀ t ∈ unitSeg, 0 ≤ (d.b.H v).eval t) (hl : ∀ j, 0 < d.b.level v j)
    (hc : c ∈ unitSeg) (hr : Tendsto r l (𝓝 (d.b.ideal v c + z))) :
    TendstoUniformlyOn (fun i => d.shoot (δ i) (p i) c (r i)) (fun t => d.b.ideal v t + z)
      l unitSeg := by
  have hh : Tendsto (fun i => δ i^(2*q)/δ i) l (𝓝 0) := by
    simpa only [pow_one] using pow_ratio (hδ.mono_right nhdsWithin_le_nhds)
      (by have := d.p.length; omega : 1 < 2*q)
  have ht : Tendsto (fun i => δ i^(2*q+2)) l pointFilter := by
    exact tendsto_nhdsWithin_iff.mpr ⟨(small_power (by omega : 0 < 2*q+2)).comp hδ,
      (hδ.eventually self_mem_nhdsWithin).mono fun i hi => pow_pos (show 0 < δ i from hi) (2*q+2)⟩
  refine shot_convergence (h := fun i => δ i^(2*q)) hc (d.drive_limit hδ hp hl)
    hδ hh ht hr (v := fun t => 2*(g.eval t*(d.b.H v).eval t)) (fun t _ =>
      ((d.b.ideal_deriv v t).add_const z).hasDerivWithinAt) (by fun_prop) ?_
  intro t htt
  simp only [negative,eval_mul,eval_pow,sqrt_sq (hv _ htt)]
  ring

theorem main_limit (hδ : Tendsto δ l pointFilter) (hp : Tendsto p l (𝓝 0)) :
    TendstoUniformlyOn (fun i => d.main (δ i) (p i)) (d.b.ideal 0) l unitSeg := by
  have hv := d.b.nn_H.self_of_nhds
  have ht := d.shot_at hδ hp hv d.b.level_pos (left_mem_Icc.mpr zero_le_one)
    (r := fun _ => -d.b.a) (z := 0) (by rw [d.b.ideal_start,add_zero]; exact tendsto_const_nhds)
  simpa only [main,add_zero] using ht

theorem fixed_limit {r₀ : ℝ} {e : ℝ} (he : 0 < e) (hp : Tendsto p l (𝓝 v))
    (hl : ∀ j, 0 < d.b.level v j) (hc : c ∈ unitSeg) (hr : Tendsto r l (𝓝 r₀)) :
    Tendsto (fun i => d.shoot e (p i) c (r i) 0) l (𝓝 (d.shoot e v c r₀ 0)) := by
  have hh : LocalLimit l (fun i => (d.P e (p i)).eval) (d.P e v).eval := fun _ =>
    d.P_fixed e (hp.comp tendsto_fst) tendsto_snd hl
  exact (negative_varies g (P := fun i => d.P e (p i)) hh).limit he
    (pow_pos he (2*q+2)) _ hc (left_mem_Icc.mpr zero_le_one) hr
end Design

end
end SmalePugh.Proof.Second
end
