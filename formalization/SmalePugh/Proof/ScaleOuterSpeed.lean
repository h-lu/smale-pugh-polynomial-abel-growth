module

public import SmalePugh.Proof.ScaledSiteHeight
import Mathlib.Tactic.Linarith

/-!
# Uniform decay of the rescaled velocity between the local and exterior regimes
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Scales
open SmalePugh.Support
@[expose] public section


open Polynomial Nodes Kinetics Gaps Support.Growth Real

namespace Chosen
variable {d : Construction} (a : Chosen d)


variable {α : Type} {l : Filter α} {δ r W : α → ℝ}

def wide (d : Construction) := sizeAt d.order d.q d.m

theorem wide_pos (d : Construction) (ho : Outer l δ r) :
    ∀ᶠ j in l, 0 < wide d (δ j) (r j) :=
  (outer_facts ho).mono fun _ hh => size_pos _ _ d.p.even hh.1 hh.2

theorem wide_bulk 
    (hw : ∀ᶠ j in l, wide d (δ j) (r j) ≤ W j) :
    ∀ᶠ j in l, bulk d.order d.q (δ j) (r j) ≤ W j :=
  hw.mono fun _ hh => (bulk_le_size _ _ _ _ _).trans hh

theorem wide_floor (ho : Outer l δ r)
    (hw : ∀ᶠ j in l, wide d (δ j) (r j) ≤ W j) :
    Tendsto (fun j => d.τ (δ j) / W j) l (𝓝 0) := by
  have hq := d.qlarge
  have hv := outer_constant ho d.p.even (by omega) (wide_bulk hw)
  have ht := hv.mul (ho.small.mono_right nhdsWithin_le_nhds)
  rw [zero_mul] at ht
  exact ht.congr fun j => by rw [d.τ_eq,Construction.unitHeight,div_mul_eq_mul_div]

theorem wide_decay (ho : Outer l δ r)
    (hw : ∀ᶠ j in l, wide d (δ j) (r j) ≤ W j) :
    Tendsto (fun j => d.h (δ j)/δ j*(r j)^2 * ((r j)^(2*d.m)/W j)) l (𝓝 0) := by
  have hv : Tendsto (fun j => d.h (δ j)/δ j) l (𝓝 0) := by
    simpa only [Construction.h,pow_one] using pow_ratio
      (ho.small.mono_right nhdsWithin_le_nhds) (show 1 < d.q by have := d.qlarge; omega)
  have he := hv.mul (ho.near.pow 2)
  rw [zero_mul] at he
  apply squeeze_zero' _ _ he
  · filter_upwards [hw,wide_pos d ho,outer_facts ho] with j hh hl hp
    have h₁ := d.h_pos hp.1
    have h₂ := hl.trans_le hh
    have h₃ := hp.1
    rw [pow_mul]
    positivity
  filter_upwards [hw,wide_pos d ho,outer_facts ho] with j hh hl hp
  have h₁ := d.h_pos hp.1
  have h₂ := hl.trans_le hh
  have h₃ := hp.1
  exact mul_le_of_le_one_right (by positivity)
    ((div_le_one h₂).mpr ((le_add_of_nonneg_left (bulk_pos d.order d.p.even hp.1 hp.2).le).trans hh))

theorem outer_speed (i : Bool) (u : Tag) (ho : Outer l δ r)
    (hw : ∀ᶠ j in l, wide d (δ j) (r j) ≤ W j) :
    LocalLimit l (fun j v => δ j * a.signSpeed i (δ j) (readAt (d.b.s.x u) (r j) v) *
      (r j/δ j)^2/W j) (fun _ => 0) := by
  obtain ⟨P,hP⟩ := d.factor_site u
  have hv := outer_smaller ho d.p.even (show 2 < d.q by have := d.qlarge; omega) (wide_bulk hw)
  intro v
  have ht := read_to ho.near (d.b.s.x u) v
  have hg := (((wide_decay ho hw).comp tendsto_fst).mul ((tendsto_snd (g := 𝓝 v)).pow (2*d.m))).mul
    ((P.continuous.tendsto _).comp ht)
  have hb := (hv.comp tendsto_fst).mul (d.B_limit ((a.limit.comp ho.small).comp tendsto_fst) ht)
  have hh := (hg.add hb).const_mul (-2*sgn i)
  rw [zero_mul,zero_mul,zero_mul,add_zero,mul_zero] at hh
  refine hh.congr' ?_
  filter_upwards [tendsto_fst.eventually (outer_facts ho),
    tendsto_fst.eventually ((wide_pos d ho).and hw)] with z hz h
  have hp := hz.1
  have hq := h.1.trans_le h.2
  simp only [Function.comp_apply,speed_formula,hP,eval_mul,eval_pow,eval_sub,eval_C,eval_X,
    readAt,add_sub_cancel_left,mul_pow,bulk,Construction.η,Construction.order]
  field_simp
  ring

theorem outer_push (i : Bool) (u : Tag) (ho : Outer l δ r)
    (hw : ∀ᶠ j in l, wide d (δ j) (r j) ≤ W j) :
    LocalLimit l (fun j v => r j * a.signSpeed i (δ j) (readAt (d.b.s.x u) (r j) v)/W j)
      (fun _ => 0) := by
  intro v
  have ht := (a.outer_speed i u ho hw v).mul (ho.ratio.comp tendsto_fst)
  rw [zero_mul] at ht
  refine ht.congr' ?_
  filter_upwards [tendsto_fst.eventually (outer_facts ho),
    tendsto_fst.eventually ((wide_pos d ho).and hw)] with z hz h
  have hp := hz.1
  have hr := hz.2
  have hq := h.1.trans_le h.2
  simp only [Function.comp_apply]
  field_simp

end Chosen

end
end SmalePugh.Proof.Scales
end
