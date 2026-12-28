module

public import SmalePugh.Proof.TailPatch
import Mathlib.Tactic.Linarith

/-!
# Negligible lower powers on the two outer ranges
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Nodes
open SmalePugh.Support SmalePugh.Support.Growth
@[expose] public section


open Gaps Kinetics Real Polynomial

variable {α : Type} {l : Filter α} {δ r W : α → ℝ} {m k q j : ℕ} {c : ℝ}

theorem bulk_le_size (k q m : ℕ) (δ r : ℝ) :
    bulk k q δ r ≤ sizeAt k q m δ r :=
  le_add_of_nonneg_right (by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _)

theorem outer_smaller (ho : Outer l δ r) (he : Even q) (hj : j < q)
    (hw : ∀ᶠ i in l, bulk k q (δ i) (r i) ≤ W i) :
    Tendsto (fun i => bulk k j (δ i) (r i)/W i) l (𝓝 0) := by
  have hh := (ho.ratio.pow (q-j)).abs
  rw [zero_pow (by omega),abs_zero] at hh
  apply squeeze_zero_norm' _ hh
  filter_upwards [outer_facts ho,hw] with i hi hn
  have hp := bulk_pos k he hi.1 hi.2
  have hq : (δ i/r i)^(q-j) * bulk k q (δ i) (r i) = bulk k j (δ i) (r i) := by
    have hd := hi.1.ne'
    have hr := hi.2
    unfold bulk
    rw [show δ i / r i = (r i / δ i)⁻¹ by rw [inv_div],inv_pow,
      show (r i / δ i)^q = (r i / δ i)^(q-j)*(r i / δ i)^j by
        rw [← pow_add,Nat.sub_add_cancel hj.le]]
    have hz := pow_ne_zero (q-j) (div_ne_zero hr hd)
    field_simp
  rw [Real.norm_eq_abs,← hq,mul_div_assoc,abs_mul,
    abs_of_pos (div_pos hp (hp.trans_le hn))]
  exact mul_le_of_le_one_right (abs_nonneg _) ((div_le_one (hp.trans_le hn)).mpr hn)

theorem outer_constant (ho : Outer l δ r) (he : Even q) (hq : 0 < q)
    (hw : ∀ᶠ i in l, bulk k q (δ i) (r i) ≤ W i) :
    Tendsto (fun i => δ i^k/W i) l (𝓝 0) := by
  simpa only [bulk,pow_zero,mul_one] using outer_smaller ho he hq hw

theorem outer_linear (ho : Outer l δ r) (he : Even q) (hq : 1 < q)
    (hw : ∀ᶠ i in l, bulk (k+1) q (δ i) (r i) ≤ W i) :
    Tendsto (fun i => r i*δ i^k/W i) l (𝓝 0) := by
  refine (outer_smaller ho he hq hw).congr' ?_
  filter_upwards [outer_facts ho] with i hi
  rw [bulk,pow_one,pow_succ,mul_assoc,mul_div_cancel₀ _ hi.1.ne',mul_comm]

theorem speed_small {F : ℝ → ℝ} (hc : Continuous F) (ho : Outer l δ r) (he : Even q) (hq : 2 < q)
    (hw : ∀ᶠ i in l, bulk (k+1) q (δ i) (r i) ≤ W i) :
    Tendsto (fun i => δ i * (δ i^k * F (c+r i)) * (r i/δ i)^2 / W i) l (𝓝 0) := by
  have ht := (outer_smaller ho he hq hw).mul ((hc.tendsto _).comp (ho.near.const_add c))
  rw [zero_mul] at ht
  exact ht.congr fun i => by simp only [Function.comp_apply,bulk,pow_succ]; ring

theorem local_shift {A : ℝ → ℝ} (hA : Continuous A) (c : ℝ) :
    LocalLimit pointFilter (fun δ v => A (readAt c δ v)) (fun _ => A c) :=
  fun v => (hA.tendsto c).comp (read_limit (δ := id) tendsto_id c v)

theorem small_power {n : ℕ} (hn : 0 < n) : Tendsto (fun δ : ℝ => δ^n) pointFilter (𝓝 0) := by
  simpa only [zero_pow hn.ne',id] using (show Tendsto id pointFilter (𝓝 (0:ℝ)) from
    tendsto_id.mono_right nhdsWithin_le_nhds).pow n

end
end SmalePugh.Proof.Nodes
end
