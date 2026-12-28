module

public import SmalePugh.Proof.Dilate
public import SmalePugh.Proof.Counts
import Mathlib.Tactic.Linarith

/-!
# Dilation of real counts, isolation and signs
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof
open SmalePugh.Support SmalePugh.Support.Cubic
@[expose] public section


variable {p : Pair} {s r a : ℝ}

theorem scale_closed (hs : s ≠ 0) :
    s*r ∈ closed (rescale s p) a ↔ r ∈ closed p a := by
  simp only [closed,mem_ofPred_eq]
  rw [show s*r ∈ domain (rescale s p) a ↔ r ∈ domain p a from rescale_domain hs]
  refine and_congr_right fun hr => ?_
  rw [show ret (rescale s p) a (s*r) = s * ret p a r from rescale_ret hs hr]
  exact mul_right_inj' hs

theorem scale_image {S T : Set ℝ} (hs : s ≠ 0) (h : ∀ x, s*x ∈ T ↔ x ∈ S) :
    T = (fun x => s*x) '' S := by
  ext x
  constructor
  · intro hx
    exact ⟨x/s,(h _).mp (by rwa [mul_div_cancel₀ _ hs]),mul_div_cancel₀ _ hs⟩
  rintro ⟨x,hx,rfl⟩
  exact (h _).mpr hx

theorem scale_encard {S T : Set ℝ} (hs : s ≠ 0) (h : ∀ x, s*x ∈ T ↔ x ∈ S) :
    T.encard = S.encard := by
  rw [scale_image hs h]
  exact Function.Injective.encard_image (fun _ _ he => mul_left_cancel₀ hs he) _

theorem scale_center (hs : s ≠ 0) : Center (rescale s p) a ↔ Center p a := by
  rw [center_iff_eq,center_iff_eq]
  constructor
  · intro h
    ext r
    rw [← scale_closed hs,h]
    exact rescale_domain hs
  intro h
  rw [scale_image hs (fun r => scale_closed hs),h]
  exact (scale_image hs (fun r => rescale_domain hs)).symm

theorem scale_isolated (hs : s ≠ 0) :
    s*r ∈ isolated (rescale s p) a ↔ r ∈ isolated p a := by
  by_cases hc : Center p a
  · rw [center_no_isolated hc,center_no_isolated ((scale_center hs).mpr hc)]
    simp
  rw [noncenter_isolated hc,noncenter_isolated (mt (scale_center hs).mp hc)]
  exact scale_closed hs

theorem scale_hyperbolic (hs : s ≠ 0) :
    Hyperbolic (rescale s p) a (s*r) ↔ Hyperbolic p a r := by
  by_cases hz : r = 0
  · exact iff_of_false (fun h => (hyperbolic_isolated h).2 (by simp [hz]))
      (fun h => (hyperbolic_isolated h).2 hz)
  rw [hyperbolic_iff_order (mul_ne_zero hs hz),hyperbolic_iff_order hz,
    show s*r ∈ domain (rescale s p) a ↔ r ∈ domain p a from rescale_domain hs]
  exact and_congr_right fun hr => iff_of_eq (congrArg (· = 1) (rescale_order hs hr))

theorem scale_count (hs : s ≠ 0) (p : Pair) (a : ℝ) : count (rescale s p) a = count p a :=
  scale_encard hs (fun _ => scale_isolated hs)

theorem scale_signed (hs : s ≠ 0) (p : Pair) (a σ : ℝ) :
    signed (rescale s p) a σ = signed p a (σ*s) := by
  apply scale_encard hs
  intro x
  simp only [mem_ofPred_eq,scale_isolated hs,mul_assoc]

theorem stateChange : StateChange := by
  refine ⟨fun f => ⟨coeff_le f,coeff_attains f,coeff_zero f⟩,
    fun _ hp => ⟨scale_pos hp,normalize_pair hp⟩,?_⟩
  intro p a s _ hs
  refine ⟨degree_rescale hs p,scale_center hs,fun _ _ _ => ⟨rescale_domain hs,
    fun hr => ⟨fun _ ht => ?_,rescale_deflated hs hr,rescale_order hs hr⟩⟩,
    fun r => ⟨scale_isolated hs,scale_hyperbolic hs⟩,scale_count hs p a⟩
  exact (eq_path (solves_rescale hs (path_solves hr)) (Icc_subset_uIcc ht)).symm

theorem reflection : Reflection := by
  constructor
  · intro p
    have he : rescale (-1) p = (p.1,-p.2) := by norm_num [rescale]
    refine ⟨he,?_⟩
    rw [← he,scale_signed (by norm_num : (-1:ℝ) ≠ 0),one_mul]
  intro d
  refine iSup₂_le fun p hp => ?_
  have h := signed_le_Hplus ((degree_rescale (by norm_num : (-1:ℝ) ≠ 0) p d).mpr hp)
  rw [scale_signed (by norm_num : (-1:ℝ) ≠ 0),one_mul] at h
  rw [count_decomposition,two_mul]
  exact add_le_add (add_le_add (signed_le_Hplus hp) h) (by split <;> simp)

end
end SmalePugh.Proof
end
