module

public import SmalePugh.Proof.FiniteMass
import Mathlib.Tactic.Linarith

/-!
# Removing one analytic root while preserving all other local orders
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof
open SmalePugh.Support SmalePugh.Support.Cubic
@[expose] public section


variable {K : Type} [RCLike K] {f g : K → K} {S : Set K} {x : K}

theorem zeros_congr (he : ∀ z ∈ S, analyticOrderAt f z = analyticOrderAt g z) :
    zeros f S = zeros g S :=
  tsum_congr fun z => he _ z.2

theorem zeros_mul (hf : AnalyticOnNhd K f S) (hg : AnalyticOnNhd K g S) :
    zeros (f*g) S = zeros f S + zeros g S := by
  unfold zeros
  rw [← tsum_add]
  exact tsum_congr fun z => analyticOrderAt_mul (hf z z.2) (hg z z.2)

theorem constant_factor {c : K} (hc : c ≠ 0) (hf : AnalyticAt K f x) :
    analyticOrderAt (fun z => c * f z) x = analyticOrderAt f x := by
  have ha : AnalyticAt K (fun _ : K => c) x := analyticAt_const
  exact (analyticOrderAt_mul ha hf).trans (by rw [ha.analyticOrderAt_eq_zero.mpr hc,zero_add])

theorem analytic_dslope (x : K) (hf : AnalyticOnNhd K f S) : AnalyticOnNhd K (dslope f x) S := by
  intro z hz
  by_cases hx : z = x
  · subst z
    obtain ⟨p,hp⟩ := hf x hz
    exact ⟨_,hp.dslope_fslope⟩
  have ha : AnalyticAt K (fun t => (f t - f x) / (t - x)) z :=
    ((hf z hz).sub analyticAt_const).div (analyticAt_id.sub analyticAt_const) (sub_ne_zero.mpr hx)
  apply ha.congr
  filter_upwards [eventually_ne_nhds hx] with t ht
  rw [dslope_of_ne f ht,slope_def_field]

theorem root_factor (hx : f x = 0) : f = (fun t => t-x) * dslope f x := by
  ext t
  simpa [hx] using (sub_smul_dslope f x t).symm

theorem zeros_linear (hx : x ∈ S) : zeros (fun z => z-x) S = 1 := by
  rw [zeros_on (singleton_subset_iff.mpr hx) (fun z _ h => sub_eq_zero.mp h),zeros_single,
    analyticOrderAt_id_sub_const_self]

theorem zeros_dslope (hf : AnalyticOnNhd K f S) (hx : x ∈ S) (hr : f x = 0) :
    zeros f S = 1 + zeros (dslope f x) S := by
  calc
    _ = zeros ((fun t => t-x) * dslope f x) S := congrArg (zeros · S) (root_factor hr)
    _ = _ := by
      rw [zeros_mul (f := fun z => z-x) (fun _ _ => analyticAt_id.sub analyticAt_const) (analytic_dslope _ hf),
        zeros_linear hx]

end
end SmalePugh.Proof
end
