module

public import SmalePugh.Proof.MatchCoordinates
public import SmalePugh.Proof.OcticTerms
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases

/-!
# The first nonzero term of the inner analytic family
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Match
open SmalePugh.Support SmalePugh.Support.Cubic
@[expose] public section

open scoped ContDiff
open Polynomial


open Weight Cub Inverse

def inside (p : Point) (z : ℂ) :=
  (p.1.2.2 0 : ℂ)*dB (lift p) z + p.1.2.1*dA (lift p) z +
    p.1.2.2 1*dV (lift p) z + p.1.2.2 2*dG (lift p) z

theorem inside_family (p : Point) : HolomorphicFamily inside p 0 := by
  have hl : AnalyticAt ℝ lift p := lift_smooth.contDiffAt.analyticAt
  have ha := ((dA_family _).comp hl).real_mul (c := fun p => p.1.2.1)
    (by apply ContDiffAt.analyticAt; fun_prop)
  have hb := ((dB_family _).comp hl).real_mul (c := fun p => p.1.2.2 0)
    (by apply ContDiffAt.analyticAt; fun_prop)
  have hv := ((dV_family _).comp hl).real_mul (c := fun p => p.1.2.2 1)
    (by apply ContDiffAt.analyticAt; fun_prop)
  have hg := ((dG_family _).comp hl).real_mul (c := fun p => p.1.2.2 2)
    (by apply ContDiffAt.analyticAt; fun_prop)
  exact ((hb.add ha).add hv).add hg

theorem inside_eq (v : Dir) :
    ∀ᶠ z in 𝓝 (pin v,(0:ℂ)), Cubic.I (pair (coords z.1)) z.2 = (z.1.2:ℂ)*inside z.1 z.2 := by
  have ht : Continuous (fun z : Point × ℂ => (lift z.1,z.2)) :=
    (lift_smooth.continuous.comp continuous_fst).prodMk continuous_snd
  filter_upwards [(ht.tendsto (pin v,(0:ℂ))).eventually (separate _)] with ⟨p,z⟩ h
  rw [coords_pair,h]
  simp only [inside,lift,insert4,Matrix.cons_val,Complex.ofReal_mul]
  ring

theorem inside_terms (v : Dir) (n : ℕ) :
    tay (inside (pin v)) 0 n =
      (v.2 0 : ℂ)*tay (dB origin) 0 n + v.1*tay (dA origin) 0 n +
        v.2 1*tay (dV origin) 0 n + v.2 2*tay (dG origin) 0 n := by
  have h (c : ℂ) {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) :
      AnalyticAt ℂ (fun z => c*f z) 0 := analyticAt_const.mul hf
  have hadd {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
      tay (fun z => f z+g z) 0 n = tay f 0 n + tay g 0 n := by
    rw [tay,tay,tay,iteratedDeriv_fun_add hf.contDiffAt hg.contDiffAt,add_div]
  have ha := (dA_family origin).slice
  have hb := (dB_family origin).slice
  have hv := (dV_family origin).slice
  have hg := (dG_family origin).slice
  unfold inside
  simp only [lift_pin]
  dsimp only [pin]
  rw [hadd (((h (v.2 0) hb).fun_add (h v.1 ha)).fun_add (h (v.2 1) hv)) (h (v.2 2) hg),
    hadd ((h (v.2 0) hb).fun_add (h v.1 ha)) (h (v.2 1) hv),hadd (h (v.2 0) hb) (h v.1 ha),
    tay_mul hb,tay_mul ha,tay_mul hv,tay_mul hg]

theorem g_low (j : ℕ) (hj : j < 8) : tay (dG origin) 0 j = 0 := by
  have hm : Aligned origin 0 0 := by
    constructor <;> simp [moment,origin,extremePoint,d_moment,m3_zero]; norm_num
  interval_cases j
  · exact tayG0 _
  · exact tayG1 _
  · exact tayG2 _
  · simp [hm.k3]
  · simp [hm.k4]
  · simp [hm.k5]
  · simp [hm.k6]
  · simp [hm.k7]

def innerOrder (v : Dir) := analyticOrderAt (inside (pin v)) 0

variable {v : Dir}

theorem interior_bound {j : ℕ} (h : tay (inside (pin v)) 0 j ≠ 0) :
    innerOrder v ≤ (j : ℕ∞) :=
  le_of_not_gt fun ht => h (high_tay (inside_family (pin v)).slice ht)

theorem inner_zero (hb : v.2 0 ≠ 0) : innerOrder v ≤ 0 := by
  apply interior_bound (j := 0)
  simp [inside_terms,tayB0,tayA0,tayV0,tayG0,hb]

theorem inner_one (hb : v.2 0 = 0) (ha : v.1 ≠ 0) : innerOrder v ≤ 1 := by
  apply interior_bound (j := 1)
  simp [inside_terms,hb,tayA1,tayV1,tayG1,ha]

theorem inner_two (hb : v.2 0 = 0) (ha : v.1 = 0) (hu : v.2 1 ≠ 0) :
    innerOrder v ≤ 2 := by
  apply interior_bound (j := 2)
  norm_num [inside_terms,hb,ha,tayV2,tayG2,origin,extremePoint,hu]

theorem inner_eight (hb : v.2 0 = 0) (ha : v.1 = 0) (hu : v.2 1 = 0)
    (hv : v.2 2 ≠ 0) : innerOrder v = 8 := by
  have he : (8:ℕ∞) = (↑(8:ℕ) : ℕ∞) := by norm_num
  rw [innerOrder,he,order_eq_iff (inside_family _).slice]
  constructor
  · intro j hj
    simp [inside_terms,hb,ha,hu,g_low j hj]
  have ht := tayG8 (q := 1) (σ := 1) (by simp [signs])
  norm_num [inside_terms,hb,ha,hu,origin,ht,E,hv]

end
end SmalePugh.Proof.Match
end
