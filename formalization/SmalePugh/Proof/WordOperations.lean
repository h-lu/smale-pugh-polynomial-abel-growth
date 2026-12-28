module

public import SmalePugh.Proof.WordBudget
import Mathlib.Tactic.Linarith

/-!
# Real scaling using a positive parameter and interchanging the two motions
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Fusion
open SmalePugh.Support.Growth
@[expose] public section


variable {J m p : ℕ} {first : Bool} {f : ℝ → ℝ} {c : ℝ}

theorem rep_zero (first : Bool) (J m : ℕ) {p : ℕ} (hp : 0 < p) :
    Represents first J m p 0 := by
  refine ⟨hp,fun _ => [],fun _ => [],Eventually.of_forall fun u => by simp [Admissible],?_⟩
  intro z _
  exact ⟨Prod.snd,Prod.snd,0,analyticAt_snd,analyticAt_snd,analyticAt_const,
    Eventually.of_forall fun w => by simp [run]⟩

theorem rep_neg (h : Represents first J m p f) : Represents first J m p (-f) := by
  obtain ⟨hp,a,b,he,hl⟩ := budget_iff.mp h
  refine budget_iff.mpr ⟨hp,b,a,he.mono fun _ hv => hv.symm,leading_iff.mpr fun z hz => ?_⟩
  obtain ⟨A,B,ha,hb,hd⟩ := leading_iff.mp hl z hz
  exact ⟨B,A,hb,ha,hd.swap⟩

theorem rep_positive (h : Represents first J m p f) (hc : 0 < c) :
    Represents first J m p (fun z => c*f z) := by
  obtain ⟨hp,a,b,he,hl⟩ := h
  let d := c ^ (p:ℝ)⁻¹
  have hd : 0 < d := Real.rpow_pos_of_pos hc _
  have hd' : d^p = c := Real.rpow_inv_natCast_pow hc.le hp.ne'
  have ht : Tendsto (fun u : ℝ => d*u) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa only [Pi.mul_apply,mul_zero,d] using! ((continuous_const.mul continuous_id : Continuous (fun u : ℝ => d*u)).tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    exact eventually_mem_nhdsWithin.mono fun _ hu => mul_pos hd hu
  refine ⟨hp,fun u => a (d*u),fun u => b (d*u),ht.eventually he,fun z hz => ?_⟩
  obtain ⟨A,B,E,ha,hb,he,hw⟩ := hl z hz
  let φ (w : ℝ × ℝ) := (d*w.1,w.2)
  have hk : AnalyticAt ℝ φ (0,z) :=
    (analyticAt_const.mul analyticAt_fst).prod analyticAt_snd
  have h₀ : φ (0,z) = (0,z) := by simp [φ]
  rw [← h₀] at ha hb he hw
  refine ⟨A ∘ φ,B ∘ φ,fun w => c*d*E (φ w),ha.comp hk,hb.comp hk,
    analyticAt_const.mul (he.comp hk),?_⟩
  filter_upwards [hk.continuousAt.eventually hw] with w hw
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hw
  refine ⟨by simpa [φ] using h₁,by simpa [φ] using h₂,fun hu => h₃ (mul_pos hd hu),?_⟩
  simp only [Function.comp_apply,h₄,φ,mul_pow,hd']
  ring

theorem rep_scale (h : Represents first J m p f) (c : ℝ) :
    Represents first J m p (fun z => c*f z) := by
  rcases lt_trichotomy c 0 with hn|rfl|hp
  · rw [show (fun z => c*f z) = -(fun z => -c*f z) by ext; simp]
    exact rep_neg (rep_positive h (neg_pos.mpr hn))
  · rw [show (fun z => (0:ℝ)*f z) = 0 by ext; simp]
    exact rep_zero first J m h.1
  exact rep_positive h hp

theorem word_operations : WordOperations :=
  fun _ _ _ _ _ _ _ _ h => ⟨rep_scale h,rep_sum h,fun _ k => rep_lie h k⟩

end
end SmalePugh.Proof.Fusion
end
