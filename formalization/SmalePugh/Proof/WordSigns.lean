module

public import SmalePugh.Proof.EncodingCost
import Mathlib.Tactic.Linarith

/-!
# One parameter for all alternating samples of a pair of words
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Fusion
open SmalePugh.Support.Growth
@[expose] public section


theorem lead_sign {U V : Evaluation} {p : ℕ} {f : ℝ → ℝ} {z c : ℝ}
    (h : Leading U V p f) (hz : 0 < z) (hc : 0 < c * f z) :
    ∀ᶠ u : ℝ in 𝓝[>] 0, 0 < c * (U u z - V u z) := by
  obtain ⟨A,B,ha,hb,H,hH,he,hd⟩ := leading_iff.mp h z hz
  have hh : 0 < c * H (0,z) := by rwa [show H (0,z) = f z from he.self_of_nhds]
  have hg := (continuousAt_const.mul hH.continuousAt).eventually (lt_mem_nhds hh)
  have ht : Tendsto (fun u : ℝ => (u,z)) (𝓝[>] 0) (𝓝 (0,z)) :=
    (continuous_id.prodMk continuous_const).continuousWithinAt
  filter_upwards [ht.eventually (ha.2.and hb.2),ht.eventually hd,ht.eventually hg,
    self_mem_nhdsWithin] with u h₁ h₂ h₃ hu
  have hu' : 0 < u := hu
  rw [← h₁.1 hu',← h₁.2 hu',← Pi.sub_apply,h₂,mul_left_comm]
  exact mul_pos (pow_pos hu' _) h₃

def samples (first : Bool) (P : ℕ) (j : ℕ) :=
  ((16:ℝ)^j) ^ (κ first / P)⁻¹

theorem samples_pos (first : Bool) (P j : ℕ) : 0 < samples first P j :=
  Real.rpow_pos_of_pos (by positivity) _

theorem samples_strict (first : Bool) {P : ℕ} (hP : 0 < P) : StrictMono (samples first P) := by
  intro i j hij
  have hp := kappa_pos first
  exact Real.rpow_lt_rpow (by positivity) (pow_lt_pow_right₀ (by norm_num) hij) (by positivity)

theorem target_sample {n P j : ℕ} (hP : 0 < P) (hj : j < 2^n) (first : Bool)
    (β : ℝ) (k : ℕ) :
    0 < (-1:ℝ)^j * encoded first β P k (gaussian n) 0 (samples first P j) := by
  have hp := kappa_pos first
  have hf : (samples first P j) ^ (κ first / P) = (16:ℝ)^j :=
    Real.rpow_inv_rpow (by positivity) (by positivity)
  rw [encoded,hf,mul_left_comm]
  exact mul_pos (Real.rpow_pos_of_pos (samples_pos _ _ _) _) (gaussian_samples n j hj)

def Alternates (N : ℕ) (x : ℕ → ℝ) (F G : ℝ → ℝ) : Prop :=
  StrictMono x ∧ (∀ i, 0 < x i) ∧ ∀ i < N, 0 < (-1:ℝ)^i * (F (x i) - G (x i))

def ShortPair (first : Bool) (n J m : ℕ) : Prop :=
  ∃ (w v : Word) (x : ℕ → ℝ), Admissible m w ∧ Admissible m v ∧ w.length ≤ J ∧ v.length ≤ J ∧
    Alternates (2^n) x (run first w) (run first v)

theorem extract_pair {first : Bool} {n J m p k P : ℕ} {β : ℝ} (hP : 0 < P)
    (h : Represents first J m p (encoded first β P k (gaussian n) 0)) :
    ShortPair first n J m := by
  obtain ⟨_,a,b,ha,hb⟩ := h
  have he : ∀ᶠ u : ℝ in 𝓝[>] 0, ∀ i ∈ Finset.range (2^n),
      0 < (-1:ℝ)^i * (run first (a u) (samples first P i) - run first (b u) (samples first P i)) :=
    (Finset.eventually_all _).mpr fun i hi =>
      lead_sign hb (samples_pos _ _ _) (target_sample hP (Finset.mem_range.mp hi) first β k)
  obtain ⟨u,⟨hw,hv,hl,hl'⟩,ht⟩ := (ha.and he).exists
  exact ⟨a u,b u,samples first P,hw,hv,hl,hl',samples_strict first hP,samples_pos _ _,
    fun i hi => ht i (Finset.mem_range.mpr hi)⟩

theorem short_pairs_of (hel : ElementaryPowers) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ first : Bool, ∃ J m : ℕ, 0 < J ∧ 4 ≤ m ∧
      (J:ℝ)*m ≤ Real.exp (C*cost n) ∧ ShortPair first n J m := by
  obtain ⟨C,hC,he⟩ := short_formula
  refine ⟨C+528,by positivity,?_⟩
  filter_upwards [he,eventually_gt_atTop 1] with n hn hn'
  obtain ⟨s,hs,hf,hS,hR⟩ := hn
  obtain ⟨hh,hl⟩ := ceil_radical (show 0 < n by omega)
  have hj := S_pos hs
  have hm := cap_ge hh
  intro first
  refine ⟨wordLength (spanLength _) (R s) (S s),cap ⌈Real.sqrt n⌉₊,
    by unfold wordLength; positivity,hm,?_,extract_pair ((by positivity : 0 < 2^n).trans
      (common_big hh hl)) ((encode_tree hel first hh hl hs hf) 0 (by simp))⟩
  have hj' : 0 < wordLength (spanLength ⌈Real.sqrt n⌉₊) (R s) (S s) :=
    by unfold wordLength; positivity
  rw [← Real.log_le_log_iff (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_exp]
  have ht := word_total hs hn' hR
  dsimp only at ht
  linarith

end
end SmalePugh.Proof.Fusion
end
