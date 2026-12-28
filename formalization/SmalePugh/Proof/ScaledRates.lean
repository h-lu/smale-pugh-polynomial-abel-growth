module

public import SmalePugh.Proof.ZoomBounds
import Mathlib.Tactic.Linarith

/-!
# Sufficient estimates for a vanishing passage or an integrable tail
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Kinetics
open SmalePugh.Support SmalePugh.Support.Growth
@[expose] public section


open Real Scalar

variable {ι : Type} {l : Filter ι} {δ : ι → ℝ} {c : ℝ} {A H : ι → ℝ → ℝ}

def peak (δ : ι → ℝ) (c : ℝ) (A : ι → ℝ → ℝ) (i : ι) (v : ℝ) :=
  δ i * A i (readAt c (δ i) v)

def closeUp (δ : ι → ℝ) (c : ℝ) (H : ι → ℝ → ℝ) (i : ι) (v : ℝ) :=
  H i (readAt c (δ i) v)

def TailBound (l : Filter ι) (δ : ι → ℝ) (c : ℝ) (A H : ι → ℝ → ℝ) :=
  ∃ C T : ℝ, 0 < C ∧ ∀ᶠ z in l ×ˢ 𝓝 c, T ≤ |zoom c (δ z.1) z.2| →
    0 ≤ H z.1 z.2 ∧ |δ z.1 * A z.1 z.2| * (zoom c (δ z.1) z.2)^2 ≤ C * H z.1 z.2

def Quiet (l : Filter ι) (c : ℝ) (A H : ι → ℝ → ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ z in l ×ˢ 𝓝 c, |A z.1 z.2| < ε * H z.1 z.2

def fieldAt (first : Bool) (A H : ι → ℝ → ℝ) (i : ι) := rate first (A i) (H i)

theorem TailBound.tails (h : TailBound l δ c A H) (first : Bool) (r s : ℝ) :
    Tails l δ c (Icc r s) (fieldAt first A H) := by
  obtain ⟨C,T,hc,he⟩ := h
  refine ⟨C*ratioBound r,T,mul_pos hc (ratio_pos _),?_⟩
  filter_upwards [he] with z hz ht x hx
  obtain ⟨hh,hb⟩ := hz ht
  let u := quotient first (exp x) (H z.1 z.2)
  have hu : 0 < u := quo_pos first (exp_pos x) hh
  rw [fieldAt,rate,← mul_assoc,abs_mul,abs_of_pos hu,mul_right_comm]
  apply (mul_le_mul_of_nonneg_right hb hu.le).trans
  rw [mul_assoc,mul_comm (H _ _)]
  exact mul_le_mul_of_nonneg_left (quotient_bound first hx.1 hh) hc.le

theorem Quiet.fades (h : Quiet l c A H) (first : Bool) (r s : ℝ) :
    Fades l (Icc r s) (fieldAt first A H) c := by
  intro ε hε
  have hr := ratio_pos r
  filter_upwards [h _ (div_pos hε hr)] with z hz x hx
  have hh := pos_of_mul_pos_right ((abs_nonneg _).trans_lt hz) (div_pos hε hr).le
  have hu := quo_pos first (exp_pos x) hh.le
  rw [fieldAt,rate,abs_mul,abs_of_pos hu]
  apply (mul_lt_mul_of_pos_right hz hu).trans_le
  rw [mul_assoc,mul_comm (H _ _)]
  exact (mul_le_mul_of_nonneg_left (quotient_bound first hx.1 hh.le)
    (div_pos hε hr).le).trans_eq (div_mul_cancel₀ _ hr.ne')

theorem quiet_of_height {a : ℝ} (h : Tendsto (Function.uncurry A) (l ×ˢ 𝓝 c) (𝓝 a))
    (hh : Tendsto (Function.uncurry H) (l ×ˢ 𝓝 c) atTop) : Quiet l c A H := by
  intro ε hε
  filter_upwards [h.abs.eventually (gt_mem_nhds (lt_add_one |a|)),
    (hh.const_mul_atTop hε).eventually (eventually_gt_atTop (|a|+1))] with z hz hw
  exact lt_trans hz hw

theorem quiet_of_scaled {u : ι → ℝ} {b : ℝ}
    (ha : Tendsto (fun z : ι × ℝ => u z.1 * A z.1 z.2) (l ×ˢ 𝓝 c) (𝓝 0))
    (hh : Tendsto (fun z : ι × ℝ => u z.1 * H z.1 z.2) (l ×ˢ 𝓝 c) (𝓝 b))
    (hb : 0 < b) (hu : ∀ᶠ i in l, 0 < u i) : Quiet l c A H := by
  intro ε hε
  filter_upwards [tendsto_fst.eventually hu,
    ha.abs.eventually_lt (hh.const_mul ε) (by rw [abs_zero]; positivity)]
      with z hz he
  rw [abs_mul,abs_of_pos hz,mul_left_comm ε] at he
  exact lt_of_mul_lt_mul_left he hz.le

theorem inactive_thin (ht : TailBound l δ c A H) (hd : Tendsto δ l (𝓝[>] 0))
    (h : ∀ v, Quiet l v (peak δ c A) (closeUp δ c H)) (first : Bool) (r s : ℝ) :
    ∃ U ∈ 𝓝 c, Thin l U (Icc r s) (fieldAt first A H) := by
  apply (ht.tails first r s).thin hd
  intro R ε hε
  have hu : ∀ᶠ i in l, ∀ v ∈ Icc (-R) R, ∀ x ∈ Icc r s,
      |fieldAt first (peak δ c A) (closeUp δ c H) i v x| < ε :=
    filter_uniform isCompact_Icc fun v _ => (h v).fades first r s _ hε
  filter_upwards [hu] with i hi v hv x hx
  simpa only [focus,fieldAt,rate,peak,closeUp,mul_assoc] using hi _ (abs_le.mp hv) x hx

end
end SmalePugh.Proof.Kinetics
end
