module

public import SmalePugh.Proof.VelocityComparison
public import SmalePugh.Proof.WholeElementary
import Mathlib.Tactic.Linarith

/-!
# Uniform tail bounds for log velocities on each positive input band
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Kinetics
open SmalePugh.Support SmalePugh.Support.Growth
@[expose] public section


open Real Polynomial

variable {Q : Polynomial ℝ} {q : ℕ} {h t x r : ℝ} {first : Bool}

theorem profile_tail (hp : Profile Q) :
    ∃ δ T : ℝ, 0 < δ ∧ 0 < T ∧ ∀ v : ℝ, T ≤ |v| → δ*v^2 ≤ Q.eval v := by
  have hl := profile_lead hp
  let δ := Q.leadingCoeff / 2
  have hd : 0 < δ := half_pos hl
  have hc : Continuous (homo Q) := by unfold homo den; fun_prop
  have h₁ := (hc.tendsto _).comp clock_bot
  have h₂ := (hc.tendsto _).comp clock_top
  rw [homo_at_end hp (.inl rfl)] at h₁
  rw [homo_at_end hp (.inr rfl)] at h₂
  obtain ⟨u,hu⟩ := eventually_atBot.mp (h₁.eventually (lt_mem_nhds (half_lt_self hl)))
  obtain ⟨w,hw⟩ := eventually_atTop.mp (h₂.eventually (lt_mem_nhds (half_lt_self hl)))
  refine ⟨δ,max 1 (max (-u) w),hd,lt_of_lt_of_le one_pos (le_max_left _ _),fun v hv => ?_⟩
  have he : δ ≤ homo Q (clock v) := by
    rcases le_total v 0 with h|h
    · rw [abs_of_nonpos h] at hv
      exact (hu v (by grind)).le
    rw [abs_of_nonneg h] at hv
    exact (hw v (by grind)).le
  rw [homo_eq Q (clock_mem v),line_clock] at he
  have hpos := den_pos (clock_mem v)
  have hb : v^2 * den (clock v)^Q.natDegree ≤ 1 := by
    have h₂ : Q.natDegree = 2+(Q.natDegree-2) := (Nat.add_sub_of_le (profile_degree hp)).symm
    rw [h₂,pow_add,← mul_assoc,← mul_pow,← (div_eq_iff hpos.ne').mp (line_clock v)]
    exact (mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ hpos.le
      (by unfold den; linarith [sq_nonneg (clock v)]))).trans (by unfold den at hpos; linarith)
  calc
    _ ≤ Q.eval v * den (clock v)^Q.natDegree * v^2 := mul_le_mul_of_nonneg_right he (sq_nonneg _)
    _ = Q.eval v * (v^2 * den (clock v)^Q.natDegree) := by ring
    _ ≤ _ := mul_le_of_le_one_right (hp.2.2 _) hb

def ratioBound (r : ℝ) := max 1 ((exp r)⁻¹)

theorem ratio_pos (r : ℝ) : 0 < ratioBound r := lt_of_lt_of_le one_pos (le_max_left _ _)

theorem quotient_bound (first : Bool) (hx : r ≤ x) (hh : 0 ≤ h) :
    quotient first (exp x) h * h ≤ ratioBound r := by
  unfold quotient ratioBound
  cases first
  · rw [kernel_two (exp_pos _),div_right_comm,div_self (exp_pos _).ne',one_div,inv_mul_le_iff₀
      (by positivity)]
    exact (le_add_of_nonneg_left (sqrt_nonneg _)).trans (le_mul_of_one_le_right
      (by positivity) (le_max_left _ _))
  simp only [kernel,ite_true]
  rw [div_mul_eq_mul_div]
  have hk : (exp x+h)⁻¹*h ≤ 1 := by
    rw [inv_mul_le_iff₀ (by positivity),mul_one]
    exact le_add_of_nonneg_left (exp_pos _).le
  exact (div_le_div_of_nonneg_right hk (exp_pos _).le).trans
    (by exact (one_div_le_one_div_of_le (exp_pos _) (exp_le_exp.mpr hx)
      |>.trans (by rw [one_div]; exact le_max_right _ _)) )

theorem quotient_decay {δ : ℝ} (hd : 0 < δ) (hh : 0 ≤ h) (he : δ*t^2 ≤ h) (hx : r ≤ x) :
    quotient first (exp x) h * t^2 ≤ ratioBound r / δ := by
  rw [le_div_iff₀ hd,mul_assoc,mul_comm (t^2)]
  exact (mul_le_mul_of_nonneg_left he (quo_pos _ (exp_pos _) hh).le).trans
    (quotient_bound _ hx hh)

theorem quotient_limit {ι : Type} {l : Filter ι} {X H : ι → ℝ} (first : Bool)
    (hx : Tendsto X l (𝓝 x)) (hh : Tendsto H l (𝓝 h)) (hp : 0 ≤ h) :
    Tendsto (fun i => quotient first (exp (X i)) (H i)) l (𝓝 (quotient first (exp x) h)) := by
  unfold quotient
  apply Tendsto.div _ hx.rexp (exp_pos _).ne'
  cases first
  · exact (hx.rexp.add (hh.pow 2)).sqrt.sub hh
  exact (hx.rexp.add hh).inv₀ (by positivity)

end
end SmalePugh.Proof.Kinetics
end
