module

public import SmalePugh.Proof.CappedSites
import Mathlib.Tactic.Linarith

/-!
# Complementary high-contact weights and localized vanishing estimates
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Nodes
open SmalePugh.Support SmalePugh.Support.Growth
@[expose] public section


open Polynomial Kinetics

variable {s : Sites} (f : Bumps s) {t : ℝ}

def Bumps.weight (m : ℕ) (i : Bool) :=
  if i then high f.separator m else low f.separator m

theorem Bumps.weight_sum (m : ℕ) (i : Bool) :
    f.weight m i + f.weight m (!i) = 1 := by
  cases i
  · exact (add_comm _ _).trans (split_cut f.separator m)
  exact split_cut f.separator m

theorem Bumps.weight_bound (m : ℕ) (i : Bool) (ht : t ∈ Icc (0:ℝ) 1) :
    0 ≤ (f.weight m i).eval t := by
  cases i
  · exact low_nonneg (f.separator_bdd ht) m
  exact high_nonneg (f.separator_bdd ht) m

theorem Bumps.weight_positive {m : ℕ} (hm : 0 < m) (i : Bool)
    (ht : t ∈ Icc (0:ℝ) 1) (h : ∀ j, t ≠ s.x j) : 0 < (f.weight m i).eval t := by
  cases i
  · exact low_pos (f.separator_bdd ht) (f.separator_strict ht h).2 hm
  exact high_pos (f.separator_bdd ht) (f.separator_strict ht h).1 m

theorem Bumps.weight_degree (m : ℕ) (i : Bool) :
    (f.weight m i).natDegree ≤ 2*m*f.separator.natDegree := by
  cases i
  · exact low_degree f.separator _
  exact high_degree f.separator _

theorem Bumps.weight_ends (m : ℕ) (i : Bool) :
    (f.weight m i).eval 0 = (f.weight m i).eval 1 := by
  cases i <;> simp [weight,low,high,eval_finsetSum,bern,f.separator_ends]

theorem Bumps.weight_dvd (m : ℕ) (i j : Bool) :
    (X-C (s.x (i,j)))^m ∣ f.weight m i := by
  cases i
  · refine dvd_trans (pow_dvd_pow_of_dvd ?_ m) (low_dvd f.separator m)
    apply dvd_iff_isRoot.mpr
    simp [IsRoot.def,f.separated]
  refine dvd_trans (pow_dvd_pow_of_dvd ?_ m) (high_dvd f.separator m)
  exact dvd_iff_isRoot.mpr (f.separated true j)

theorem Bumps.weight_one {m : ℕ} (hm : 0 < m) (i j : Bool) :
    (f.weight m i).eval (s.x (!i,j)) = 1 := by
  obtain ⟨T,hT⟩ := f.weight_dvd m (!i) j
  have he := congrArg (eval (s.x (!i,j))) (f.weight_sum m i)
  simpa [hT,zero_pow hm.ne'] using he

theorem damped_contact {P : Polynomial ℝ} {c : ℝ} {m k : ℕ}
    (h : (X-C c)^m ∣ P) (hk : k < m) (v : ℝ) :
    Tendsto (fun z : ℝ × ℝ => P.eval (readAt c z.1 z.2) / z.1^k) (approach v) (𝓝 0) := by
  obtain ⟨R,rfl⟩ := h
  have hl := read_limit (δ := id) (l := 𝓝[>] 0) tendsto_id c v
  have hh := ((small_param v).pow (m-k)).mul
    (((local_time v).pow m).mul ((R.continuous.tendsto _).comp hl))
  rw [zero_pow (by omega),zero_mul] at hh
  refine hh.congr' ?_
  filter_upwards [pos_param v] with z hz
  simp only [Function.comp_apply,eval_mul,eval_pow,eval_sub,eval_X,eval_C,readAt,
    add_sub_cancel_left,id_eq,mul_pow,pow_sub₀ _ hz.ne' hk.le]
  ring

end
end SmalePugh.Proof.Nodes
end
