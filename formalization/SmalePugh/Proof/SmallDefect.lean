module

public import SmalePugh.Proof.KernelRatio
import Mathlib.Tactic.Linarith
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Time dependent errors with arbitrarily small total effect
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Kinetics
open SmalePugh.Support SmalePugh.Support.Growth
@[expose] public section


open Real Scalar

variable {ι : Type} {l : Filter ι} {a b : ι → ℝ} {S : Set ℝ}

/-- A small nonnegative primitive with derivative strictly dominating the defect. -/
def SmallDefect (l : Filter ι) (a b : ι → ℝ) (S : Set ℝ) (F : ι → RHS) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, ∃ B B' : ℝ → ℝ,
    (∀ t, HasDerivAt B (B' t) t ∧ 0 ≤ B t ∧ B t ≤ ε) ∧
      ∀ t ∈ Icc (a i) (b i), ∀ x ∈ S, |F i t x| < B' t

variable {F G : ι → RHS}

theorem SmallDefect.add (h : SmallDefect l a b S F) (k : SmallDefect l a b S G) :
    SmallDefect l a b S (fun i t x => F i t x + G i t x) := by
  intro ε hε
  filter_upwards [h _ (half_pos hε),k _ (half_pos hε)] with i hi ki
  obtain ⟨A,A',ha,ha'⟩ := hi
  obtain ⟨B,B',hb,hb'⟩ := ki
  refine ⟨A+B,A'+B',fun t => ⟨(ha t).1.add (hb t).1,add_nonneg (ha t).2.1 (hb t).2.1,
    (add_le_add (ha t).2.2 (hb t).2.2).trans (by linarith)⟩,fun t ht x hx => ?_⟩
  exact (abs_add_le _ _).trans_lt (add_lt_add (ha' t ht x hx) (hb' t ht x hx))

theorem SmallDefect.of_le (h : SmallDefect l a b S F)
    (he : ∀ᶠ i in l, ∀ t ∈ Icc (a i) (b i), ∀ x ∈ S, |G i t x| ≤ |F i t x|) :
    SmallDefect l a b S G := by
  intro ε hε
  filter_upwards [h ε hε,he] with i hi ki
  obtain ⟨A,A',ha,ha'⟩ := hi
  exact ⟨A,A',ha,fun t ht x hx => (ki t ht x hx).trans_lt (ha' t ht x hx)⟩

theorem majorant {C R : ℝ} (hc : 0 < C) (hr : 0 < R) :
    ∃ B : ℝ → ℝ, ∀ t : ℝ,
      HasDerivAt B (2*C/(R^2+t^2)) t ∧ 0 ≤ B t ∧ B t ≤ 2*C*π/R := by
  refine ⟨fun t => 2*C/R * (arctan (t/R) + π/2),fun t => ?_⟩
  refine ⟨?_,mul_nonneg (by positivity) (by linarith [neg_pi_div_two_lt_arctan (t/R)]),?_⟩
  · have ht := (((hasDerivAt_arctan (t/R)).comp t ((hasDerivAt_id' t).div_const R)).add_const
      (π/2)).const_mul (2*C/R)
    convert ht using 1
    · rfl
    field_simp
  rw [show 2*C*π/R = 2*C/R*π by ring]
  exact mul_le_mul_of_nonneg_left (by linarith [arctan_lt_pi_div_two (t/R)]) (by positivity)

theorem small_defect_of_decay {C T : ℝ} (hc : 0 < C)
    (h₁ : ∀ R ε : ℝ, 0 < ε → ∀ᶠ i in l, ∀ t ∈ Icc (a i) (b i), |t| ≤ R →
      ∀ x ∈ S, |F i t x| < ε)
    (h₂ : ∀ᶠ i in l, ∀ t ∈ Icc (a i) (b i), T ≤ |t| → ∀ x ∈ S, |F i t x| * t^2 ≤ C) :
    SmallDefect l a b S F := by
  intro ε hε
  obtain ⟨R,hr₀,hr₁,hr₂⟩ := ((eventually_gt_atTop 0).and
    ((eventually_ge_atTop T).and (eventually_gt_atTop (2*C*π/ε)))).exists
  obtain ⟨B,hB⟩ := majorant hc hr₀
  have he : 2*C*π/R ≤ ε := (div_le_iff₀ hr₀).mpr (by
    linarith [(div_lt_iff₀ hε).mp hr₂])
  filter_upwards [h₁ R (C/R^2) (by positivity),h₂] with i hi ki
  refine ⟨B,fun t => 2*C/(R^2+t^2),fun t => ⟨(hB t).1,(hB t).2.1,
    (hB t).2.2.trans he⟩,fun t ht x hx => ?_⟩
  rw [lt_div_iff₀ (by positivity),mul_add]
  rcases le_or_gt |t| R with hs|hs
  · have hk := (lt_div_iff₀ (by positivity : 0 < R^2)).mp (hi t ht hs x hx)
    have hl : t^2 ≤ R^2 := by nlinarith [sq_abs t,abs_nonneg t]
    linarith [mul_le_mul_of_nonneg_left hl (abs_nonneg (F i t x))]
  have hk := ki t ht (hr₁.trans hs.le) x hx
  have hl : R^2 < t^2 := by nlinarith [sq_abs t]
  rcases (abs_nonneg (F i t x)).eq_or_lt with hn|hn
  · rw [← hn]; simp [hc]
  linarith [mul_lt_mul_of_pos_left hl hn]

end
end SmalePugh.Proof.Kinetics
end
