module

public import SmalePugh.Proof.LocalDefect
import Mathlib.Tactic.Linarith

/-!
# A quadratic tail estimate controls the integrated defect on the original clock
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Kinetics
open SmalePugh.Support SmalePugh.Support.Growth
@[expose] public section


open Real Scalar

variable {ι : Type} {l : Filter ι} {δ : ι → ℝ} {c : ℝ} {S : Set ℝ} {F G : ι → RHS}

def zoom (c d t : ℝ) := (t-c)/d
def readAt (c d v : ℝ) := c + d*v
def focus (δ : ι → ℝ) (c : ℝ) (F : ι → RHS) : ι → RHS :=
  fun i v x => δ i * F i (readAt c (δ i) v) x

@[simp] theorem read_zoom (c t : ℝ) {d : ℝ} (hd : d ≠ 0) :
    readAt c d (zoom c d t) = t := by simp [readAt,zoom,mul_div_cancel₀ _ hd]

@[simp] theorem zoom_read (c v : ℝ) {d : ℝ} (hd : d ≠ 0) :
    zoom c d (readAt c d v) = v := by simp [readAt,zoom,mul_div_cancel_left₀ _ hd]

theorem read_limit (hd : Tendsto δ l (𝓝[>] 0)) (c v : ℝ) :
    Tendsto (fun z : ι × ℝ => readAt c (δ z.1) z.2) (l ×ˢ 𝓝 v) (𝓝 c) := by
  have hu : Tendsto (fun z : ι × ℝ => δ z.1) (l ×ˢ 𝓝 v) (𝓝 0) :=
    (tendsto_nhdsWithin_iff.mp hd).1.comp tendsto_fst
  simpa [readAt] using ((hu.mul tendsto_snd).const_add c)

def Tails (l : Filter ι) (δ : ι → ℝ) (c : ℝ) (S : Set ℝ) (F : ι → RHS) :=
  ∃ C T : ℝ, 0 < C ∧ ∀ᶠ z in l ×ˢ 𝓝 c, T ≤ |zoom c (δ z.1) z.2| →
    ∀ x ∈ S, |δ z.1 * F z.1 z.2 x| * (zoom c (δ z.1) z.2)^2 ≤ C

theorem Tails.sub (h : Tails l δ c S F) (h' : Tails l δ c S G) :
    Tails l δ c S (fun i t x => F i t x - G i t x) := by
  obtain ⟨C,T,hc,he⟩ := h
  obtain ⟨D,U,hd,hf⟩ := h'
  refine ⟨C+D,max T U,add_pos hc hd,?_⟩
  filter_upwards [he,hf] with z hz hw h x hx
  rw [mul_sub]
  apply (mul_le_mul_of_nonneg_right (abs_sub _ _) (sq_nonneg _)).trans
  rw [add_mul]
  exact add_le_add (hz (le_trans (le_max_left _ _) h) x hx) (hw (le_trans (le_max_right _ _) h) x hx)

theorem Tails.thin (h : Tails l δ c S F) (hd : Tendsto δ l (𝓝[>] 0))
    (hl : ∀ R ε : ℝ, 0 < ε → ∀ᶠ i in l, ∀ v : ℝ, |v| ≤ R → ∀ x ∈ S, |focus δ c F i v x| < ε) :
    ∃ U ∈ 𝓝 c, Thin l U S F := by
  obtain ⟨C,T,hc,he⟩ := h
  obtain ⟨P,hp,Q,hq,h⟩ := eventually_prod_iff.mp he
  refine ⟨{t | Q t},hq,fun ε hε => ?_⟩
  obtain ⟨R,hr₀,hr₁,hr₂⟩ := ((eventually_gt_atTop 0).and
    ((eventually_ge_atTop T).and (eventually_gt_atTop (2*C*π/ε)))).exists
  obtain ⟨B,hB⟩ := majorant hc hr₀
  have hu : 2*C*π/R ≤ ε := (div_le_iff₀ hr₀).mpr (by
    linarith [(div_lt_iff₀ hε).mp hr₂])
  filter_upwards [hp,hd.eventually self_mem_nhdsWithin,hl R (C/R^2) (by positivity)]
    with i hi hi' hf
  have hi₀ : 0 < δ i := hi'
  refine ⟨fun t => B (zoom c (δ i) t),fun t => 2*C/(R^2+zoom c (δ i) t^2)/δ i,fun t =>
    ⟨?_,by positivity,(hB _).2.1,(hB _).2.2.trans hu⟩,fun t ht x hx => ?_⟩
  · convert (hB (zoom c (δ i) t)).1.comp t
      (((hasDerivAt_id' t).sub_const c).div_const (δ i)) using 1
    · rfl
    rw [← mul_div_assoc,mul_one]
  let u := zoom c (δ i) t
  rw [lt_div_iff₀ hi₀,mul_comm,← abs_of_pos hi₀,← abs_mul,abs_of_pos hi₀,lt_div_iff₀ (by positivity),mul_add]
  change |δ i * F i t x| * R^2 + |δ i * F i t x| * u^2 < 2*C
  rcases le_or_gt |u| R with hr|hr
  · have ha := hf u hr x hx
    rw [focus,show readAt c (δ i) u = t from read_zoom _ _ hi₀.ne',
      lt_div_iff₀ (by positivity)] at ha
    have hb : u^2 ≤ R^2 := by nlinarith [sq_abs u,abs_nonneg u]
    linarith [mul_le_mul_of_nonneg_left hb (abs_nonneg (δ i * F i t x))]
  have hk : |δ i * F i t x| * u^2 ≤ C := h hi ht (hr₁.trans hr.le) x hx
  have hb : R^2 < u^2 := by nlinarith [sq_abs u]
  rcases (abs_nonneg (δ i * F i t x)).eq_or_lt with hn|hn
  · rw [← hn]; simp [hc]
  linarith [mul_lt_mul_of_pos_left hb hn]

end
end SmalePugh.Proof.Kinetics
end
