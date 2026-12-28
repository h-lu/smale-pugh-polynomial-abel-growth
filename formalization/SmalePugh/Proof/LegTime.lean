module

public import SmalePugh.Proof.CubicBranches
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# A common parameter for the two long legs

A fourth order contact at each endpoint makes the quantity
δ t'(s)/k(t(s)) small uniformly, even at the moving cuts.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Compress
open Support Support.Lens Support.Compression
@[expose] public section

def norm4 (s : ℝ) := s^4+(1-s)^4
def phase (s : ℝ) := s^4/norm4 s
def phaseD (s : ℝ) := 4*k s^3/norm4 s^2
def span (δ : ℝ) := 1-2*δ^2
def turnSign (o : Bool) : ℝ := if o then -1 else 1
def ideal (o : Bool) (s : ℝ) := if o then 1-phase s else phase s
def time (o : Bool) (δ s : ℝ) := δ^2+span δ*ideal o s
def rate (o : Bool) (δ s : ℝ) := span δ*(turnSign o*phaseD s)
def Small (δ : ℝ) := δ ∈ Ioo (0:ℝ) (1/2)

variable {δ s : ℝ}

theorem small_event : ∀ᶠ δ in 𝓝[>] (0:ℝ), Small δ :=
  Ioo_mem_nhdsGT (by norm_num)

theorem norm4_pos (s : ℝ) : 0 < norm4 s := by
  unfold norm4
  by_cases h : s = 0
  · simp [h]
  exact add_pos_of_pos_of_nonneg (by positivity) (by positivity)

theorem Small.span_pos (h : Small δ) : 0 < span δ := by
  unfold span
  nlinarith [h.1,h.2]

@[fun_prop] theorem phase_C1 : ContDiff ℝ 1 phase := by
  unfold phase norm4
  fun_prop (disch := exact fun x => (norm4_pos x).ne')

@[fun_prop] theorem phase_cont : Continuous phase := phase_C1.continuous

@[fun_prop] theorem phaseD_cont : Continuous phaseD := by
  unfold phaseD k norm4
  fun_prop (disch := exact fun x => pow_ne_zero _ (norm4_pos x).ne')

theorem phase_deriv (s : ℝ) : HasDerivAt phase (phaseD s) s := by
  have hd := (hasDerivAt_id' s).pow 4
  have hn : HasDerivAt norm4 (4*s^3-4*(1-s)^3) s := by
    convert hd.add (((hasDerivAt_id' s).const_sub 1).pow 4) using 1
    · rfl
    norm_num
    ring
  convert hd.div hn (norm4_pos s).ne' using 1
  · rfl
  simp only [phaseD,k,norm4,Pi.pow_apply]
  norm_num
  ring

theorem phase_mem (s : ℝ) : phase s ∈ Icc (0:ℝ) 1 := by
  exact ⟨div_nonneg (by positivity) (norm4_pos s).le,
    (div_le_one (norm4_pos s)).mpr (le_add_of_nonneg_right (by positivity))⟩

@[simp] theorem phase_zero : phase 0 = 0 := by simp [phase]
@[simp] theorem phase_one : phase 1 = 1 := by simp [phase,norm4]

theorem ideal_mem (o : Bool) (s : ℝ) : ideal o s ∈ Icc (0:ℝ) 1 := by
  cases o
  · exact phase_mem _
  exact ⟨sub_nonneg.mpr (phase_mem s).2,sub_le_self _ (phase_mem s).1⟩

theorem ideal_deriv (o : Bool) (s : ℝ) : HasDerivAt (ideal o) (turnSign o*phaseD s) s := by
  unfold ideal
  cases o
  · simpa [turnSign] using phase_deriv s
  simpa [turnSign] using (phase_deriv s).const_sub 1

theorem time_deriv (o : Bool) (δ s : ℝ) : HasDerivAt (time o δ) (rate o δ s) s :=
  ((ideal_deriv o s).const_mul _).const_add _

@[fun_prop] theorem ideal_C1 (o : Bool) : ContDiff ℝ 1 (ideal o) := by
  unfold ideal; split <;> fun_prop

@[fun_prop] theorem ideal_cont (o : Bool) : Continuous (ideal o) := (ideal_C1 _).continuous

@[fun_prop] theorem time_C1 (o : Bool) (δ : ℝ) : ContDiff ℝ 1 (time o δ) := by
  unfold time; fun_prop

@[fun_prop] theorem time_cont (o : Bool) (δ : ℝ) : Continuous (time o δ) := (time_C1 _ _).continuous

@[fun_prop] theorem phaseD_C1 : ContDiff ℝ 1 phaseD := by
  unfold phaseD k norm4
  fun_prop (disch := exact fun x => pow_ne_zero _ (norm4_pos x).ne')

@[fun_prop] theorem rate_C1 (o : Bool) (δ : ℝ) : ContDiff ℝ 1 (rate o δ) := by
  unfold rate; fun_prop

@[fun_prop] theorem rate_cont (o : Bool) (δ : ℝ) : Continuous (rate o δ) :=
  (rate_C1 _ _).continuous

theorem time_start (o : Bool) (δ : ℝ) :
    time o δ 0 = if o then 1-δ^2 else δ^2 := by
  cases o <;> simp [time,ideal,span]
  ring

theorem time_end (o : Bool) (δ : ℝ) :
    time o δ 1 = if o then δ^2 else 1-δ^2 := by
  cases o <;> simp [time,ideal,span]
  ring

theorem time_range (h : Small δ) (o : Bool) (s : ℝ) :
    time o δ s ∈ Icc (δ^2) (1-δ^2) := by
  refine ⟨le_add_of_nonneg_right (mul_nonneg h.span_pos.le (ideal_mem o s).1),?_⟩
  have hu := mul_le_of_le_one_right h.span_pos.le (ideal_mem o s).2
  unfold time span at *
  linarith

theorem time_inside (h : Small δ) (o : Bool) (s : ℝ) : time o δ s ∈ Ioo 0 1 := by
  have hp := pow_pos h.1 2
  have he := time_range h o s
  exact ⟨hp.trans_le he.1,he.2.trans_lt (sub_lt_self _ hp)⟩

theorem time_gap (o : Bool) (δ s : ℝ) : |time o δ s - ideal o s| ≤ δ^2 := by
  have ht := mul_le_of_le_one_right (sq_nonneg δ) (ideal_mem o s).2
  have hn := mul_nonneg (sq_nonneg δ) (ideal_mem o s).1
  rw [abs_le,time,span]
  constructor <;> linarith

theorem phaseD_nonneg (hs : s ∈ Icc (0:ℝ) 1) : 0 ≤ phaseD s :=
  div_nonneg (mul_nonneg (by norm_num) (pow_nonneg (Lens.k_nonneg hs) _)) (sq_nonneg _)

theorem phaseD_pos (hs : s ∈ Ioo (0:ℝ) 1) : 0 < phaseD s :=
  div_pos (mul_pos (by norm_num) (pow_pos (Lens.k_pos hs) _)) (pow_pos (norm4_pos _) _)

theorem k_time (o : Bool) (δ s : ℝ) :
    k (time o δ s) = δ^2*(1-δ^2) + span δ ^ 2 * (k s ^ 4 / norm4 s ^ 2) := by
  have he : k (phase s) = k s^4/norm4 s^2 := by
    have h := (norm4_pos s).ne'
    rw [phase,k,k]
    field_simp
    unfold norm4
    ring
  rw [← he]
  unfold time span ideal k
  cases o <;> simp only [Bool.false_eq_true,ite_true,ite_false] <;> ring

end
end SmalePugh.Proof.Compress
end
