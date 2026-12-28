module

public import SmalePugh.Proof.ProfileField
public import SmalePugh.Proof.AnalyticDivision
import Mathlib.Tactic.Linarith

/-!
# Analytic solution and its velocity at zero speed
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Kinetics
open SmalePugh.Support SmalePugh.Support.Growth
@[expose] public section


open scoped ContDiff

def driving (first : Bool) (j q : ℕ) (p : Point) := p.1.1 • velocity first j q p

def finish (X : Path) := Arc.J X (Arc.final (-1) 1)

def profile (j q : ℕ) (b v : ℝ) := v^q + b*v^(j-1)

structure Response (first : Bool) (j q : ℕ) where
  V : ℝ × ℝ → Path
  analytic : AnalyticAt ℝ V (0,0)
  base : ∀ᶠ b : ℝ in 𝓝 0, ∀ t : Time,
    V (0,b) t = compactRHS first q (form j q b) t 1
  motion : ∀ᶠ p : ℝ × ℝ in 𝓝 (0,0),
    ClosedMotion first p.1 (profile j q p.2) 1 (1+p.1*finish (V p))

variable {j q : ℕ} {first : Bool}

theorem solve_start (hq : 2 ≤ q) (he : Even q) (first : Bool) (j : ℕ) :
    ∃ X : ℝ × ℝ → Path, AnalyticAt ℝ X (0,0) ∧ X (0,0) = 1 ∧
      ∀ᶠ p : ℝ × ℝ in 𝓝 (0,0), X p (Arc.initial (-1) 1) = 1 ∧
        Arc.Rate (X p) (driving first j q (p,X p)) := by
  have hf : AnalyticAt ℝ (driving first j q) start :=
    (analyticAt_fst.comp analyticAt_fst).smul (analytic_velocity hq he first j)
  have h₀ : (fun X : Path => driving first j q ((0,0),X)) = fun _ => 0 :=
    funext fun _ => by simp [driving]
  have hd (Y : Path) : fderiv ℝ (fun X : Path => driving first j q ((0,0),X)) 1 Y =
      (0:Path)*Y := by rw [h₀]; simp
  have ha : ContDiffAt ℝ ω (driving first j q) ((0,0),1) := hf.contDiffAt
  obtain ⟨X,hX,hx,hu⟩ := Arc.solve_local (r := fun _ => (1:ℝ)) (by simp) ha contDiffAt_const
    hd rfl (by simp only [driving,zero_smul]; rw [show (1:Path) = Arc.const (-1) 1 1 by ext; simp]; exact Arc.rate_const (a := -1) (b := 1) (1:ℝ))
  exact ⟨X,hX.analyticAt,hx,hu⟩

theorem response_exists (hq : 2 ≤ q) (he : Even q) (hj : j < q) (first : Bool) :
    Nonempty (Response first j q) := by
  obtain ⟨X,hX,hx,hu⟩ := solve_start hq he first j
  let g := fun p : ℝ × ℝ => (p,X p)
  have hg : AnalyticAt ℝ g (0,0) := analyticAt_id.prod hX
  have hg₀ : g (0,0) = start := by simp [g,hx,start]
  have hvel := analytic_velocity hq he first j
  have hd := analytic_div hq he first j
  have hp := start_pos hq he first j
  rw [← hg₀] at hvel hd hp
  have ht := hg.continuousAt.eventually (inverse_near hd.continuousAt hp)
  have hy : ∀ᶠ p : ℝ × ℝ in 𝓝 (0,0), ∀ t, 0 < X p t :=
    hX.continuousAt.eventually (by rw [hx]; exact Arc.eventually_positive)
  refine ⟨velocity first j q ∘ g,hvel.comp hg,?_,?_⟩
  · have hb : Tendsto (fun b : ℝ => ((0:ℝ),b)) (𝓝 0) (𝓝 (0,0)) :=
      continuous_const.prodMk continuous_id |>.tendsto _
    filter_upwards [hb.eventually hu,hb.eventually ht] with b hh hk t
    have h₀ : X (0,b) t = 1 := by
      have he' := hh.2.integral t
      simp only [driving,zero_smul,map_zero,ContinuousMap.zero_apply,hh.1] at he'
      exact sub_eq_zero.mp he'.symm
    rw [Function.comp_apply,velocity_apply hk]
    exact congrArg (compactRHS first q (form j q b) t) h₀
  filter_upwards [hu,ht,hy] with p hh hk hv
  refine ⟨Arc.out (X p),by rw [Arc.out_initial,hh.1],?_,(Arc.continuous_out _).continuousOn,
    fun t h => ?_⟩
  · have ht := hh.2.integral (Arc.final (-1) 1)
    rw [driving,map_smul,ContinuousMap.smul_apply,smul_eq_mul,hh.1] at ht
    rw [Arc.out_final,finish,Function.comp_apply]
    exact (eq_add_of_sub_eq' ht.symm)
  have ht : t ∈ uIcc (-1:ℝ) 1 := by
    rw [uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)]
    exact Ioo_subset_Icc_self h
  have hN : uIcc (-1:ℝ) 1 ∈ 𝓝 t := by
    rw [uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)]
    exact Icc_mem_nhds h.1 h.2
  have hl := (hh.2 t ht).hasDerivAt hN
  have hk' : IsUnit (pathDiv first j q (p,X p)) := hk
  rw [Arc.out_mem (driving _ _ _ _) ht,driving,ContinuousMap.smul_apply,smul_eq_mul,
    velocity_apply hk',compactRHS_eq (Q := profile j q p.2) hq h (profile_form hj p.2 h)
      (hv ⟨t,ht⟩)] at hl
  rw [Arc.out_mem _ ht]
  exact ⟨hv _,hl⟩

end
end SmalePugh.Proof.Kinetics
end
