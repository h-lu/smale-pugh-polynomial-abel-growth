module

public import SmalePugh.Proof.EqualEndpoints
public import SmalePugh.Proof.CubeResidual
import Mathlib.Tactic.Linarith

/-!
# Three independent adjustments of the limiting negative reference
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Nodes
open SmalePugh.Support SmalePugh.Support.Growth
@[expose] public section


open Gaps Polynomial Kinetics Real

abbrev Knobs := Cube.Vec (Option Bool)

variable {s : Sites} {g : Polynomial ℝ} {m : ℕ} {y : Bool → ℝ}

theorem Marks.background (h : Marks g s y) :
    ∃ k : ℕ, ∀ᶠ m in atTop,
      ∃ B : Background g s m, B.D.natDegree ≤ m*k+1 ∧ B.E.natDegree ≤ m*k+1 := by
  obtain ⟨a,k,ha,hh⟩ := h.select
  refine ⟨k,hh.mono fun _ ⟨_,_,hp,hq,hd,he,hs⟩ => adjusted hp hq ha hd he hs⟩

namespace Background
variable (b : Background g s m)

def H (p : Knobs) := baseShape s m * (b.D + C (p none)*b.E)

def ideal (p : Knobs) (t : ℝ) := -b.a + 2*mass g (b.H p) t

def level (p : Knobs) (j : Bool) := -2*(b.ideal p (s.x (false,j))+p (some j))

def R (p : Knobs) (j : Bool) := √(b.level p j)

theorem ends_H (p : Knobs) : (b.H p).eval 0 = (b.H p).eval 1 := by
  simpa only [H,eval_mul,eval_add,b.zero.1,b.zero.2,mul_zero,add_zero] using b.ends

theorem H_zero : b.H 0 = baseShape s m * b.D := by simp [H]

theorem H_cont : Continuous (fun z : Knobs × ℝ => (b.H z.1).eval z.2) := by
  simp only [H,eval_mul,eval_add,eval_C]
  fun_prop

theorem limit_H {α : Type} {l : Filter α} {p : α → Knobs} {v : Knobs}
    {x : α → ℝ} {t : ℝ} (hp : Tendsto p l (𝓝 v)) (hx : Tendsto x l (𝓝 t)) :
    Tendsto (fun i => (b.H (p i)).eval (x i)) l (𝓝 ((b.H v).eval t)) :=
  (b.H_cont.tendsto _).comp (hp.prodMk_nhds hx)

theorem nn_H : ∀ᶠ p in 𝓝 (0:Knobs), ∀ t ∈ unitSeg, 0 ≤ (b.H p).eval t := by
  have hu : ∀ᶠ p in 𝓝 (0:Knobs), ∀ t ∈ unitSeg, 0 < b.D.eval t + p none*b.E.eval t := by
    apply filter_uniform isCompact_Icc
    intro t ht
    have hc : Continuous (fun z : Knobs × ℝ => b.D.eval z.2 + z.1 none*b.E.eval z.2) := by
      fun_prop
    rw [← nhds_prod_eq]
    exact (hc.tendsto _).eventually (lt_mem_nhds (by simpa using b.pos t ht))
  filter_upwards [hu] with p hp t ht
  simp only [H,baseShape,eval_mul,eval_pow,eval_C,eval_add,pow_mul]
  exact mul_nonneg (pow_nonneg (sq_nonneg _) _) (hp _ ht).le

theorem positive_H {t : ℝ} (ht : t ∈ unitSeg) (hn : ∀ i, t ≠ s.x i) :
    0 < (b.H 0).eval t := by
  rw [b.H_zero,eval_mul]
  exact mul_pos (baseShape_pos _ hn) (b.pos _ ht)

theorem mass_H (p : Knobs) (t : ℝ) :
    mass g (b.H p) t = mass g (baseShape s m*b.D) t + p none*mass g (baseShape s m*b.E) t := by
  rw [H,mul_add,mul_left_comm (baseShape s m) (C _),mass_add,mass_scale]

theorem mass_one (p : Knobs) : 2 * mass g (b.H p) 1 = -p none := by
  rw [b.mass_H,b.balanced,b.slope]
  ring

theorem ideal_start (p : Knobs) : b.ideal p 0 = -b.a := by simp [ideal,mass]

theorem ideal_deriv (p : Knobs) (t : ℝ) :
    HasDerivAt (b.ideal p) (2*(g.eval t * (b.H p).eval t)) t :=
  ((mass_deriv g (b.H p) t).const_mul 2).const_add _

theorem level_cont (j : Bool) : Continuous (fun p => b.level p j) := by
  simp only [level,ideal,b.mass_H]
  fun_prop

theorem level_pos (j : Bool) : 0 < b.level 0 j := by
  have hh := b.sign (false,j)
  simp only [level,ideal,Pi.zero_apply,b.H_zero,add_zero]
  simp only [sgn,Bool.false_eq_true,ite_false] at hh
  linarith

theorem ideal_pos (j : Bool) : 0 < b.ideal 0 (s.x (true,j)) := by
  simpa only [ideal,b.H_zero,sgn,ite_true,one_mul] using b.sign (true,j)

theorem R_cont (j : Bool) : Continuous (fun p => b.R p j) := (b.level_cont j).sqrt

theorem R_pos (j : Bool) : 0 < b.R 0 j := sqrt_pos_of_pos (b.level_pos j)

theorem admissible : ∀ᶠ p in 𝓝 (0:Knobs),
    (∀ t ∈ unitSeg, 0 ≤ (b.H p).eval t) ∧ ∀ j, 0 < b.level p j :=
  b.nn_H.and (eventually_all.mpr fun j =>
    ((b.level_cont j).tendsto _).eventually (lt_mem_nhds (b.level_pos j)))
end Background

end
end SmalePugh.Proof.Nodes
end
