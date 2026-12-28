module

public import SmalePugh.Proof.SiteInsertion
import Mathlib.Tactic.Linarith

/-!
# Stable contact at a marked time for a vanishing family of insertions
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Nodes
open SmalePugh.Support SmalePugh.Support.Growth
@[expose] public section


open Gaps Polynomial Kinetics

variable {α : Type} {l : Filter α} {s : Sites} {m : ℕ}
  {V : α → Tag → Polynomial ℝ} {D : α → Polynomial ℝ} {t : α → ℝ} {x y : ℝ}

theorem inserted_limit (s : Sites) (m : ℕ) (ht : Tendsto t l (𝓝 x))
    (hd : Tendsto (fun i => (D i).eval (t i)) l (𝓝 y))
    (hv : ∀ j, Tendsto (fun i => (V i j).eval (t i)) l (𝓝 0)) :
    Tendsto (fun i => (insertAt s m (D i) (V i)).eval (t i)) l
      (𝓝 ((baseShape s m).eval x * y)) := by
  simp only [insertAt,eval_add,eval_finsetSum,eval_mul]
  have hb := (((baseShape s m).continuous.tendsto x).comp ht).mul hd
  rw [← add_zero ((baseShape s m).eval x * y),← Finset.sum_const_zero (s := Finset.univ (α := Tag))]
  apply hb.add
  apply tendsto_finsetSum
  intro j _
  simpa only [mul_zero] using! ((((basis s m j).continuous.tendsto x).comp ht).mul (hv j))

def Contact (c : ℝ) (m : ℕ) (P V : ℝ → ℝ → ℝ) : Prop :=
  ∃ (E : ℝ → ℝ → ℝ) (a : ℝ), 0 < a ∧ Tendsto (Function.uncurry E) (approach c) (𝓝 a) ∧
    ∀ᶠ δ in pointFilter, ∀ t, P δ t = V δ t + (t-c)^(2*m)*E δ t

theorem inserted_contact {D : ℝ → Polynomial ℝ} {V : ℝ → Tag → Polynomial ℝ}
    (s : Sites) (m : ℕ) (i : Tag) (hy : 0 < y)
    (hd : Tendsto (fun z : ℝ × ℝ => (D z.1).eval z.2) (approach (s.x i)) (𝓝 y))
    (hv : ∀ j, Tendsto (fun z : ℝ × ℝ => (V z.1 j).eval z.2) (approach (s.x i)) (𝓝 0)) :
    Contact (s.x i) m (fun δ => (insertAt s m (D δ) (V δ)).eval) (fun δ => (V δ i).eval) := by
  obtain ⟨T,W,hT,h⟩ := insertion_formula s m i
  let E := fun δ => T * D δ + ∑ j, W j * V δ j
  refine ⟨fun δ => (E δ).eval,_,mul_pos hT hy,?_,Eventually.of_forall fun δ t => ?_⟩
  · simp only [E,eval_add,eval_finsetSum,eval_mul]
    have ht := ((T.continuous.tendsto _).comp (local_time (s.x i))).mul hd
    rw [← add_zero (T.eval (s.x i) * y),← Finset.sum_const_zero (s := Finset.univ (α := Tag))]
    apply ht.add
    apply tendsto_finsetSum
    intro j _
    simpa only [mul_zero] using!
      ((((W j).continuous.tendsto _).comp (local_time (s.x i))).mul (hv j))
  dsimp only; rw [h,eval_add,eval_mul,eval_pow,eval_sub,eval_X,eval_C]

theorem Contact.replace {P V U W : ℝ → ℝ → ℝ} (h : Contact x m P V)
    (he : ∀ᶠ δ in pointFilter, ∀ t, U δ t - W δ t = P δ t - V δ t) :
    Contact x m U W := by
  obtain ⟨E,a,ha,ht,hh⟩ := h
  refine ⟨E,a,ha,ht,?_⟩
  filter_upwards [hh,he] with δ hδ he' t
  linarith [hδ t,he' t]

end
end SmalePugh.Proof.Nodes
end
