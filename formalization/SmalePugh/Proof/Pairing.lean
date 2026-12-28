module

public import SmalePugh.Proof.PairSelection
import Mathlib.Tactic.Linarith

/-!
# Perfect pairings with arbitrary symmetric weights
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Fusion
open SmalePugh.Support.Growth
@[expose] public section


open Multiset
open scoped Classical

variable {α R : Type} [DecidableEq α] [CommSemiring R]

/-- Sum over all perfect pairings, with repeated entries distinguished. -/
def wick (w : α → α → R) (s : Multiset α) : R :=
  s.strongInductionOn (p := fun _ => R) fun m ih =>
    if h : ∃ x, x ∈ m then
      draw (m.erase h.choose)
        (fun y r => w h.choose y * if hr : r < m then ih r hr else 0)
    else 1

@[simp] theorem wick_empty (w : α → α → R) : wick w 0 = 1 := by
  rw [wick, strongInductionOn_eq]
  simp

theorem wick_pick (w : α → α → R) (m : Multiset α) (h : ∃ x, x ∈ m) :
    wick w m = draw (m.erase h.choose) (fun y r => w h.choose y * wick w r) := by
  unfold wick
  rw [strongInductionOn_eq, dite_eq_left h]
  apply draw_congr
  intro y r hr
  have hrm : r < m := by
    have he := cons_erase h.choose_spec
    rw [hr] at he
    conv_rhs => rw [← he]
    exact (lt_cons_self _ y).trans (lt_cons_self _ h.choose)
  rw [dite_eq_left hrm]

theorem wick_cons {w : α → α → R} (hw : ∀ a b, w a b = w b a) (x : α) (m : Multiset α) :
    wick w (x ::ₘ m) = draw m (fun y r => w x y * wick w r) := by
  induction m using Multiset.strongInductionOn generalizing x with
  | _ m ih =>
    have h : ∃ y, y ∈ x ::ₘ m := ⟨x, mem_cons_self _ _⟩
    rw [wick_pick w _ h]
    generalize hy : h.choose = y
    have hy' : y ∈ x ::ₘ m := hy ▸ h.choose_spec
    rcases mem_cons.mp hy' with rfl | hym
    · rw [erase_cons_head]
    by_cases hxy : x = y
    · rw [← hxy, erase_cons_head]
    rw [erase_cons_tail m hxy]
    obtain ⟨s,hs⟩ := exists_cons_of_mem hym
    subst m
    rw [erase_cons_head, draw_cons, draw_cons y s (fun z r => w x z * wick w r), hw x y]
    congr 1
    have he (a b : α) :
        draw s (fun z r => w a z * wick w (b ::ₘ r)) =
        draw s (fun z r => draw r (fun u l => w a z * (w b u * wick w l))) := by
      apply draw_congr
      intro z r hr
      have hlt : r < y ::ₘ s := lt_trans (by rw [hr]; exact lt_cons_self _ _) (lt_cons_self s y)
      rw [ih r hlt b, mul_draw]
    rw [he y x, he x y, draw_swap s (fun z u l => w y z * (w x u * wick w l))]
    apply draw_congr
    intro z r _
    apply draw_congr
    intro u l _
    exact mul_left_comm _ _ _

end
end SmalePugh.Proof.Fusion
end
