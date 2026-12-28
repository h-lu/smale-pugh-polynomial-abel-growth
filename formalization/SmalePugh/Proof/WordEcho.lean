module

public import SmalePugh.Proof.WordAction
import Mathlib.Tactic.Linarith

/-!
# Cancelling a difference by successive doublings of two forward motions
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Fusion
open SmalePugh.Support.Growth
@[expose] public section


/-- Suffixes after n+1 doublings, with the initial words left outside. -/
def suffix {M : Type} (op : M → M → M) (D E : M) : ℕ → M × M
  | 0 => (E,D)
  | n+1 =>
    let w := suffix op D E n
    (op w.1 (op E w.2),op w.2 (op D w.1))

theorem suffix_rel {M N : Type} {op : M → M → M} {op' : N → N → N} {R : M → N → Prop}
    (hop : ∀ {x y u v}, R x u → R y v → R (op x y) (op' u v))
    {D E : M} {D' E' : N} (h : R D D') (k : R E E') (n : ℕ) :
    R (suffix op D E n).1 (suffix op' D' E' n).1 ∧
    R (suffix op D E n).2 (suffix op' D' E' n).2 := by
  induction n with
  | zero => exact ⟨k,h⟩
  | succ n ih => exact ⟨hop ih.1 (hop k ih.2),hop ih.2 (hop h ih.1)⟩

variable {z : ℝ} {p s : ℕ} {D E U V A B X Y : GermFn} {f g : ℝ → ℝ}

theorem doubled (h : Head z p f (D-E)) (d : Motion z D) (e : Motion z E) :
    ∃ g, Head z (p+1) g (act D E - act E D) :=
  (show Head z p 0 (act D E - act E D) by simpa using h.concat d e e h.swap).raise

theorem suffix_head (h : Head z p f (D-E)) (d : Motion z D) (e : Motion z E) (n : ℕ) :
    let w := suffix act D E n
    Motion z w.1 ∧ Motion z w.2 ∧ Head z p (-f) (w.1-w.2) ∧
      ∃ g, Head z (p+n+1) g (act D w.1 - act E w.2) := by
  induction n with
  | zero => exact ⟨e,d,h.swap,doubled h d e⟩
  | succ n ih =>
    let w := suffix act D E n
    obtain ⟨x,y,hxy,g,hg⟩ := ih
    have hx := d.act x
    have hy := e.act y
    have hn := hg.swap.lower (show p < p+n+1 by omega)
    have ht := hxy.concat x y hy hn
    rw [add_zero] at ht
    exact ⟨x.act hy,y.act hx,ht,doubled hg hx hy⟩

theorem change_head (u : Motion z U) (v : Motion z V) (a : Motion z A) (b : Motion z B)
    (x : Motion z X) (h : Head z p f (U-V)) (k : Head z s g (A-B))
    (l : Head z p (-f) (X-Y))
    (hc : Head z (p+s) 0 (act U (act B X) - act V (act B Y))) :
    Head z (p+s) (lie f g) (act U (act A X) - act V (act A Y)) := by
  have hh := h.subst u v (k.follow a b x)
  have hk := (k.subst a b l).post v
  rw [Nat.add_comm s p] at hk
  have he : f * deriv g + g * deriv (-f) + 0 = lie f g := by
    ext t
    simp only [add_zero,Pi.zero_apply,Pi.add_apply,Pi.mul_apply,lie]
    rw [deriv.neg,sub_eq_add_neg,mul_neg]
  have he' : act U (act A X - act B X) - act V (act A X - act B X) +
      act V (act A (X-Y) - act B (X-Y)) + (act U (act B X) - act V (act B Y)) =
      act U (act A X) - act V (act A Y) := by
    funext w
    simp only [Pi.add_apply,Pi.sub_apply,act]
    ring
  rw [← he,← he']
  exact (hh.add hk).add hc

theorem bracket_head (u : Motion z U) (v : Motion z V) (a : Motion z A) (b : Motion z B)
    (h : Head z p f (U-V)) (k : Head z s g (A-B)) :
    let w := suffix act (act U B) (act V B) s
    Head z (p+s) (lie f g) (act U (act A w.1) - act V (act A w.2)) := by
  obtain ⟨x,_,l,_,hc⟩ := suffix_head (h.follow u v b) (u.act b) (v.act b) s
  exact change_head u v a b x h k l (hc.lower (Nat.lt_succ_self _))

end
end SmalePugh.Proof.Fusion
end
