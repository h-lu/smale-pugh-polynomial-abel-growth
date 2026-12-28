module

public import SmalePugh.Proof.HalfReturn
import Mathlib.Tactic.Linarith

/-!
# Squared reciprocal matching on both components of the complement of zero
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Match
open SmalePugh.Support SmalePugh.Support.Cubic
@[expose] public section

open scoped unitInterval ContDiff
open Polynomial


def square (k x : ℝ) := (k/x)^2/4

structure Shots (k : ℝ) where
  hk : k^2 = 2
  l : Data → ℝ
  r : Data → ℝ
  left : Half (-1) k l
  right : Half 1 k r

variable {k : ℝ}

theorem shots (hk : k^2 = 2) : Nonempty (Shots k) := by
  obtain ⟨l,hl⟩ := half_exists (Or.inl rfl) hk
  obtain ⟨r,hr⟩ := half_exists (Or.inr rfl) hk
  exact ⟨⟨hk,l,r,hl,hr⟩⟩

theorem square_analytic (k : ℝ) {x : ℝ} (hx : x ≠ 0) : AnalyticAt ℝ (square k) x :=
  ((analyticAt_const.div analyticAt_id hx).pow 2).div analyticAt_const (by norm_num)

namespace Shots
variable (S : Shots k) {q : Cubics} {y s : ℝ}

def value (z : Data) := square k (S.r z) - square k (S.l z)

include S in
theorem ne : k ≠ 0 := by
  have h := S.hk; intro e; rw [e] at h; norm_num at h

theorem analytic (hy : 0 ≤ y) : AnalyticAt ℝ S.value (base,y) :=
  ((square_analytic k (S.right.nonzero (Or.inr rfl) S.hk hy)).comp (S.right.analytic _ hy)).sub
    ((square_analytic k (S.left.nonzero (Or.inl rfl) S.hk hy)).comp (S.left.analytic _ hy))

theorem flat : Flat S.value := by
  have h' {a : ℝ} {H : Data → ℝ} (h : Half a k H) :
      Flat (fun z => square k (H z)) := by
    have he : H (base,0) ≠ 0 := h.initial ▸ S.ne
    exact flat_comp (h.analytic _ le_rfl) h.flat (g := fun z => square k z.2)
      ((square_analytic k he).comp (x := (base,H (base,0))) (f := fun z : Data => z.2) analyticAt_snd)
  filter_upwards [h' S.right,h' S.left] with v hr hl
  simpa only [sub_zero] using! hr.sub hl

theorem ref (hy : 0 ≤ y) : S.value (base,y) = 0 := by
  rw [value,S.right.reference (Or.inr rfl) S.hk hy,
    S.left.reference (Or.inl rfl) S.hk hy,sub_self]

theorem from_left (hs : s ∈ realDomain (pair q)) (hy : 0 < k/s) :
    S.l (q,k/s) = path (pair q) (-1) s 0 := by
  apply S.left.agrees _ hy
  show Solves (pair q) (-1) 0 (k/(k/s)) (path (pair q) (-1) s)
  rw [div_div_cancel₀ S.ne]
  exact follows_mono (F := velocity (pair q)) (path_solves hs)
    (Icc_subset_uIcc (by constructor <;> norm_num))

theorem from_right (hs : s ∈ realDomain (pair q)) (hy : 0 < k/ret (pair q) (-1) s) :
    S.r (q,k/ret (pair q) (-1) s) = path (pair q) (-1) s 0 := by
  apply S.right.agrees _ hy
  show Solves (pair q) 1 0 (k/(k/ret (pair q) (-1) s)) (path (pair q) (-1) s)
  rw [div_div_cancel₀ S.ne]
  apply follows_mono (F := velocity (pair q)) (reverse_solves (path_solves hs))
  rw [uIcc_comm]
  exact Icc_subset_uIcc (by constructor <;> norm_num)

theorem zero (hs : s ∈ closed (pair q) (-1)) (hy : 0 < k/s) : S.value (q,k/s) = 0 := by
  have h := S.from_right (q := q) hs.1 (by rw [hs.2]; exact hy)
  rw [hs.2] at h
  rw [value,h,S.from_left hs.1 hy,sub_self]

end Shots

end
end SmalePugh.Proof.Match
end
