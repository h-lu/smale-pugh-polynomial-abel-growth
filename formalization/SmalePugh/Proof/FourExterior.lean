module

public import SmalePugh.Proof.ExteriorBrackets
import Mathlib.Tactic.Linarith

/-!
# Exhaustion and simplicity of the four exterior zeros
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Match
open SmalePugh.Support SmalePugh.Support.Cubic
@[expose] public section

open scoped unitInterval ContDiff
open Polynomial


variable {p : Pair} {r₀ : ℝ}

theorem roots_mass (p : Pair) : (realZeros p).encard ≤ mass p :=
  encard_le_zeros (D_analytic p)

theorem simple_sharp (h : mass p = (realZeros p).encard) (hf : mass p < ⊤)
    {r : ℝ} (hr : r ∈ realZeros p) : analyticOrderAt (D p) r = 1 := by
  let T := realZeros p \ {r}
  have hs : T ⊆ realZeros p := sdiff_subset
  have ht : T.encard < ⊤ := (encard_mono hs).trans_lt (h ▸ hf)
  have ha : AnalyticOnNhd ℝ (D p) T := fun _ hx => D_analytic _ _ (hs hx).1
  have he : T.encard ≤ zeros (D p) T := by
    have hh : {x ∈ T | D p x = 0} = T := Subset.antisymm (fun _ h => h.1)
      (fun _ h => ⟨h,(hs h).2⟩)
    simpa only [hh] using encard_le_zeros ha
  have hm : mass p = analyticOrderAt (D p) r + zeros (D p) T := by
    rw [mass,zeros_roots]
    change zeros (D p) (realZeros p) = _
    rw [zeros_split _ (singleton_subset_iff.mpr hr),zeros_single]
  apply le_antisymm
  · apply (ENat.add_le_add_iff_right ht.ne).mp
    rw [add_comm 1,show T.encard + 1 = (realZeros p).encard from encard_sdiff_singleton_add_one hr,
      ← h,hm]
    exact add_le_add le_rfl he
  exact Order.one_le_iff_pos.mpr (pos_of_ne_zero ((D_analytic p _ hr.1).analyticOrderAt_ne_zero.mpr hr.2))

theorem four_sharp (hn : ¬Center p (-1)) (ha : Alternative p r₀)
    {T : Set ℝ} (hT : T.encard = 4) (hs : T ⊆ realZeros p) (ht : ∀ r ∈ T, r₀ ≤ |r|) :
    FourOutside p r₀ := by
  have hm : mass p ≤ 4 := by
    rcases ha.2 with h|h
    · exact h
    obtain ⟨r,hr⟩ := nonempty_of_encard_ne_zero (show T.encard ≠ 0 by rw [hT]; decide)
    exact ((h.2 r (hs hr)).not_ge (ht r hr)).elim
  have he := le_antisymm ((roots_mass p).trans hm) (hT ▸ encard_mono hs)
  have he' := le_antisymm hm (he ▸ roots_mass p)
  have hfin : T.Finite := by
    by_contra h
    exact (by rw [hT]; decide : T.encard ≠ ⊤) (encard_eq_top h)
  have hEq := hfin.eq_of_subset_of_encard_le hs (he.trans hT.symm).le
  exact ⟨hn,he',he,fun r hr =>
    ⟨ht r (hEq.symm ▸ hr),simple_sharp (he'.trans he.symm) (by rw [he']; decide) hr⟩⟩

theorem outer_attain (hr : 0 < r₀) {U : Set Cubics} (hU : U ∈ 𝓝 base)
    (hu : ∀ q ∈ U, ¬Center (pair q) (-1) → Alternative (pair q) r₀) :
    ∃ q ∈ U, FourOutside (pair q) r₀ := by
  let k := Real.sqrt 2
  have hk : 0 < k := Real.sqrt_pos.mpr (by norm_num)
  have hk' : k^2 = 2 := Real.sq_sqrt (by norm_num)
  obtain ⟨S⟩ := shots hk'
  obtain ⟨R⟩ := shots (show (-k)^2 = 2 by rw [neg_sq,hk'])
  obtain ⟨q,hq,a,b,c,ha,hb,_,hc,⟨hn,x,hx,y,hy,hx',hy'⟩,_,z,hz,w,hw,hz',hw'⟩ :=
    both_brackets S R hU (div_pos hk hr)
  have hl (t : ℝ) (hp : 0 < t) (ht : t < c) : r₀ < k/t :=
    (lt_div_iff₀ hp).mpr (by rw [mul_comm]; exact (lt_div_iff₀ hr).mp (ht.trans hc))
  have hx₀ := ha.trans hx.1
  have hz₀ := ha.trans hz.1
  have hxy := hx.2.trans hy.1
  have hzw := hz.2.trans hw.1
  have h₁ := hl y (hx₀.trans hxy) hy.2
  have h₂ := hl w (hz₀.trans hzw) hw.2
  have h₃ : k/y < k/x := div_lt_div_of_pos_left hk hx₀ hxy
  have h₄ : k/w < k/z := div_lt_div_of_pos_left hk hz₀ hzw
  let T : Set ℝ := {k/x,k/y,-k/z,-k/w}
  have ht : T.encard = 4 := by
    apply encard_eq_four.mpr
    exact ⟨_,_,_,_,h₃.ne',by rw [neg_div]; linarith,by rw [neg_div]; linarith,
      by rw [neg_div]; linarith,by rw [neg_div]; linarith,by rw [neg_div,neg_div]; linarith,rfl⟩
  refine ⟨q,hq,four_sharp hn (hu q hq hn) ht ?_ ?_⟩
  · simp only [T,insert_subset_iff,singleton_subset_iff]
    exact ⟨hx',hy',hz',hw'⟩
  intro r hr'
  simp only [T,mem_insert_iff,mem_singleton_iff] at hr'
  rcases hr' with rfl|rfl|rfl|rfl
  · exact (h₁.trans h₃).le.trans (le_abs_self _)
  · exact h₁.le.trans (le_abs_self _)
  · rw [neg_div,abs_neg]; exact (h₂.trans h₄).le.trans (le_abs_self _)
  · rw [neg_div,abs_neg]; exact h₂.le.trans (le_abs_self _)

end
end SmalePugh.Proof.Match
end
