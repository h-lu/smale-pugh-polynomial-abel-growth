module

public import SmalePugh.Proof.DiscParity
public import SmalePugh.Proof.ExteriorCount
public import SmalePugh.Proof.InteriorCircle
import Mathlib.Tactic.Linarith

/-!
# The multiplicity alternative along every transverse direction
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Match
open SmalePugh.Support SmalePugh.Support.Cubic
@[expose] public section

open scoped unitInterval ContDiff
open Polynomial


variable {r r₀ k : ℝ} {q : Pair} {v : Dir} {n : ℕ∞}

theorem even_alternative (hr : 0 < r) (hr₀ : r < r₀) (he : Extension q r)
    (hd : zeros (DC q) (disc r) = 8) (ho : exterior q r ≤ 0)
    (hn : ¬Center q (-1)) : Alternative q r₀ := by
  have hh : ∀ s ∈ realZeros q, |s| ≤ r := by
    intro s hs
    by_contra! h
    have hx : analyticOrderAt (D q) s ≤ exterior q r :=
      order_le_zeros _ (show s ∈ {s ∈ realDomain q | r < |s|} from ⟨hs.1,h⟩)
    exact ((D_analytic q _ hs.1).analyticOrderAt_ne_zero.mpr hs.2) (le_zero_iff.mp (hx.trans ho))
  have hm : mass q = zeros (D q) {s ∈ realDomain q | |s| ≤ r} :=
    zeros_on (fun _ h => h.1) (fun s hs hx => ⟨hs,hh s ⟨hs,hx⟩⟩)
  obtain ⟨t,ht⟩ := (parity q r hr he hn).2
  rw [hd,← hm] at ht
  have hf : mass q < ⊤ := (le_self_add.trans_eq ht.symm).trans_lt (by decide)
  obtain ⟨m,hM⟩ := ENat.ne_top_iff_exists.mp hf.ne
  rw [← hM] at ht
  have he' : 8 = m + 2*t := by exact_mod_cast ht
  refine ⟨D_analytic _,?_⟩
  by_cases hl : m ≤ 4
  · left; rw [← hM]; exact_mod_cast hl
  right
  refine ⟨?_,fun s hs => (hh s hs).trans_lt hr₀⟩
  rw [← hM]
  exact_mod_cast (show m = 6 ∨ m = 8 by omega)

def Good (v : Dir) (r₀ : ℝ) : Prop :=
  ∀ᶠ p in 𝓝 (pin v), p.2 ≠ 0 → ¬Center (pair (coords p)) (-1) →
    Alternative (pair (coords p)) r₀

theorem Outer.conclude {S : Shots k} {R : Shots (-k)}
    (h : Outer S R v n) (hk : 0 < k) (hr₀ : 0 < r₀)
    (hi : innerOrder v + n ≤ 4 ∨ innerOrder v = 8 ∧ n = 0) :
    Good v r₀ := by
  have hf : innerOrder v ≠ ⊤ := by
    rcases hi with hi|hi
    · exact ((le_self_add.trans hi).trans_lt (show (4:ℕ∞) < ⊤ by decide)).ne
    · rw [hi.1]; decide
  have ht : Tendsto (fun T => k/T) atTop (𝓝[>] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.div_atTop tendsto_id,
      (eventually_gt_atTop 0).mono (fun T hT => div_pos hk hT)⟩
  obtain ⟨T,hT,he,ho⟩ := ((ht.eventually (eventually_mem_set.mpr (Ioo_mem_nhdsGT hr₀))).and
    ((ht.eventually (interior_circle hf)).and (h.exterior_bound hk))).exists
  filter_upwards [he,ho] with p hp hq hd hn
  obtain ⟨ha,he'⟩ := hp hd
  rcases hi with hi|⟨h₈,h₀⟩
  · refine ⟨D_analytic _,Or.inl ((mass_le_joined ha).trans ?_)⟩
    rw [extension_mass,he']
    exact (add_le_add le_rfl (hq hd)).trans hi
  exact even_alternative hT.1 hT.2 ha (he'.trans h₈) ((hq hd).trans_eq h₀) hn

theorem alternative_direction (hr₀ : 0 < r₀) (hv : v ≠ 0) (hp : 0 ≤ v.2 0) :
    Good v r₀ := by
  have hk : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hk' := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  obtain ⟨S⟩ := shots hk'
  obtain ⟨R⟩ := shots (show (-Real.sqrt 2)^2 = 2 by rw [neg_sq,hk'])
  rcases hp.eq_or_lt with hb|hb
  · have h₀ := hb.symm
    by_cases h : v.1 = 0
    · have hn : v.2 ≠ 0 := fun e => hv (Prod.ext h e)
      by_cases hu : v.2 1 = 0
      · have hg : v.2 2 ≠ 0 := by
          intro e
          apply hn
          funext i
          fin_cases i
          · exact h₀
          · exact hu
          · exact e
        exact (outer_pure S R hg h h₀ hu).conclude hk hr₀
          (Or.inr ⟨inner_eight h₀ h hu hg,rfl⟩)
      exact (outer_two S R hn h h₀).conclude hk hr₀
        (Or.inl ((add_le_add (inner_two h₀ h hu) le_rfl).trans (by decide)))
    have hout : Outer S R v 3 := by
      by_cases hn : v.2 = 0
      · exact outer_empty S R h hn
      exact outer_zero S R hn h₀
    exact hout.conclude hk hr₀
      (Or.inl ((add_le_add (inner_one h₀ h) le_rfl).trans (by decide)))
  exact (outer_positive S R hb).conclude hk hr₀
    (Or.inl ((add_le_add (inner_zero hb.ne') le_rfl).trans (by decide)))

end
end SmalePugh.Proof.Match
end
