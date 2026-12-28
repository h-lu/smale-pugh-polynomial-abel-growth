module

public import SmalePugh.Proof.ShotDomain
public import SmalePugh.Proof.Deflation
import Mathlib.Tactic.Linarith

/-!
# Simultaneous persistence of finitely many hyperbolic solutions
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Generic
open SmalePugh.Support SmalePugh.Support.Growth
@[expose] public section


variable {p : ℝ → Pair} {x s z : ℝ}

theorem Family.persist (h : Family p) (hx : Hyperbolic (p s) 0 x) :
    ∃ w : ℝ → ℝ, Tendsto w (𝓝 s) (𝓝 x) ∧ ∀ᶠ v in 𝓝 s, Hyperbolic (p v) 0 (w v) := by
  obtain ⟨hc,d,hn,hd⟩ := hx
  let g := fun v (y : ℝ) => ret (p v) 0 y - y
  have ha : AnalyticAt ℝ (Function.uncurry g) (s,x) :=
    (h.analytic hc.1).comp (f := fun w : ℝ × ℝ => w.swap) (x := (s,x)) (analyticAt_snd.prod analyticAt_fst)
  have h₁ : deriv (g s) x ≠ 0 := by
    exact fun e => (sub_ne_zero.mpr hn) ((hd.sub (hasDerivAt_id' x)).deriv.symm.trans e)
  obtain ⟨w,hw,he,_,hg⟩ := Weight.one_section ha (sub_eq_zero.mpr hc.2) h₁
  have ht : Tendsto w (𝓝 s) (𝓝 x) := he ▸ hw.tendsto
  refine ⟨w,ht,?_⟩
  filter_upwards [hg,(tendsto_id.prodMk_nhds ht).eventually (h.full_near hc.1)]
    with v hv hu
  have hu' : w v ∈ domain (p v) 0 := hu
  have hd' := (analytic_ret hu').differentiableAt.hasDerivAt
  have hg' : HasDerivAt (g v) (deriv (ret (p v) 0) (w v) - 1) (w v) :=
    hd'.sub (hasDerivAt_id' _)
  have hn' := ((analytic_simple ((analytic_ret hu').sub analyticAt_id)).mp hv.2).2
  exact ⟨⟨hu',sub_eq_zero.mp hv.1⟩,_,fun e => hn' (hg'.deriv.trans (sub_eq_zero.mpr e)),hd'⟩

def picked (p : Pair) (U : Set ℝ) := {x ∈ U | Hyperbolic p 0 x}

theorem Family.picked (h : Family p) {N : ℕ} {U : Set ℝ} (hu : IsOpen U)
    (hn : (N:ℕ∞) ≤ (picked (p s) U).encard) :
    ∀ᶠ v in 𝓝 s, (N:ℕ∞) ≤ (picked (p v) U).encard := by
  obtain ⟨x,hx,hi⟩ := (le_encard_iff_exists_fin_injective _ _).mp hn
  choose w hw he using fun i => h.persist (hx i).2
  have hin : ∀ᶠ v in 𝓝 s, ∀ i j, w i v = w j v → i = j := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ _ => hij
    exact ((hw i).sub (hw j)).eventually (eventually_ne_nhds
      (sub_ne_zero.mpr (hi.ne hij))) |>.mono fun _ h' e => False.elim (h' (sub_eq_zero.mpr e))
  have hm := eventually_all.mpr fun i => (he i).and ((hw i).eventually (hu.eventually_mem (hx i).1))
  filter_upwards [hin,hm] with v hi' hm'
  exact (le_encard_iff_exists_fin_injective _ _).mpr
    ⟨fun i => w i v,fun i => ⟨(hm' i).2,(hm' i).1⟩,fun i j => hi' i j⟩

theorem picked_below {q : Pair} (hz : z ∈ closed q 0) :
    picked q (Ioo 0 z) = below q z := by
  ext x
  constructor
  · rintro ⟨⟨hp,hl⟩,hx⟩
    exact ⟨⟨by rwa [one_mul],hx⟩,fun t ht =>
      strict_path_order hx.1.1 hz.1 hl (Icc_subset_uIcc ht)⟩
  · rintro ⟨⟨hp,hx⟩,hl⟩
    have hh := hl 0 (left_mem_Icc.mpr zero_le_one)
    rw [path_initial hx.1.1,path_initial hz.1] at hh
    exact ⟨⟨by rwa [one_mul] at hp,hh⟩,hx⟩

theorem picked_negative (q : Pair) : picked q (Iio 0) = branch q (-1) := by
  ext x
  simp [picked,branch]

end
end SmalePugh.Proof.Generic
end
