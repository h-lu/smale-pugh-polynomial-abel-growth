module

public import SmalePugh.Proof.CellBounds
import Mathlib.Tactic.Linarith

/-!
# Finite outer cuts recovering the prescribed limits at both infinities
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Kinetics
open SmalePugh.Support SmalePugh.Support.Growth
@[expose] public section


open Real

theorem limits_at_cuts {L : ℕ} (hL : 0 < L) {X : ℝ → ℝ → ℝ} {a : ℝ} {b : ℝ → ℝ}
    (h : ∀ u : ℝ, 0 < u → Tendsto (X u) atBot (𝓝 a) ∧ Tendsto (X u) atTop (𝓝 (b u))) :
    ∃ d : Cuts L, Tendsto (fun u => X u (d.value 0 u/u)) (𝓝[>] 0) (𝓝 a) ∧
      Tendsto (fun u => dist (X u (d.value L u/u)) (b u)) (𝓝[>] 0) (𝓝 0) := by
  have he (u : ℝ) (hu : 0 < u) : ∃ l r : ℝ,
      u*l ≤ -1 ∧ L ≤ u*r ∧ dist (X u l) a < u ∧ dist (X u r) (b u) < u := by
    obtain ⟨l,hl,hl'⟩ := ((eventually_le_atBot (-1/u)).and
      (Metric.tendsto_nhds.mp (h u hu).1 u hu)).exists
    obtain ⟨r,hr,hr'⟩ := ((eventually_ge_atTop (L/u)).and
      (Metric.tendsto_nhds.mp (h u hu).2 u hu)).exists
    exact ⟨l,r,by linarith [(le_div_iff₀ hu).mp hl],by linarith [(div_le_iff₀ hu).mp hr],hl',hr'⟩
  choose! l r he using he
  let d : Cuts L :=
    { value := fun k u => if k=0 then u*l u else if k=L then u*r u else k-(1:ℝ)/2
      lo := fun u hu => (he u hu).1
      hi := fun u hu => by simpa only [ite_eq_right hL.ne',ite_true] using (he u hu).2.1
      mid := fun k hk hk' u => by simp [hk.ne',hk'.ne] }
  refine ⟨d,Metric.tendsto_nhds.mpr fun ε hε => ?_,Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
  · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hε)]
      with u hu hl
    have hu' : 0 < u := hu
    change dist (X u (u*l u/u)) a < ε
    rw [mul_div_cancel_left₀ _ hu'.ne']
    exact (he u hu').2.2.1.trans hl
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hε)]
    with u hu hr
  have hu' : 0 < u := hu
  simp only [d,ite_eq_right hL.ne',ite_true,mul_div_cancel_left₀ _ hu'.ne',
    dist_zero_right,Real.norm_eq_abs,abs_of_nonneg dist_nonneg]
  exact (he u hu').2.2.2.trans hr

variable {L m J : ℕ} {w : Fin L → Letter} {first : Bool} {X : ℝ → ℝ → ℝ}
  {d : Cuts L} {z : ℝ}

theorem advance_cut (hw : GoodList m w) (hm : 0 < m)
    (hX : ∀ u : ℝ, 0 < u → ∀ t, HasDerivAt (X u)
      (quotient first (exp (X u t)) ((packed m J w u).eval t)) t)
    (i : Fin L) (hz : 0 < z)
    (hx : Tendsto (fun u => X u (d.value i.val u/u)) (𝓝[>] 0) (𝓝 (log z))) :
    Tendsto (fun u => X u (d.value (i.val+1) u/u)) (𝓝[>] 0)
      (𝓝 (log (step first (w i) z))) := by
  let V (u t : ℝ) := X u (cell w i u t)
  obtain ⟨hc,hp,_⟩ := hw i
  have hv (u : ℝ) (hu : 0 < u) (t : ℝ) : HasDerivAt (V u)
      (rate first (fun _ => (w i).1) (lifted m J w i u) t (V u t)) t := by
    have hh : HasDerivAt (cell w i u) (w i).1 t := by
      simpa only [mul_one] using! (((hasDerivAt_id' t).const_mul (w i).1).const_add (point i/u))
    have ht := (hX u hu (cell w i u t)).comp t hh
    rw [mul_comm] at ht
    exact ht
  obtain ⟨h₁,h₂⟩ := cut_limits d i hc
  obtain ⟨ρ,hρ,hρ'⟩ := cell_lower d hw i J
  have ht := cell_limit first hc hp hz h₁ h₂ (lifted_limit hm hw J i) hρ hρ'
    (X := V) (eventually_mem_nhdsWithin.mono fun u hu => trace_of_global (hv u hu) _ _)
  simpa only [V,cut_time d w i hc] using ht (by simpa only [V,cut_time d w i hc] using hx)

end
end SmalePugh.Proof.Kinetics
end
