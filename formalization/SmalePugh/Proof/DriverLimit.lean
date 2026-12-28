module

public import SmalePugh.Proof.LensDriver

/-!
# Stability of the direction and convergence of the angular equation

The auxiliary ratio q lies in a compact interval. Even if several limits
are possible, each of them gives a positive denominator and the same
height velocity.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Lens.Frame
open Support Support.Lens Support.Flow
@[expose] public section

variable (A : Frame) {b s κ : ℝ}

theorem ratio_spec (s : ℝ) (hb : b ∈ Ico 0 (peak A.α)) :
    A.ratio s b ∈ Icc (0:ℝ) 1 ∧
      (point A.α s b).2 = k (point A.α s b).1 * A.ratio s b := by
  rcases hb.1.eq_or_lt with he | he
  · subst b
    simp only [ratio,point_zero A.positive]
    obtain ⟨hz,hs⟩ := edge_bounds s
    rcases (hz.trans hs).eq_or_lt with h | h
    · rw [← h,show edgeZ s = 0 by linarith]
      simp
    exact ⟨⟨div_nonneg hz h.le,(div_le_one h).mpr hs⟩,(mul_div_cancel₀ _ h.ne').symm⟩
  have hi := point_inside A.positive s ⟨he,hb.2⟩
  exact ⟨Ioo_subset_Icc_self hi.ratio,hi.eq_ratio⟩

abbrev Input := (Plane × ℝ × ℝ × ℝ) × ℝ

def good (U : Set ℝ) (z : Input) : Prop :=
  z.1.1.2 = k z.1.1.1 * z.2 →
    0 < A.denominator z.1.1 z.2 z.1.2.1 ∧
    z.1.2.2.2^2 * sweep A.α z.1.2.2.1 * A.numerator z.1.1 z.2 z.1.2.1 /
      A.denominator z.1.1 z.2 z.1.2.1 ∈ U

theorem good_near (hc : b ∈ Ico 0 (peak A.α)) (hb : b = 0 ∨ κ = 0)
    (hn : 1-κ*A.M ≠ 0) (U : Set ℝ) (hU : U ∈ 𝓝 (A.drive s b κ))
    {q : ℝ} (hq : q ∈ Icc (0:ℝ) 1) :
    ∀ᶠ z in 𝓝 ((point A.α s b,κ,s,radius A.α s b),q), A.good U z := by
  let x := point A.α s b
  let a : Input := ((x,κ,s,radius A.α s b),q)
  change ∀ᶠ z in 𝓝 a, A.good U z
  by_cases he : x.2 = k x.1*q
  · have hpos := A.denom_pos hc hb hq (s := s) he
    let B := fun z : Input => (z.1.1,z.2,z.1.2.1)
    have hcB : ContinuousAt B a := by unfold B; fun_prop
    have hN := ((A.aux_cont x q hn).1).comp (x := a) (f := B) hcB
    have hD := ((A.aux_cont x q hn).2).comp (x := a) (f := B) hcB
    let V := fun z : Input => z.1.2.2.2^2 * sweep A.α z.1.2.2.1
    have hv : ContinuousAt V a := by unfold V; fun_prop
    have hv' := (hv.mul hN).div hD hpos.ne'
    have hU' : U ∈ 𝓝 (V a * A.numerator x q κ / A.denominator x q κ) := by
      change U ∈ 𝓝 (radius A.α s b^2*sweep A.α s*A.numerator (point A.α s b) q κ /
        A.denominator (point A.α s b) q κ)
      rwa [A.drive_aux hc he]
    filter_upwards [hD.tendsto (lt_mem_nhds hpos),hv'.tendsto hU'] with z hz hz'
    exact fun _ => ⟨hz,hz'⟩
  · have ho : IsOpen {z : Input | z.1.1.2 ≠ k z.1.1.1 * z.2} :=
      isOpen_ne_fun (by fun_prop) (by unfold k; fun_prop)
    filter_upwards [ho.mem_nhds (x := a) he] with z hz
    exact fun h => (hz h).elim

theorem drive_limit {ι : Type} {l : Filter ι} {S B K : ι → ℝ}
    (hs : Tendsto S l (𝓝 s)) (hc : Tendsto B l (𝓝 b)) (hk : Tendsto K l (𝓝 κ))
    (hB : ∀ᶠ i in l, B i ∈ Ico 0 (peak A.α))
    (hm : b ∈ Ico 0 (peak A.α)) (hb : b = 0 ∨ κ = 0) (hn : 1-κ*A.M ≠ 0) :
    (∀ᶠ i in l, 0 < A.den (S i) (B i) (K i)) ∧
      Tendsto (fun i => A.drive (S i) (B i) (K i)) l (𝓝 (A.drive s b κ)) := by
  have ht : Tendsto (fun i => (S i,B i)) l (𝓝[univ ×ˢ Icc 0 (peak A.α)] (s,b)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hs.prodMk_nhds hc,
      hB.mono fun _ h => ⟨trivial,Ico_subset_Icc_self h⟩⟩
  have hu : (s,b) ∈ univ ×ˢ Icc 0 (peak A.α) := ⟨trivial,Ico_subset_Icc_self hm⟩
  have hr := (radius_cont A.positive _ hu).tendsto.comp ht
  have hx := (point_cont A.positive _ hu).tendsto.comp ht
  have hv := hx.prodMk_nhds (hk.prodMk_nhds (hs.prodMk_nhds hr))
  have he (U : Set ℝ) (hU : U ∈ 𝓝 (A.drive s b κ)) :
      ∀ᶠ i in l, 0 < A.den (S i) (B i) (K i) ∧ A.drive (S i) (B i) (K i) ∈ U := by
    have hi := compact_uniform (isCompact_Icc (a := (0:ℝ)) (b := 1))
      (P := fun u q => A.good U (u,q)) (fun _ hq => A.good_near hm hb hn U hU hq)
    filter_upwards [hv.eventually hi,hB] with i h hi
    exact h _ (A.ratio_spec (S i) hi).1 (A.ratio_spec (S i) hi).2
  exact ⟨(he _ univ_mem).mono fun _ h => h.1, tendsto_def.mpr fun U hU =>
    (he U hU).mono fun _ h => h.2⟩

end
end SmalePugh.Proof.Lens.Frame
end
