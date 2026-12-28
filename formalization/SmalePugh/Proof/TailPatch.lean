module

public import SmalePugh.Proof.LocalPatch
import Mathlib.Tactic.Linarith

/-!
# A positive leading limit for every intermediate width
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Nodes
open SmalePugh.Support SmalePugh.Support.Growth
@[expose] public section


open Gaps Kinetics Polynomial Real

variable {α : Type} {u : Ultrafilter α} {δ r : α → ℝ}
  {c b : ℝ} {m k q : ℕ} {P : ℝ → ℝ → ℝ} {Q : Polynomial ℝ}

theorem interpolate_pos {z x y : ℝ} (hz : z ∈ unitSeg) (hx : 0 < x) (hy : 0 < y) :
    0 < z*x+(1-z)*y := by
  rcases hz.1.eq_or_lt with h|h
  · simpa [← h] using hy
  exact add_pos_of_pos_of_nonneg (mul_pos h hx) (mul_nonneg (sub_nonneg.mpr hz.2) hy.le)

theorem Patch.far (hp : Patch c m k q Q b P) (ho : Outer u δ r) :
    ∃ f : ℝ → ℝ, 0 < f 1 ∧ LocalLimit (u : Filter α)
      (fun i v => P (δ i) (readAt c (r i) v) / sizeAt k q m (δ i) (r i)) f := by
  obtain ⟨M,hM,E,a,ha,ht,he⟩ := hp.form
  have hh : ∀ᶠ i in (u : Filter α), 0 < bulk k q (δ i) (r i) ∧ 0 < r i^(2*m) :=
    (outer_facts ho).mono fun i hi => ⟨bulk_pos _ hp.even hi.1 hi.2,
      by rw [pow_mul]; exact pow_pos (sq_pos_of_ne_zero hi.2) _⟩
  obtain ⟨z,hz,h₁,h₂⟩ := ratio_limit hh
  refine ⟨fun v => z*(b*(Q.leadingCoeff*v^q))+(1-z)*(v^(2*m)*a),?_,fun v => ?_⟩
  · simp only [one_pow,mul_one,one_mul]
    exact interpolate_pos hz (mul_pos hp.positive hp.lead) ha
  have hs := rescaled_lead (ho.ratio.comp tendsto_fst)
    (tendsto_snd (f := (u : Filter α)) (g := 𝓝 v)) (tendsto_fst.eventually
      ((outer_facts ho).mono fun _ h => div_ne_zero h.1.ne' h.2)) hp.degree hp.width
  have hw := ((h₁.comp tendsto_fst).mul (((hM.comp ho.small).comp tendsto_fst).mul hs)).add
    ((h₂.comp tendsto_fst).mul ((tendsto_snd.pow (2*m)).mul (ht.comp (outer_read ho c v))))
  refine hw.congr' ?_
  filter_upwards [tendsto_fst.eventually (ho.small.eventually he),
    tendsto_fst.eventually (outer_facts ho)] with z hz' hf
  have hd := hf.1.ne'
  have hr := hf.2
  simp only [Function.comp_apply,Function.uncurry,hz',zoom,readAt,add_sub_cancel_left,sizeAt]
  rw [show z.2 / (δ z.1/r z.1) = r z.1*z.2 / δ z.1 by rw [div_div_eq_mul_div,mul_comm]]
  rw [show bulk k q (δ z.1) (r z.1) = δ z.1^k * (r z.1/δ z.1)^q from rfl,
    div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div]
  congr 1
  simp only [div_pow]
  field_simp
  ring

theorem local_at_one {l : Filter α} {f : α → ℝ → ℝ} {g : ℝ → ℝ} (h : LocalLimit l f g) :
    Tendsto (fun i => f i 1) l (𝓝 (g 1)) :=
  (h 1).comp (tendsto_id.prodMk tendsto_const_nhds)

theorem Patch.far_pos (hp : Patch c m k q Q b P) (ho : Outer u δ r) :
    ∀ᶠ i in (u : Filter α), 0 < P (δ i) (c+r i) := by
  obtain ⟨f,hf,he⟩ := hp.far ho
  filter_upwards [(local_at_one he).eventually (lt_mem_nhds hf),outer_facts ho] with i hi hn
  simp only [readAt,mul_one] at hi
  exact (div_pos_iff_of_pos_right (size_pos _ _ hp.even hn.1 hn.2)).mp hi

theorem Patch.pos (hp : Patch c m k q Q b P) (hq : ∀ t, 0 < Q.eval t) :
    ∀ᶠ z in approach c, 0 < P z.1 z.2 := by
  apply split_zoom (P := fun d t => 0 < P d t)
  · have he : ∀ᶠ z in extreme c, 0 < P z.1 (c+(z.2-c)) :=
      extreme_test (P := fun d r => 0 < P d (c+r)) fun _ _ _ ho => hp.far_pos ho
    simpa only [add_sub_cancel] using he
  intro v
  filter_upwards [(hp.near v).eventually (lt_mem_nhds (mul_pos hp.positive (hq v))),
    pos_param v] with z hz hd
  exact (div_pos_iff_of_pos_right (pow_pos hd _)).mp hz

end
end SmalePugh.Proof.Nodes
end
