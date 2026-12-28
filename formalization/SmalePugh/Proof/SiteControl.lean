module

public import SmalePugh.Proof.OuterTest
import Mathlib.Tactic.Linarith

/-!
# Removing the root floor while retaining an integrable scaled passage
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Gaps
open SmalePugh.Support SmalePugh.Support.Growth
@[expose] public section


open Kinetics Generic Real

variable {α : Type} {l : Filter α} {c : ℝ} {G U : ℝ → ℝ → ℝ} {τ L : ℝ → ℝ}

def Beyond (c : ℝ) (τ : ℝ → ℝ) (G U : ℝ → ℝ → ℝ) : Prop :=
  ∀ᶠ z in extreme c, τ z.1 ^ 2 < U z.1 z.2 ∧
    |z.1 * G z.1 z.2| * zoom c z.1 z.2 ^ 2 ≤ √(U z.1 z.2)

def Clear (c : ℝ) (τ : ℝ → ℝ) (U : ℝ → ℝ → ℝ) : Prop :=
  ∀ᶠ z in approach c, τ z.1 ^ 2 < U z.1 z.2

theorem scale_positive {T W Z : α → ℝ} {z : ℝ} (hz : 0 < z)
    (ht : Tendsto (fun i => T i/W i) l (𝓝 0))
    (hu : Tendsto (fun i => Z i/W i^2) l (𝓝 z)) :
    ∀ᶠ i in l, T i^2 < Z i := by
  filter_upwards [(ht.pow 2).eventually_lt hu (by simpa)] with i hi
  rw [div_pow] at hi
  exact lt_of_not_ge fun h => hi.not_ge (div_le_div_of_nonneg_right h (sq_nonneg _))

theorem scale_sqrt {W Z : α → ℝ} {z : ℝ} (hw : ∀ᶠ i in l, 0 < W i)
    (hu : Tendsto (fun i => Z i/W i^2) l (𝓝 z)) :
    Tendsto (fun i => √(Z i) / W i) l (𝓝 (√z)) := by
  refine hu.sqrt.congr' ?_
  filter_upwards [hw] with i hi
  rw [sqrt_div' _ (sq_nonneg _),sqrt_sq hi.le]

theorem beyond_of_limit
    (h : ∀ {α : Type} (u : Ultrafilter α) (δ r : α → ℝ), Outer u δ r →
      ∃ (W : α → ℝ) (z : ℝ), 0 < z ∧ (∀ᶠ i in (u : Filter α), 0 < W i) ∧
      Tendsto (fun i => τ (δ i) / W i) u (𝓝 0) ∧
      Tendsto (fun i => U (δ i) (c+r i)/W i^2) u (𝓝 z) ∧
      Tendsto (fun i => δ i * G (δ i) (c+r i) * (r i/δ i)^2 / W i) u (𝓝 0)) :
    Beyond c τ G U := by
  let P := fun d r => τ d ^ 2 < U d (c+r) ∧ |d * G d (c+r)| * (r/d)^2 ≤ √(U d (c+r))
  have hx : ∀ᶠ z in extreme c, P z.1 (z.2-c) := by
    apply extreme_test
    intro u δ r ho
    obtain ⟨W,z,hz,hw,ht,hu,hg⟩ := h u δ r ho
    have hl := scale_sqrt hw hu
    have hg' := hg.abs
    rw [abs_zero] at hg'
    filter_upwards [scale_positive hz ht hu,hw,
      hg'.eventually_lt hl (sqrt_pos_of_pos hz)] with i hi hi' he
    rw [abs_div,abs_of_pos hi',abs_mul,abs_of_nonneg (sq_nonneg (r i/δ i)),div_lt_div_iff_of_pos_right hi'] at he
    exact ⟨hi,he.le⟩
  simpa only [Beyond,P,zoom,add_sub_cancel] using hx

theorem Beyond.tail (h : Beyond c τ G U) (hl : ∀ᶠ δ in pointFilter, 0 < L δ) :
    TailBound pointFilter id c (fun δ t => G δ t/L δ) (fun δ => height (U δ) (L δ)) := by
  obtain ⟨T,hT⟩ := from_extreme h
  refine ⟨1,T,one_pos,?_⟩
  filter_upwards [hT,tendsto_fst.eventually hl] with z hz hv ht
  refine ⟨div_nonneg (sqrt_nonneg _) hv.le,?_⟩
  rw [id_eq,← mul_div_assoc,abs_div,abs_of_pos hv,div_mul_eq_mul_div,one_mul,height]
  exact div_le_div_of_nonneg_right (hz ht).2 hv.le

theorem Beyond.clear {W : ℝ → ℝ} {Q : ℝ → ℝ} (h : Beyond c τ G U)
    (ht : Tendsto (fun δ => τ δ / W δ) pointFilter (𝓝 0))
    (hu : LocalLimit pointFilter (fun δ => rescaled (U δ) c δ (W δ)) Q)
    (hq : ∀ v, 0 < Q v) : Clear c τ U := by
  refine split_zoom (P := fun d t => τ d^2 < U d t) (h.mono fun _ hz => hz.1) fun v => ?_
  exact scale_positive (T := fun z : ℝ × ℝ => τ z.1) (W := fun z : ℝ × ℝ => W z.1)
    (Z := fun z : ℝ × ℝ => U z.1 (readAt c z.1 z.2)) (hq v) (ht.comp tendsto_fst) (hu v)

theorem shape {Q : ℝ → ℝ} (hl : ∀ᶠ δ in pointFilter, 0 < L δ)
    (hu : LocalLimit pointFilter (fun δ => rescaled (U δ) c δ (L δ)) (fun v => Q v^2))
    (hq : ∀ v, 0 < Q v) :
    LocalLimit pointFilter (closeUp id c (fun δ => height (U δ) (L δ))) Q := by
  intro v
  have hs := scale_sqrt (Z := fun z : ℝ × ℝ => U z.1 (readAt c z.1 z.2))
    (W := fun z : ℝ × ℝ => L z.1) (tendsto_fst.eventually hl) (hu v)
  rwa [sqrt_sq (hq v).le] at hs


theorem inactive_site {W : ℝ → ℝ} {Q : ℝ → ℝ} (hl : ∀ᶠ δ in pointFilter, 0 < L δ)
    (hw : ∀ᶠ δ in pointFilter, 0 < W δ)
    (hu : LocalLimit pointFilter (fun δ => rescaled (U δ) c δ (W δ)) Q)
    (hq : ∀ v, 0 < Q v) (hg : LocalLimit pointFilter
      (fun δ v => δ * G δ (readAt c δ v) / W δ) (fun _ => 0)) (v : ℝ) :
    Quiet pointFilter v (peak id c (fun δ t => G δ t/L δ))
      (closeUp id c (fun δ => height (U δ) (L δ))) := by
  let F := fun z : ℝ × ℝ => U z.1 (readAt c z.1 z.2)
  have hs := scale_sqrt (Z := F) (W := fun z : ℝ × ℝ => W z.1)
    (tendsto_fst.eventually hw) (hu v)
  apply quiet_of_scaled (u := fun d => L d / W d) _ _ (sqrt_pos_of_pos (hq v))
    ((hl.and hw).mono fun _ h => div_pos h.1 h.2)
  · refine (hg v).congr' ?_
    filter_upwards [tendsto_fst.eventually hl] with z hz
    simp only [peak,id_eq]
    field_simp
  refine hs.congr' ?_
  filter_upwards [tendsto_fst.eventually hl] with z hz
  simp only [F,closeUp,id_eq,height]
  field_simp

theorem exterior_site {q : ℝ} (hl : ∀ᶠ δ in pointFilter, 0 < L δ)
    (hu : Tendsto (Function.uncurry U) (approach c) (𝓝 q)) (hq : 0 < q)
    (hg : Tendsto (Function.uncurry G) (approach c) (𝓝 0)) :
    Quiet pointFilter c (fun δ t => G δ t/L δ) (fun δ => height (U δ) (L δ)) := by
  apply quiet_of_scaled (u := L) _ _ (sqrt_pos_of_pos hq) hl
  · refine hg.congr' ?_
    filter_upwards [tendsto_fst.eventually hl] with z hz
    exact (mul_div_cancel₀ _ hz.ne').symm
  refine hu.sqrt.congr' ?_
  filter_upwards [tendsto_fst.eventually hl] with z hz
  exact (mul_div_cancel₀ _ hz.ne').symm

theorem exterior_clear {q : ℝ} (ht : Tendsto τ pointFilter (𝓝 0))
    (hu : Tendsto (Function.uncurry U) (approach c) (𝓝 q)) (hq : 0 < q) :
    Clear c τ U := (ht.comp tendsto_fst).pow 2 |>.eventually_lt hu (by simpa)


end
end SmalePugh.Proof.Gaps
end
