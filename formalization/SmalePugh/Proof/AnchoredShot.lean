module

public import SmalePugh.Proof.AnchoredEstimate
public import SmalePugh.Proof.RationalLayer
import Mathlib.Tactic.Linarith

/-!
# A solution on the full unit interval anchored at any one marked time
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Gaps
open SmalePugh.Support SmalePugh.Support.Growth
@[expose] public section


open Scalar
open scoped NNReal

abbrev unitSeg : Set ℝ := Icc 0 1

def FieldOK (F : RHS) := ∃ K, Regular F 0 1 K
def Based (F : RHS) (c r : ℝ) (x : ℝ → ℝ) :=
  x c = r ∧ Derives x (fun t => F t (x t)) unitSeg

variable {F : RHS} {x y : ℝ → ℝ} {c t r s : ℝ} {α : Type} {l : Filter α}

theorem FieldOK.exists_based (hF : FieldOK F) (hc : c ∈ unitSeg) (r : ℝ) :
    ∃ x, Based F c r x := by
  obtain ⟨K,h⟩ := hF
  obtain ⟨M,hM⟩ := h.bound
  have hpl : IsPicardLindelof F (⟨c,hc⟩ : Icc (0:ℝ) 1) r M 0 M K := by
    refine ⟨fun t ht => (h.lip t ht).lipschitzOnWith, fun z _ => h.cont z,
      fun t ht y _ => hM _ ht y,?_⟩
    simp only [NNReal.coe_zero,sub_zero]
    exact mul_le_of_le_one_right M.coe_nonneg (max_le (sub_le_self _ hc.1) hc.2)
  exact hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀

def shot (F : RHS) (c r : ℝ) : ℝ → ℝ := by
  classical
  exact if h : FieldOK F ∧ c ∈ unitSeg then (h.1.exists_based h.2 r).choose else fun _ => r

theorem FieldOK.shot (hF : FieldOK F) (hc : c ∈ unitSeg) (r : ℝ) :
    Based F c r (Gaps.shot F c r) := by
  unfold Gaps.shot
  rw [dite_eq_left (And.intro hF hc)]
  exact (hF.exists_based hc r).choose_spec

theorem Based.unique (hx : Based F c r x) (hy : Based F c s y)
    (hF : FieldOK F) (ht : t ∈ unitSeg) (he : x t = y t) : EqOn x y unitSeg := by
  obtain ⟨K,h⟩ := hF
  intro u hu
  have hb (v) (hv : v ∈ unitSeg) : |F v (x v)-F v (y v)| ≤ K*|x v-y v| + 0 := by
    simpa only [Real.dist_eq,add_zero] using (h.lip _ hv).dist_le_mul (x v) (y v)
  have hi := (hx.2.delta hy.2).anchored ht hu hb
  rw [he,sub_self,abs_zero,mul_zero,gronwallBound_ε0_δ0] at hi
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hi)

theorem shot_agree {d : ℝ} (hF : FieldOK F) (hc : c ∈ unitSeg) (hd : d ∈ unitSeg)
    (he : shot F d s c = r) : shot F c r d = s := by
  have hx := hF.shot hc r
  have hy := hF.shot hd s
  have hz : Based F c r (shot F d s) := ⟨he,hy.2⟩
  exact (hx.unique hz hF hc (hx.1.trans he.symm) hd).trans hy.1

theorem shot_limit {G : α → RHS} {R : α → ℝ}
    (hF : FieldOK F) (hc : c ∈ unitSeg) (ht : t ∈ unitSeg)
    (hG : ∀ᶠ i in l, FieldOK (G i)) (hR : Tendsto R l (𝓝 r))
    (he : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, ∀ t ∈ unitSeg, ∀ y, |G i t y-F t y| < ε) :
    Tendsto (fun i => shot (G i) c (R i) t) l (𝓝 (shot F c r t)) := by
  let y := fun i => shot (G i) c (R i)
  let x := shot F c r
  have hx := hF.shot hc r
  have hd := hG.mono fun i hi => (hi.shot hc (R i)).2.delta hx.2
  have hi : Tendsto (fun i => y i c-x c) l (𝓝 0) := by
    have hh := hR.sub_const r
    rw [sub_self] at hh
    exact hh.congr' (hG.mono fun i h => by dsimp [y,x]; rw [(h.shot hc _).1,hx.1])
  obtain ⟨K,h⟩ := hF
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hh (η : ℝ) (hη : 0 < η) : ∀ᶠ i in l, ∀ u ∈ unitSeg,
      |G i u (y i u) - F u (x u)| ≤ K*|y i u-x u| + η := by
    filter_upwards [he η hη] with i hi' u hu
    have hl := (h.lip u hu).dist_le_mul (y i u) (x u)
    rw [Real.dist_eq,Real.dist_eq] at hl
    rw [add_comm]
    exact (abs_sub_le _ (F u (y i u)) _).trans (add_le_add (hi' u hu _).le hl)
  exact (small_segment hc hd hi hh ε hε).mono fun _ h => by rw [Real.dist_eq]; exact h _ ht

end
end SmalePugh.Proof.Gaps
end
