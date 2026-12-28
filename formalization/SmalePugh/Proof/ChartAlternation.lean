module

public import SmalePugh.Proof.ShootingChart
import Mathlib.Tactic.Linarith

/-!
# From two limiting profile maps to actual shooting brackets
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Generic
open SmalePugh.Support SmalePugh.Support.Growth
@[expose] public section


open Scalar Kinetics Fusion

variable {ι : Type} {l : Filter ι} {p : ι → Pair} {F X : ι → RHS} {S : ι → Strip} {k : Cut}
  {κ : ℝ} {u : ℕ → ℝ} {n : ℕ}

def Ready (l : Filter ι) (p : ι → Pair) (F X : ι → RHS) (κ : ℝ) (S : ι → Strip) : Prop :=
  (∀ᶠ i in l, StateChart (p i) (F i) (X i) κ ∧ (S i).D = univ) ∧
    ∀ M : ℝ, ∀ᶠ i in l, ∀ z ∈ Ioc (0:ℝ) M, Slot (S i) (X i) z

def Exit (l : Filter ι) (F : ι → RHS) (a b z w : ℝ) :=
  ∃ Z : ι → ℝ → ℝ, (∀ᶠ i in l, Follows (F i) a b z (Z i) ∧ ∀ t, 0 < Z i t) ∧
      Tendsto (fun i => Z i b) l (𝓝 w)

theorem Ready.test {z w v c : ℝ} (h : Ready l p F X κ S) (hz : 0 < z)
    (h₁ : Exit l F (k.a true) (k.b true) z w)
    (h₂ : Exit l F (k.a false) (k.b false) z v) (hs : 0 < c*(w-v)) :
    ∀ᶠ i in l, Fits (p i) k (S i) (X i (k.a true) z) ∧
      0 < (c*κ) * gap (p i) k (X i (k.a true) z) := by
  obtain ⟨Z,hZ,hw⟩ := h₁
  obtain ⟨Y,hY,hv⟩ := h₂
  filter_upwards [h.1,hZ,hY,h.2 z,h.2 (w+1),hw.eventually (gt_mem_nhds (lt_add_one w)),
    ((hw.sub hv).const_mul c).eventually (lt_mem_nhds hs)]
      with i ⟨hi,hd⟩ h₃ h₄ h₅ h₆ h₇ h₈
  have he := hi.shoot (Z := fun u => if u then Z i else Y i) (k := k) hz
    (by intro u; cases u; exact h₄; exact h₃) (h₅ _ ⟨hz,le_rfl⟩)
    (h₆ _ ⟨h₃.2 _,h₇.le⟩) hd
  rw [he.2]
  exact ⟨he.1,signed_strict (hi.strict _ (k.b_mem true)) (h₃.2 _) (h₄.2 _) h₈⟩

theorem Ready.pattern {L R : ℝ → ℝ} (h : Ready l p F X κ S)
    (ha : Alternates n u L R)
    (hL : ∀ z > 0, Exit l F (k.a true) (k.b true) z (L z))
    (hR : ∀ z > 0, Exit l F (k.a false) (k.b false) z (R z)) (hn : 0 < n) :
    ∀ᶠ i in l, Pattern (p i) (S i) (n-1) := by
  have hh (j : ℕ) (hj : j < n) := h.test (k := k) (ha.2.1 j) (hL _ (ha.2.1 j))
    (hR _ (ha.2.1 j)) (ha.2.2 j hj)
  filter_upwards [h.1,(finite_Iio n).eventually_all.mpr hh] with i hi he
  refine ⟨k,fun j => X i (k.a true) (u j),chart_ordered _ (hi.1.strict _ (k.a_mem true))
    ha.1 ha.2.1,fun j hj => (he j (show j < n by omega)).1,fun j hj => ?_⟩
  exact consecutive (he j (show j < n by omega)).2
    (he (j+1) (show j+1 < n by omega)).2

theorem pattern_of_passages {first : Bool} {δ : ι → ℝ} {A H : ι → ℝ → ℝ}
    {c e d : Bool → ℝ} {Q : Bool → Polynomial ℝ}
    (h : Ready l p (fun i => kernelField first (A i) (H i)) X κ S)
    (ha : Alternates (2^n) u (step first (1,Q true)) (step first (1,Q false)))
    (hh : ∀ j, Kinetics.Passage l δ A H (k.a j) (k.b j) (c j) (e j) (d j) (Q j)) :
    ∀ᶠ i in l, Pattern (p i) (S i) (2^n-1) :=
  h.pattern (k := k) ha (fun _ hz => (hh true).limit _ hz)
    (fun _ hz => (hh false).limit _ hz) (by positivity)

end
end SmalePugh.Proof.Generic
end
