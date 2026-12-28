module

public import SmalePugh.Proof.NegativeProfile
import Mathlib.Tactic.Linarith

/-!
# The intermediate height scale between a prescribed negative site and the exterior
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Second
open SmalePugh.Support SmalePugh.Support.Growth
@[expose] public section


open Kinetics Generic Gaps Nodes Polynomial Real

def excessSize (q m : ℕ) := sizeAt (3*q+2) (2*q) m

def combined (q m : ℕ) (δ r : ℝ) := excessSize q m δ r + δ^q

def heightScale (q m : ℕ) (δ r : ℝ) := √(excessSize q m δ r * combined q m δ r)

variable {d r : ℝ} {q m : ℕ}

theorem scales_pos (q m : ℕ) (hd : 0 < d) (hr : r ≠ 0) :
    0 < excessSize q m d r ∧ 0 < combined q m d r ∧ 0 < heightScale q m d r := by
  have hp : 0 < excessSize q m d r := size_pos _ _ (even_two_mul _) hd hr
  have hq : 0 < combined q m d r := add_pos hp (pow_pos hd q)
  exact ⟨hp,hq,sqrt_pos_of_pos (mul_pos hp hq)⟩

theorem height_sq (q m : ℕ) (hd : 0 < d) (hr : r ≠ 0) :
    heightScale q m d r ^ 2 = excessSize q m d r * combined q m d r := by
  obtain ⟨hp,hq,_⟩ := scales_pos q m hd hr
  exact sq_sqrt (mul_pos hp hq).le

theorem bulk_bound (m : ℕ) (he : Even q) (hd : 0 < d) (hr : r ≠ 0) :
    bulk (2*q+1) q d r ≤ heightScale q m d r := by
  have hp := (scales_pos q m hd hr).2.2
  refine (sq_le_sq₀ (bulk_pos _ he hd hr).le hp.le).mp ?_
  rw [height_sq _ _ hd hr,show bulk (2*q+1) q d r ^ 2 =
    bulk (3*q+2) (2*q) d r * d^q by unfold bulk; ring]
  exact mul_le_mul (bulk_le_size _ _ _ _ _) (le_add_of_nonneg_left (scales_pos q m hd hr).1.le)
    (pow_nonneg hd.le _) (scales_pos q m hd hr).1.le

theorem height_ratio (q m : ℕ) (hd : 0 < d) (hr : r ≠ 0) :
    √(excessSize q m d r / combined q m d r) = excessSize q m d r / heightScale q m d r := by
  obtain ⟨hp,hq,hw⟩ := scales_pos q m hd hr
  apply (sq_eq_sq₀ (sqrt_nonneg _) (div_pos hp hw).le).mp
  rw [sq_sqrt (div_pos hp hq).le,div_pow,height_sq _ _ hd hr]
  field_simp

variable {α : Type} {l : Filter α} {δ r₀ W : α → ℝ}

theorem floor_decay (hd : Tendsto δ l pointFilter)
    (hw : Tendsto (fun i => (δ i)^(2*q+1)/W i) l (𝓝 0)) :
    Tendsto (fun i => (δ i)^(2*q+2)/W i) l (𝓝 0) := by
  have he := hw.mul (hd.mono_right nhdsWithin_le_nhds)
  rw [zero_mul] at he
  exact he.congr fun i => by rw [pow_succ _ (2*q+1)]; ring

theorem negative_ratios (q m : ℕ) {u : Ultrafilter α} (ho : Outer u δ r₀) :
    let w := fun i => excessSize q m (δ i) (r₀ i)
    let Z := fun i => combined q m (δ i) (r₀ i)
    let W := fun i => heightScale q m (δ i) (r₀ i)
    ∃ z ∈ unitSeg, Tendsto (fun i => w i/Z i) u (𝓝 z) ∧
      Tendsto (fun i => (δ i)^q/Z i) u (𝓝 (1-z)) ∧
      Tendsto (fun i => w i/W i) u (𝓝 (√z)) := by
  have he := (outer_facts ho).mono fun i hi =>
    And.intro (scales_pos q m hi.1 hi.2).1 (pow_pos hi.1 q)
  obtain ⟨z,hz,hu,hv⟩ := ratio_limit he
  exact ⟨z,hz,hu,hv,hu.sqrt.congr' ((outer_facts ho).mono fun i hi => height_ratio q m hi.1 hi.2)⟩

end
end SmalePugh.Proof.Second
end
