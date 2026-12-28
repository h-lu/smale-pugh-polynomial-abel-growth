module

public import SmalePugh.Proof.ScaleOuterHeight
public import SmalePugh.Proof.SquaredLayers
import Mathlib.Tactic.Linarith

/-!
# Removal of the floor over the whole time segment and passage estimates
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Scales
open SmalePugh.Support
@[expose] public section


open Polynomial Nodes Kinetics Gaps Support.Growth Real

namespace Chosen
variable {d : Construction} (a : Chosen d)


open Generic

theorem clear_site (i : Bool) (u : Tag) : Clear (d.b.s.x u) d.τ (a.U i) := by
  rcases u with ⟨h,j⟩
  by_cases he : h = i
  · subst h
    exact (a.far i (i,j)).clear (unit_ratio d) (a.active_height i j)
      (fun v => sq_pos_of_pos (d.Qpos _ v))
  have ht : h = !i := by cases h <;> cases i <;> simp_all
  subst h
  exact (a.far i (!i,j)).clear (other_ratio d) (a.other_height i j) (fun _ => one_pos)

theorem clear (i : Bool) :
    ∀ᶠ δ in pointFilter, ∀ t ∈ unitSeg, d.τ δ ^ 2 ≤ a.U i δ t := by
  apply filter_uniform isCompact_Icc
  intro t ht
  have hh : Clear t d.τ (a.U i) := by
    by_cases he : ∀ u, t ≠ d.b.s.x u
    · exact exterior_clear d.τ_small (a.U_limit i t) (sq_pos_of_pos (d.b.positive ht he))
    push Not at he
    obtain ⟨u,rfl⟩ := he
    exact a.clear_site i u
  exact hh.mono fun _ h => h.le

theorem reference (i : Bool) :
    ∀ᶠ δ in pointFilter, Reference (a.pair δ) (sgn i) (a.U i δ) := by
  filter_upwards [a.actual i,a.ends i,a.clear i] with δ hy he hu
  exact hy.reference (d.A_law δ (a.v δ) i 0) (d.B_law δ (a.v δ) i 0) he hu

theorem unit_pos (d : Construction) : ∀ᶠ δ in pointFilter, 0 < d.unitHeight δ := by
  filter_upwards [self_mem_nhdsWithin] with δ hd using d.unit_pos hd

theorem layers (i : Bool) :
    Layers pointFilter id d.b.s motion d.p.Q i
      (fun δ => Generic.speed (a.pair δ) (sgn i) (d.unitHeight δ))
      (fun δ => height (a.U i δ) (d.unitHeight δ)) := by
  have hp : ∀ᶠ δ in pointFilter, 0 < d.η δ := by
    filter_upwards [self_mem_nhdsWithin] with δ hd using d.η_pos hd
  exact layers_of_squares d.p i across_motion (unit_pos d) hp (a.reference i)
    (G := a.signSpeed i) (fun _ _ => rfl) (a.far i)
    (fun j => a.active_speed i (i,j)) (a.active_height i)
    (fun j => ⟨1,one_pos,a.other_height i j⟩) (fun j => a.inactive_speed i (!i,j))
    (a.U_limit i) (fun _ ht hn => sq_pos_of_pos (d.b.positive ht hn)) (a.speed_limit i)

end Chosen

end
end SmalePugh.Proof.Scales
end
