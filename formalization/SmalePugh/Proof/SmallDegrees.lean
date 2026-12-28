module

public import SmalePugh.Proof.FiniteLower
public import SmalePugh.Proof.AllDistributions
public import SmalePugh.Proof.Signs04
public import SmalePugh.Proof.Signs05
public import SmalePugh.Proof.Signs06
public import SmalePugh.Proof.Signs07
public import SmalePugh.Proof.Signs08
public import SmalePugh.Proof.Signs09
public import SmalePugh.Proof.Signs10
public import SmalePugh.Proof.Signs11
public import SmalePugh.Proof.Signs12
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases

/-!
# The full finite range of the linear lower bound
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Sample
open SmalePugh.Support
@[expose] public section

open Polynomial Moments


theorem three : ↑(4*3-3:ℕ) ≤ HP 3 := by
  obtain ⟨p,⟨ha,hb,_⟩,_,_,hc,_⟩ := Weight.unit_rational_split 0 8 (by decide)
  have hh := count_le_HP (p := p) (d := 3) ⟨ha.le,hb.le⟩
  rw [hc] at hh
  exact hh

theorem linear_bound (d : ℕ) (h₁ : 3 ≤ d) (h₂ : d ≤ 12) : ↑(4*d-3) ≤ HP d := by
  interval_cases d
  · exact three
  · exact Degree04.witness.lower (by decide)
  · exact Degree05.witness.lower (by decide)
  · exact Degree06.witness.lower (by decide)
  · exact Degree07.witness.lower (by decide)
  · exact Degree08.witness.lower (by decide)
  · exact Degree09.witness.lower (by decide)
  · exact Degree10.witness.lower (by decide)
  · exact Degree11.witness.lower (by decide)
  · exact Degree12.witness.lower (by decide)

end
end SmalePugh.Proof.Sample
end
