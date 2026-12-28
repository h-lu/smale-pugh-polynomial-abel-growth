module

public import SmalePugh.Proof.FactorConditions
import Mathlib.Tactic.Linarith

/-!
# Integral witnesses for all forty-five prescribed distributions
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Weight
open SmalePugh.Support SmalePugh.Support.Cubic
@[expose] public section

open Cub Inverse Polynomial
open scoped ContDiff

namespace Factors

/- The list of linear roots uses (9.7) and (9.9) for seven and eight
nonzero real roots. For the smaller lists the last quadratic is
a positive integral multiple of (X − 18)² + b*. Each row is reduced
in the kernel against the coefficient and real-root criteria above. -/

set_option maxHeartbeats 1000000 in
theorem rows (i j : ℕ) (h : i+j ≤ 8) :
    ∃ xs ys, valid i j xs ys := by
  have hi : i ≤ 8 := by omega
  interval_cases i
  · have hj : j ≤ 8 := by omega
    interval_cases j
    · exact ⟨[], [(1,0,1),(1,0,4),(1,0,9),(250,-9000,96131)], by decide +kernel⟩
    · exact ⟨[-1,0], [(1,0,1),(1,0,4),(145,-5220,55636)], by decide +kernel⟩
    · exact ⟨[-1,-2], [(1,0,1),(1,0,4),(6125,-220500,2365788)], by decide +kernel⟩
    · exact ⟨[-1,-2,-3,0], [(1,0,1),(25,-900,9722)], by decide +kernel⟩
    · exact ⟨[-1,-2,-3,-4], [(1,0,1),(9625,-346500,3784086)], by decide +kernel⟩
    · exact ⟨[-1,-2,-3,-4,-5,0], [(6625,-238500,2636914)], by decide +kernel⟩
    · exact ⟨[-1,-2,-3,-4,-5,-6], [(55,-1980,22218)], by decide +kernel⟩
    · exact ⟨[0,-1,-2,-4,-5,-8,-13,-17], [], by decide +kernel⟩
    · exact ⟨[-1,-2,-4,-5,-8,-19,-30,-31], [], by decide +kernel⟩
  · have hj : j ≤ 7 := by omega
    interval_cases j
    · exact ⟨[1,0], [(1,0,1),(1,0,4),(17875,-643500,6803116)], by decide +kernel⟩
    · exact ⟨[1,-1], [(1,0,1),(1,0,4),(125,-4500,47753)], by decide +kernel⟩
    · exact ⟨[1,-1,-2,0], [(1,0,1),(9125,-328500,3500844)], by decide +kernel⟩
    · exact ⟨[1,-1,-2,-3], [(1,0,1),(18625,-670500,7211277)], by decide +kernel⟩
    · exact ⟨[1,-1,-2,-3,-4,0], [(375,-13500,146726)], by decide +kernel⟩
    · exact ⟨[1,-1,-2,-3,-4,-5], [(9875,-355500,3913378)], by decide +kernel⟩
    · exact ⟨[1,0,-1,-4,-5,-10,-15,-16], [], by decide +kernel⟩
    · exact ⟨[1,-1,-2,-4,-5,-8,-15,-16], [], by decide +kernel⟩
  · have hj : j ≤ 6 := by omega
    interval_cases j
    · exact ⟨[1,2], [(1,0,1),(1,0,4),(5875,-211500,2214756)], by decide +kernel⟩
    · exact ⟨[1,2,-1,0], [(1,0,1),(8875,-319500,3349092)], by decide +kernel⟩
    · exact ⟨[1,2,-1,-2], [(1,0,1),(125,-4500,47503)], by decide +kernel⟩
    · exact ⟨[1,2,-1,-2,-3,0], [(875,-31500,335434)], by decide +kernel⟩
    · exact ⟨[1,2,-1,-2,-3,-4], [(18875,-679500,7317058)], by decide +kernel⟩
    · exact ⟨[6,2,0,-1,-10,-14,-16,-17], [], by decide +kernel⟩
    · exact ⟨[5,1,-1,-3,-4,-5,-7,-11], [], by decide +kernel⟩
  · have hj : j ≤ 5 := by omega
    interval_cases j
    · exact ⟨[1,2,3,0], [(1,0,1),(2875,-103500,1063406)], by decide +kernel⟩
    · exact ⟨[1,2,3,-1], [(1,0,1),(17375,-625500,6453387)], by decide +kernel⟩
    · exact ⟨[1,2,3,-1,-2,0], [(5875,-211500,2196506)], by decide +kernel⟩
    · exact ⟨[1,2,3,-1,-2,-3], [(250,-9000,94381)], by decide +kernel⟩
    · exact ⟨[8,7,6,0,-1,-5,-6,-9], [], by decide +kernel⟩
    · exact ⟨[7,3,1,-1,-5,-9,-10,-11], [], by decide +kernel⟩
  · have hj : j ≤ 4 := by omega
    interval_cases j
    · exact ⟨[1,2,3,4], [(1,0,1),(8375,-301500,3023946)], by decide +kernel⟩
    · exact ⟨[1,2,3,4,-1,0], [(45,-1620,16306)], by decide +kernel⟩
    · exact ⟨[1,2,3,4,-1,-2], [(17125,-616500,6254654)], by decide +kernel⟩
    · exact ⟨[-8,-7,-6,0,1,5,6,9], [], by decide +kernel⟩
    · exact ⟨[-11,-9,-5,-4,2,8,9,10], [], by decide +kernel⟩
  · have hj : j ≤ 3 := by omega
    interval_cases j
    · exact ⟨[1,2,3,4,5,0], [(5375,-193500,1871774)], by decide +kernel⟩
    · exact ⟨[1,2,3,4,5,-1], [(1,-36,350)], by decide +kernel⟩
    · exact ⟨[-6,-2,0,1,10,14,16,17], [], by decide +kernel⟩
    · exact ⟨[-7,-3,-1,1,5,9,10,11], [], by decide +kernel⟩
  · have hj : j ≤ 2 := by omega
    interval_cases j
    · exact ⟨[1,2,3,4,5,6], [(5125,-184500,1695582)], by decide +kernel⟩
    · exact ⟨[-1,0,1,4,5,10,15,16], [], by decide +kernel⟩
    · exact ⟨[-5,-1,1,3,4,5,7,11], [], by decide +kernel⟩
  · have hj : j ≤ 1 := by omega
    interval_cases j
    · exact ⟨[0,1,2,4,5,8,13,17], [], by decide +kernel⟩
    · exact ⟨[-1,1,2,4,5,8,15,16], [], by decide +kernel⟩
  · have hj : j ≤ 0 := by omega
    interval_cases j
    · exact ⟨[1,2,4,5,8,19,30,31], [], by decide +kernel⟩

theorem patterns (i j : ℕ) (h : i+j ≤ 8) :
    ∃ p S, Pattern p S ∧ (side S 1).encard = i ∧ (side S (-1)).encard = j := by
  obtain ⟨_,_,h'⟩ := rows i j h
  exact h'.pattern

end Factors

end
end SmalePugh.Proof.Weight
end
