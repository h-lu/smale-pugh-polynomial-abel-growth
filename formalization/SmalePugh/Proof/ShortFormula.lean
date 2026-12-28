module

public import SmalePugh.Proof.GaussianBound
import Mathlib.Tactic.Linarith

/-!
# The arithmetic formula for all sufficiently large input lengths
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Fusion
open SmalePugh.Support.Growth
@[expose] public section


/-- The arithmetic input of the growth construction, with a uniform
constant and power-of-two arities. No hypothesis on circuit complexity
or on differential equations is needed. -/
theorem short_formula : Many := by
  refine ⟨14000, by norm_num, ?_⟩
  filter_upwards [eventually_ge_atTop 16] with n hn
  obtain ⟨l, h4, h8⟩ := pick_width hn
  let g := width l
  let w := n / (g*g)
  let u := n % (g*g)
  have hg : 0 < g := width_pos _
  have hu : u < g*g := Nat.mod_lt _ (by positivity)
  have hw : w*(g*g) ≤ n := Nat.div_mul_le_self _ _
  have hb : g*g ≤ w := (Nat.le_div_iff_mul_le (by positivity)).mpr
    ((show g*g*(g*g) = width l ^4 by change g*g*(g*g) = g^4; ring).le.trans h4)
  have h : n = u+w*(g*g) := by rw [mul_comm w]; exact (Nat.mod_add_div _ _).symm
  obtain ⟨s,hs,he,hR,hS⟩ := gaussian_grid (g := g) (l := l) rfl h
  exact ⟨s,hs,he,hS.trans (price_total rfl hn h4 h8 hu hw hb), by rw [hR]; exact h4⟩

end
end SmalePugh.Proof.Fusion
end
