module

public import SmalePugh.Proof.GridScale
import Mathlib.Tactic.Linarith

/-!
# Cost below a universal constant times n divided by √log n
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Fusion
open SmalePugh.Support.Growth
@[expose] public section


open Real

theorem first_cost {n g w u D : ℝ} (hg : 1 ≤ g) (h4 : g^4 ≤ n)
    (h8 : n ≤ g^8) (hw : w*g^2 ≤ n) (hu : u ≤ g*g)
    (hw0 : 0 ≤ w) (hu0 : 0 ≤ u) (hb : 0 ≤ D) (hB : D ≤ 80*n^2)
    (hx : √(log n) ≤ 3*g) :
    (u*log 2 + g*(w*log 2) + 3*(g*(g*2))*log (2*D+1))*√(log n) ≤ 3200*n := by
  have h2 : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have hg0 : 0 < g := by linarith
  have hn0 := le_trans (pow_nonneg hg0.le 4) h4
  have hD := label_log hg h8 hn0 hb hB
  calc
    _ ≤ (u*1 + g*(w*1) + 3*(g*(g*2))*(177*g))*(3*g) := by gcongr
    _ = 3*(u*g)+3*(w*g^2)+3186*g^4 := by ring
    _ ≤ _ := by
      have hug : u*g ≤ n := calc
        _ ≤ g*g*g := by gcongr
        _ = g^3 := by ring
        _ ≤ g^4 := pow_le_pow_right₀ hg (by decide)
        _ ≤ n := h4
      linarith

theorem second_cost {n D : ℝ} {l : ℕ} (hn : 0 ≤ n) (hD : 0 ≤ D)
    (hB : D ≤ 80*n^2) (hx : √(log n) ≤ 3*√((2:ℝ)^l)) :
    ((350-300/2^l)*√(D/2^l))*√(log n) ≤ 10500*n := by
  have ht : 0 < (2:ℝ)^l := by positivity
  calc
    _ ≤ (350*√(D/2^l))*(3*√((2:ℝ)^l)) := by
      apply mul_le_mul _ hx (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_right (sub_le_self _ (by positivity)) (by positivity)
    _ = 1050 * √D := by
      rw [sqrt_div hD]
      have hp : 0 < √((2:ℝ)^l) := by positivity
      field_simp
      ring
    _ ≤ 1050*(10*n) := by
      have he : √D ≤ 10*n := sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
      gcongr
    _ = _ := by ring

theorem price_total {l n u w g : ℕ} (hg : g = width l) (hn : 16 ≤ n)
    (h4 : g^4 ≤ n) (h8 : n < g^8) (hu : u < g*g) (hw : w*(g*g) ≤ n) (hw1 : g*g ≤ w) :
    (u:ℝ)*log 2 + g*(w*log 2) + price l (edges g) (budget g w) ≤ 14000 * cost n := by
  have hp : 1 ≤ g := hg.symm ▸ width_pos l
  have he := energy_bound hp hw1 hw
  have hB : budget g w ≤ 80*n^2 := le_trans
    (Nat.le_mul_of_pos_left _ (show 0 < edges g by unfold edges; positivity)) he
  have hn1 : 1 < (n:ℝ) := by exact_mod_cast show 1 < n by omega
  have hlg := log_scale (l := l) (g := g) (by exact_mod_cast hg)
    (by exact_mod_cast h8.le) hn1
  have hA := first_cost (n := n) (D := budget g w) (g := g) (w := w) (u := u)
    (by exact_mod_cast hp) (by exact_mod_cast h4) (by exact_mod_cast h8.le)
    (by rw [sq]; exact_mod_cast hw) (by exact_mod_cast hu.le)
    (by positivity) (by positivity) (by positivity) (by exact_mod_cast hB) hlg.1
  have hC := second_cost (n := n) (D := (edges g:ℝ)*budget g w) (l := l)
    (by positivity) (by positivity) (by exact_mod_cast he) hlg.2
  rw [cost, ← mul_div_assoc, le_div_iff₀ (sqrt_pos_of_pos (log_pos hn1)), price]
  rw [← add_assoc, add_mul]
  simp only [edges, Nat.cast_mul, Nat.cast_ofNat] at hC ⊢
  exact (add_le_add hA hC).trans (by linarith [(show 0 ≤ (n:ℝ) by positivity)])

end
end SmalePugh.Proof.Fusion
end
