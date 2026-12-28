module

public import SmalePugh.Proof.PowerAssembly
import Mathlib.Tactic.Linarith

/-!
# Three exponent shifts for each monomial in the formula
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Fusion
open SmalePugh.Support.Growth
@[expose] public section


open Polynomial

def spanLength (h : ℕ) := 3*h+4
def baseIndex (first : Bool) (h : ℕ) :=
  (spanLength h:ℝ) * bias first + κ first * total h

variable {first : Bool} {m J R₀ P h n a : ℕ} {ν β : ℝ}

theorem power_leaf (hel : ElementaryPowers) (first : Bool) (hh : 0 < h)
    (ha : a < common h) (hν : ν ∈ ({-1,0,1} : Set ℝ)) :
    Represents first (16^spanLength h) (cap h) (2*spanLength h)
      (power (baseIndex first h + κ first * (ν + (a:ℝ)/common h))) := by
  obtain ⟨d,w,hw,he⟩ := digit_fractions hh denom_pos (denom_coprime h) a ha
  obtain ⟨b,c,hbc,hc⟩ := pad_amount hw ν hν
  have ht := (((assembled_digits hel first hh d).repeat hel (quarter (cap_ge hh)) (2*b)).repeat
    hel (three_quarters (cap_ge hh)) (2*c)).2
  have hbc' : (b:ℝ)+c=h+1 := by exact_mod_cast hbc
  rw [show 2+h+2*b+2*c=spanLength h by unfold spanLength; omega,he] at ht
  convert ht using 2
  unfold baseIndex total common
  push_cast only [Nat.cast_mul,Nat.cast_ofNat]
  linear_combination -(κ first)*hc - (κ first)/2*hbc'

def encoded (first : Bool) (β : ℝ) (P R₀ : ℕ) (F : Polynomial ℚ) (ν z : ℝ) :=
  z ^ (1 + R₀ * β + κ first * ν) * evalQ F (z ^ (κ first / P))

theorem mono_leaf (hel : ElementaryPowers) (first : Bool) (hh : 0 < h)
    (ha : a < common h) (c : ℚ) (hν : ν ∈ ({-1,0,1} : Set ℝ)) :
    Represents first (16^spanLength h) (cap h) (2*spanLength h)
      (encoded first (baseIndex first h) (common h) 1 (C c * X^a) ν) := by
  apply rep_congr (rep_scale (power_leaf hel first hh ha hν) (c:ℝ))
  intro z hz
  simp only [power,encoded,evalQ,eval₂_mul,eval₂_pow,eval₂_X,eval₂_C,eq_ratCast,
    Nat.cast_one,one_mul]
  rw [← Real.rpow_mul_natCast hz.le,show 1+(baseIndex first h+κ first*(ν+(a:ℝ)/common h)) =
    1+baseIndex first h+κ first*ν+κ first/(common h:ℝ)*a by ring,Real.rpow_add hz]
  ring

theorem encoded_shift (first : Bool) (β : ℝ) (P R₀ : ℕ) (F : Polynomial ℚ)
    (ν : ℝ) {z : ℝ} (hz : 0 < z) :
    encoded first β P R₀ F ν z = z^(κ first * ν) * encoded first β P R₀ F 0 z := by
  rw [encoded,encoded,mul_zero,add_zero,Real.rpow_add hz]
  ring

theorem rep_analytic {first : Bool} {J m p : ℕ} {f : ℝ → ℝ}
    (h : Represents first J m p f) : AnalyticOnNhd ℝ f (Ioi 0) := by
  obtain ⟨_,_,_,_,hl⟩ := h
  intro z hz
  obtain ⟨_,_,_,_,he⟩ := leading_iff.mp hl z hz
  exact he.analytic

end
end SmalePugh.Proof.Fusion
end
