module

public import SmalePugh.Proof.WordOperations
import Mathlib.Tactic.Linarith
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Building a real power by repeated brackets of distinct indices
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Fusion
open SmalePugh.Support.Growth
@[expose] public section


variable {m J p : ℕ} {first : Bool} {f g : ℝ → ℝ} {x y : ℝ}

theorem rep_congr (h : Represents first J m p f) (k : ∀ z : ℝ, 0 < z → f z = g z) :
    Represents first J m p g := by
  obtain ⟨hp,a,b,he,hl⟩ := h
  refine ⟨hp,a,b,he,fun z hz => ?_⟩
  obtain ⟨A,B,E,ha,hb,he,hw⟩ := hl z hz
  refine ⟨A,B,E,ha,hb,he,?_⟩
  filter_upwards [hw,(continuous_snd.tendsto ((0,z) : ℝ × ℝ)).eventually
    (lt_mem_nhds hz)] with w hw hv
  rwa [← k _ hv]

def power (x z : ℝ) := z ^ (1+x)

theorem power_deriv {z : ℝ} (hz : 0 < z) (x : ℝ) :
    deriv (power x) z = (1+x)*z^x := by
  unfold power
  rw [(Real.hasDerivAt_rpow_const (Or.inl hz.ne')).deriv]
  ring_nf

theorem power_lie (h : Represents first J m p (power x))
    (k : Represents first 1 m 2 (power y)) (he : x ≠ y) :
    Represents first (2^3*(J+1)) m (p+2) (power (x+y)) := by
  apply rep_congr (rep_scale (rep_lie h k) (y-x)⁻¹)
  intro z hz
  rw [lie,power_deriv hz,power_deriv hz,power,power,power,
    Real.rpow_add hz 1,Real.rpow_add hz 1,Real.rpow_add hz 1,Real.rpow_add hz x]
  field_simp [sub_ne_zero.mpr he.symm]
  ring

def bias (first : Bool) : ℝ := if first then -3 else -1
def offset (first : Bool) (t : ℝ) := bias first + κ first * t

def Fraction (m : ℕ) (t : ℝ) : Prop :=
  ∃ j q : ℕ, 2 ≤ q ∧ Even q ∧ Odd j ∧ j < q ∧ q ≤ m ∧ t = (j:ℝ)/q

theorem quarter (hm : 4 ≤ m) : Fraction m (1/4) :=
  ⟨1,4,by decide,by decide,by decide,by decide,hm,by norm_num⟩

theorem three_quarters (hm : 4 ≤ m) : Fraction m (3/4) :=
  ⟨3,4,by decide,by decide,by decide,by decide,hm,by norm_num⟩

theorem kappa_pos (first : Bool) : 0 < κ first := by cases first <;> norm_num [κ]

theorem offset_range (first : Bool) (h : Fraction m x) :
    bias first < offset first x ∧ offset first x < 0 := by
  obtain ⟨j,q,hq,_,⟨l,hl⟩,hj,_,rfl⟩ := h
  have h₁ : 0 < (j:ℝ)/q := div_pos (by exact_mod_cast (show 0 < j by omega)) (by positivity)
  have h₂ : (j:ℝ)/q < 1 := (div_lt_one (by positivity)).mpr (Nat.cast_lt.mpr hj)
  cases first <;> norm_num [bias,offset,κ] <;> constructor <;> linarith

theorem power_profile {j q : ℕ} (hq : 2 ≤ q) (he : Even q) (hj : Odd j)
    (hl : j < q) (hm : q ≤ m) {u : ℝ} (hu : 0 ≤ u) :
    let Q := Polynomial.X^q + Polynomial.C u * Polynomial.X^(j-1)
    Profile Q ∧ Q.natDegree ≤ m := by
  open Polynomial in
  have hd : (X^q + C u * X^(j-1)).natDegree = q := by
    apply (natDegree_add_eq_left_of_natDegree_lt _).trans (natDegree_X_pow q)
    refine (natDegree_C_mul_le u _).trans_lt ?_
    rw [natDegree_X_pow,natDegree_X_pow]
    omega
  have hj' : Even (j-1) := by
    obtain ⟨l,hl⟩ := hj
    exact ⟨l,by omega⟩
  exact ⟨⟨by rw [hd]; omega,by rwa [hd],fun v => by
    simpa only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,
      Polynomial.eval_X] using! add_nonneg (he.pow_nonneg v) (mul_nonneg hu (hj'.pow_nonneg v))⟩,
    hd.le.trans hm⟩

theorem rep_fraction (hel : ElementaryPowers) (first : Bool) (h : Fraction m x) :
    Represents first 1 m 2 (power (offset first x)) := by
  obtain ⟨j,q,hq,he,hj,hl,hm,rfl⟩ := h
  obtain ⟨c,hc,hd⟩ := hel first j q hq he hj hl
  open Polynomial in
  refine ⟨by decide,fun u => [(c*u,X^q)],fun u => [(c*u,X^q + C u * X^(j-1))],?_,?_⟩
  · filter_upwards [self_mem_nhdsWithin] with u hu
    have hp := mul_pos hc (show 0 < u from hu)
    have h₀ := power_profile hq he hj hl hm hu.le
    have h₁ := power_profile hq he hj hl hm (le_refl 0)
    simp only [map_zero,zero_mul,add_zero] at h₁
    simpa only [Admissible,List.mem_singleton,forall_eq,List.length_singleton,le_refl,
      and_self,and_true] using! And.intro (And.intro hp h₁) (And.intro hp h₀)
  rw [show offset first ((j:ℝ)/q) = exponent first j q by
    unfold offset bias exponent; rw [mul_div_assoc]]
  exact hd

end
end SmalePugh.Proof.Fusion
end
