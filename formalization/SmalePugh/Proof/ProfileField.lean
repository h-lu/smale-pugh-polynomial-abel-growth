module

public import SmalePugh.Proof.AnalyticPaths
import Mathlib.Tactic.Linarith

/-!
# Compact analytic field with independent speed and shape parameters
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Kinetics
open SmalePugh.Support SmalePugh.Support.Growth
@[expose] public section


open Real

abbrev Path := Arc (-1) 1 ℝ
abbrev Time := uIcc (-1:ℝ) 1
abbrev Point := (ℝ × ℝ) × Path

def start : Point := ((0,0),1)

def res (j q : ℕ) (t : ℝ) := t^(j-1)*den t^(q-(j-1))

def form (j q : ℕ) (b t : ℝ) := t^q + b * res j q t

def shape (j q : ℕ) (b : ℝ) : Path :=
  ⟨fun t => t.val^q,by fun_prop⟩ + b • (⟨fun t => res j q t,by unfold res den; fun_prop⟩ : Path)

def weight (q : ℕ) : Path := ⟨fun t => density q t,by unfold density den; fun_prop⟩

def gate (q : ℕ) : Path := ⟨fun t => den t^q,by unfold den; fun_prop⟩

def pathDiv (first : Bool) (j q : ℕ) (p : Point) : Path :=
  let W := shape j q p.1.2
  if first then p.2*gate q+W else Arc.root (p.2*gate q^2+W^2) + W

def pathNom (first : Bool) (p : Point) : Path := if first then 1 else p.2

def velocity (first : Bool) (j q : ℕ) (p : Point) : Path :=
  weight q * (pathNom first p * Ring.inverse (pathDiv first j q p))

variable {j q : ℕ} {first : Bool}

theorem profile_form (hj : j < q) (b : ℝ) {t : ℝ} (ht : t ∈ Ioo (-1:ℝ) 1) :
    form j q b t = (line t ^ q + b * line t ^ (j-1)) * den t^q := by
  have hd := den_pos ht
  rw [form,res,line,add_mul,div_pow,div_pow,div_mul_cancel₀ _ (pow_pos hd _).ne',
    mul_assoc b]
  have he : den t^q = den t^(j-1)*den t^(q-(j-1)) := by rw [← pow_add,Nat.add_sub_of_le (by omega)]
  rw [he,← mul_assoc (_/_),div_mul_cancel₀ _ (pow_pos hd _).ne']

theorem pathDiv_apply (first : Bool) (j q : ℕ) (p : Point) (t : Time) :
    pathDiv first j q p t = divisor first (den t^q) (form j q p.1.2 t) (p.2 t) := by
  cases first <;> simp [pathDiv,divisor,gate,form,shape]

theorem velocity_apply {p : Point} (hu : IsUnit (pathDiv first j q p)) (t : Time) :
    velocity first j q p t = compactRHS first q (form j q p.1.2) t (p.2 t) := by
  have hn : pathNom first p t = nom first (p.2 t) := by cases first <;> rfl
  simp only [velocity,ContinuousMap.mul_apply,inv_apply hu,hn,pathDiv_apply,compactRHS,
    core,div_eq_mul_inv]
  rfl

theorem time_mem (t : Time) : (t:ℝ) ∈ Icc (-1:ℝ) 1 :=
  by rw [← uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)]; exact t.prop

theorem gate_form (_hq : 2 ≤ q) (he : Even q) (j : ℕ) (t : Time) :
    0 ≤ den t^q ∧ 0 ≤ form j q 0 t ∧ (0 < den t^q ∨ 0 < form j q 0 t) := by
  simp only [form,zero_mul,add_zero]
  refine ⟨he.pow_nonneg _,he.pow_nonneg _,?_⟩
  by_cases h : (t:ℝ) = 0
  · left
    simp [den,h]
  exact .inr (lt_of_le_of_ne (he.pow_nonneg _) (pow_ne_zero _ h).symm)

theorem start_pos (hq : 2 ≤ q) (he : Even q) (first : Bool) (j : ℕ) (t : Time) :
    0 < pathDiv first j q start t := by
  obtain ⟨hd,hh,h⟩ := gate_form hq he j t
  rw [pathDiv_apply]
  exact divisor_pos first hd hh h one_pos

theorem analytic_div (hq : 2 ≤ q) (he : Even q) (first : Bool) (j : ℕ) :
    AnalyticAt ℝ (pathDiv first j q) start := by
  have hs : AnalyticAt ℝ (fun p : Point => shape j q p.1.2) start :=
    analyticAt_const.add ((analyticAt_snd.comp analyticAt_fst).smul analyticAt_const)
  cases first
  · have ha : AnalyticAt ℝ (fun p : Point => p.2*gate q^2+(shape j q p.1.2)^2) start :=
      (analyticAt_snd.mul analyticAt_const).add (hs.pow 2)
    apply (root_analytic ha _).add hs
    intro t
    obtain ⟨hd,hh,h⟩ := gate_form hq he j t
    simp only [ContinuousMap.add_apply,ContinuousMap.mul_apply,ContinuousMap.pow_apply]
    exact rad_pos hd hh h one_pos
  exact (analyticAt_snd.mul analyticAt_const).add hs

theorem analytic_velocity (hq : 2 ≤ q) (he : Even q) (first : Bool) (j : ℕ) :
    AnalyticAt ℝ (velocity first j q) start := by
  have hn : AnalyticAt ℝ (pathNom first) start := by
    cases first
    · exact analyticAt_snd
    exact analyticAt_const
  exact analyticAt_const.mul (hn.mul
    (inverse_analytic (analytic_div hq he first j) (start_pos hq he first j)))

end
end SmalePugh.Proof.Kinetics
end
