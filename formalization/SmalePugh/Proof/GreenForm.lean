module

public import SmalePugh.Proof.Chords
public import SmalePugh.Proof.Horizontal
import Mathlib.Tactic.FieldSimp

/-!
# An exact differential on each high oval

Adding the differential of the horizontal primitive to the return
integrand removes the horizontal component of the one-form.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Lens
open Support Support.Lens Support.Flow
@[expose] public section

namespace Horizontal
variable {α : ℝ} {S : BiPoly} (p : Horizontal α S) (R : BiPoly)

def form (x : Plane) := x.2^(α-1)*ev R x + p.Q x

theorem form_cont {x : Plane} (hx : 0 < x.2) : ContinuousAt (p.form R) x :=
  ((continuousAt_snd.rpow_const (Or.inl hx.ne')).mul (ev_cont R).continuousAt).add (p.cont x hx)

theorem form_deriv (t : ℝ) {z : ℝ} (hz : 0 < z) :
    HasDerivAt (fun u => p.form R (u,z)) (density α R S t z) t := by
  rw [density,(partial_t _ _ _).deriv]
  exact ((partial_t R t z).const_mul (z^(α-1))).add (p.across t z hz)

theorem form_integral (a b : ℝ) {z : ℝ} (hz : 0 < z) :
    (∫ t in a..b, density α R S t z) = p.form R (b,z)-p.form R (a,z) := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => p.form_deriv R t hz)
  apply ContinuousOn.intervalIntegrable
  intro t _
  exact ((density_cont α R S hz t).comp (f := fun s => (s,z))
    (continuousAt_id.prodMk continuousAt_const)).continuousWithinAt

end Horizontal

def circuit (α b s : ℝ) : Plane := point α s b

variable {α b : ℝ}

theorem circuit_C1 (hα : 0 < α) (hb : b ∈ Ioo 0 (peak α)) :
    ContDiff ℝ 1 (circuit α b) := by
  rw [contDiff_iff_contDiffAt]
  intro s
  exact (point_smooth hα s hb).comp (f := fun t => (t,b)) s (contDiffAt_id.prodMk contDiffAt_const)

namespace Frame
variable (A : Frame)

theorem base_safe (s : ℝ) (hb : b ∈ Ioo 0 (peak A.α)) : A.safe s b 0 := by
  have h := Ioo_subset_Ico_self hb
  have hr := A.ratio_spec s h
  exact ⟨hb,by simp,A.denom_pos h (Or.inr rfl) hr.1 hr.2⟩

theorem circuit_velocity (s : ℝ) (hb : b ∈ Ioo 0 (peak A.α)) :
    HasDerivAt (circuit A.α b)
      (A.duration s b 0 • A.divided 0 0 (point A.α s b)) s := by
  obtain ⟨v,hv,ha,hn⟩ := polar_deriv (b := fun _ => b) A.positive hb (mem_univ s)
    uniqueDiffWithinAt_univ (fun _ _ => hb) (hasDerivWithinAt_const _ _ _)
  rw [A.reconstruct (A.base_safe s hb) (zero_mul b) ha (by rw [zero_mul]; exact hn)] at hv
  exact hasDerivWithinAt_univ.mp hv

theorem drive_form (s : ℝ) (hb : b ∈ Ioo 0 (peak A.α)) :
    let x := point A.α s b
    let v := A.duration s b 0 • A.divided 0 0 x
    A.drive s b 0 = x.2^(A.α-1)*ev A.c.R₀ x*v.2 - x.2^A.α*ev A.c.S₀ x*v.1 := by
  let x := point A.α s b
  have he : x.2 = k x.1*A.ratio s b := (A.ratio_spec s (Ioo_subset_Ico_self hb)).2
  have hn := A.numerator_eq 0 he
  have hi := point_inside A.positive s hb
  have hk : k x.1 ≠ 0 := hi.kpos.ne'
  have hz : 0 < x.2 := hi.2.1
  have he₀ : A.invV x 0 = 0 := by simp [invV]
  rw [R,S,he₀,zero_mul,zero_mul,add_zero,add_zero] at hn
  have hd : A.den s b 0 ≠ 0 := (A.base_safe s hb).2.2.ne'
  have he' := (eq_div_iff hk).mpr ((mul_comm _ _).trans hn)
  change A.numerator x (A.ratio s b) 0 = _ at he'
  dsimp only [drive,divided,duration,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  rw [he',Real.rpow_sub hz,Real.rpow_one]
  have hz' := hz.ne'
  unfold x at *
  field_simp
  ring

theorem form_along (p : Horizontal A.α A.c.S₀) (s : ℝ) (hb : b ∈ Ioo 0 (peak A.α)) :
    HasDerivAt (A.signal b + p.P ∘ circuit A.α b)
      (p.form A.c.R₀ (circuit A.α b s) * deriv (fun t => (circuit A.α b t).2) s) s := by
  have h := A.circuit_velocity s hb
  have hd : HasDerivAt (fun t => (circuit A.α b t).2)
      (A.duration s b 0 • A.divided 0 0 (point A.α s b)).2 s :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s h
  convert (A.signal_deriv (Ioo_subset_Ico_self hb) s).add
    (p.along (point_inside A.positive s hb).2.1 h) using 1
  rw [hd.deriv,A.drive_form s hb]
  unfold Horizontal.form circuit
  ring

end Frame

end
end SmalePugh.Proof.Lens
end
