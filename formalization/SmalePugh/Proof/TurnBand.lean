module

public import SmalePugh.Proof.TurnEndpoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Uniform control on compact subsets between the inverse branches
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Compress
open Support Support.Flow Support.Lens Support.Compression Support.Planar
@[expose] public section

namespace Design
open Turn

variable (D : Design) {o : Bool} {σ δ e C r y : ℝ} {K : Set ℝ}

def secure (o : Bool) (σ e δ C r y : ℝ) : Prop :=
  0 < D.turnDen o σ e δ r y ∧ Squeezed o (drift (tilt o σ D.τ) e) (C*e) r
    (D.turnRHS o σ e δ r y)

theorem den_smooth (o : Bool) (σ e : ℝ)
    (hz : 1-δ^2*y ≠ 0) (hg : D.G (position o δ y) ≠ 0) :
    ContDiffAt ℝ 1 (fun z : ℝ × Plane => D.turnDen o σ e z.1 z.2.1 z.2.2) (δ,r,y) := by
  simp only [turnDen,C,clearedF,V,Y,W,place,position]
  fun_prop (disch := first | exact hz | exact hg)

theorem rhs_smooth (o : Bool) (σ e : ℝ)
    (hz : 1-δ^2*y ≠ 0) (hg : D.G (position o δ y) ≠ 0) (hd : 0 < D.turnDen o σ e δ r y) :
    ContDiffAt ℝ 1 (fun z : ℝ × Plane => D.turnRHS o σ e z.1 z.2.1 z.2.2) (δ,r,y) := by
  apply ContDiffAt.div _ (D.den_smooth o σ e hz hg) hd.ne'
  simp only [turnNum,X,B,clearedG,place,V,position]
  fun_prop

theorem secure_near (hη : 0 < D.η) (o : Bool) (hσ : σ ∈ signs) (he : 0 < e)
    (hr : r ∈ Ioo (0:ℝ) 1) (hq : |D.endQ o σ r/r| < C) (y : ℝ) :
    ∀ᶠ w : ℝ × Plane in 𝓝 (0,r,y), D.secure o σ e w.1 C w.2.1 w.2.2 := by
  have hg : D.G (position o 0 y) ≠ 0 := by simpa [position] using (D.pole_G hη o).ne'
  have hz : 1-(0:ℝ)^2*y ≠ 0 := by norm_num
  obtain ⟨hd,hlo,hhi⟩ := D.endpoint_control hη o hσ he hr hq y
  have hu := (D.den_smooth (r := r) o σ e hz hg).continuousAt.tendsto
  have hv := (D.rhs_smooth o σ e hz hg hd).continuousAt.tendsto
  have hw (b : ℝ) : ContinuousAt (fun w : ℝ × Plane =>
      speed o (drift (tilt o σ D.τ) e) b w.2.1) (0,r,y) := by
    unfold speed quad
    fun_prop (disch := exact (cubic_pos hr).ne')
  exact (hu.eventually (lt_mem_nhds hd)).and
    (((hw _).tendsto.eventually_lt hv hlo).and (hv.eventually_lt (hw _).tendsto hhi))

theorem secure_uniform (hη : 0 < D.η) (o : Bool) (hσ : σ ∈ signs) (he : 0 < e)
    (hK : IsCompact K) (hi : K ⊆ Ioo (0:ℝ) 1)
    (hq : ∀ r ∈ Ioo (0:ℝ) 1, |D.endQ o σ r/r| < C) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ r ∈ K, ∀ y ∈ Icc (0:ℝ) 1, D.secure o σ e δ C r y := by
  have hu := compact_uniform (x := (0:ℝ)) (hK.prod (isCompact_Icc (a := (0:ℝ)) (b := 1)))
    (P := fun δ z => D.secure o σ e δ C z.1 z.2)
    fun z hz => D.secure_near hη o hσ he (hi hz.1) (hq _ (hi hz.1)) z.2
  exact (hu.filter_mono nhdsWithin_le_nhds).mono fun _ h r hr y hy => h (r,y) ⟨hr,hy⟩

end Design

namespace Turn
variable {K : Set ℝ} {o : Bool} {l e C ε σ τ : ℝ}

theorem compact_sweep (hK : IsCompact K)
    (ht : ∀ a ∈ K, Trials o l C e ε (σ*a) (goal o σ τ (σ*a))) :
    ∃ B, IsCompact B ∧ B ⊆ Ioo (0:ℝ) 1 ∧
      ∀ a ∈ K, uIcc (start o e (σ*a)) (far o e ε (goal o σ τ (σ*a))) ⊆ B := by
  let A := fun a => start o e (σ*a)
  let B := fun a => far o e ε (goal o σ τ (σ*a))
  have ha : ContinuousOn A K := fun a h =>
    ((ht a h).input.smooth.continuousAt.comp (f := fun t => e*(σ*t))
      (by fun_prop)).continuousWithinAt
  have hb : ContinuousOn B K := by
    intro a h
    apply ContinuousAt.continuousWithinAt
    refine (ht a h).late.smooth.continuousAt.comp (f := fun t =>
      e*(goal o σ τ (σ*t)-margin ε (goal o σ τ (σ*t)))) ?_
    unfold margin goal
    fun_prop
  let f := fun z : Plane => (1-z.2)*A z.1 + z.2*B z.1
  let R := K ×ˢ Icc (0:ℝ) 1
  have hc : ContinuousOn f R := by
    have hh : MapsTo Prod.fst R K := fun _ h => h.1
    exact ((continuousOn_const.sub continuous_snd.continuousOn).mul
      (ha.comp continuous_fst.continuousOn hh)).add
      (continuous_snd.continuousOn.mul (hb.comp continuous_fst.continuousOn hh))
  refine ⟨f '' R,(hK.prod isCompact_Icc).image_of_continuousOn hc,?_,?_⟩
  · rintro _ ⟨⟨a,t⟩,⟨h,hu⟩,rfl⟩
    exact convex_Ioo (0:ℝ) 1 (ht a h).start_inside (ht a h).far_inside
      (sub_nonneg.mpr hu.2) hu.1 (sub_add_cancel _ _)
  intro a h r hr
  have he : Continuous (fun t => f (a,t)) := by simp only [f]; fun_prop
  have hm := intermediate_value_uIcc (a := (0:ℝ)) (b := 1) he.continuousOn
  rw [uIcc_of_le zero_le_one] at hm
  have h₀ : f (a,0) = A a := by simp [f]
  have h₁ : f (a,1) = B a := by simp [f]
  rw [h₀,h₁] at hm
  obtain ⟨t,hu,heq⟩ := hm hr
  exact ⟨(a,t),⟨h,hu⟩,heq⟩

end Turn

end
end SmalePugh.Proof.Compress
end
