module

public import SmalePugh.Proof.TransverseDivision
import Mathlib.Tactic.Linarith

/-!
# Analytic separation of the two means and both center strata
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Cub
open SmalePugh.Support SmalePugh.Support.Cubic
@[expose] public section

open Polynomial

def shift (x : Chart) (a b : ℝ) : Chart :=
  ![x 0,x 1,x 2,x 3,x 4,x 5,x 6,a,b]

theorem shift_self (x : Chart) : shift x (x 7) (x 8) = x := by
  funext i; fin_cases i <;> rfl

theorem shift_slice (x : Chart) (hx : x 0^2+x 1^2 = 1) :
    shift x 0 0 = slice x (x 2) (x 6) x.beta :=
  (slice_recover (shift x 0 0) hx rfl rfl).symm

def alongA (y : Chart × ℝ) := I (shift y.1 y.2 0).data
def alongB (y : Chart × ℝ) := I (shift y.1 (y.1 7) y.2).data
def coefA (x : Chart) := paramDiff alongA (x,x 7)
def coefB (x : Chart) := paramDiff alongB (x,x 8)

theorem alongA_family (y : Chart × ℝ) : HolomorphicFamily alongA y 0 :=
  (chart_family _).comp (q := y) (u := fun z => shift z.1 z.2 0)
    (by
      apply ContDiffAt.analyticAt
      rw [contDiffAt_pi]
      intro i; fin_cases i <;> simp [shift] <;> fun_prop)

theorem alongB_family (y : Chart × ℝ) : HolomorphicFamily alongB y 0 :=
  (chart_family _).comp (q := y) (u := fun z => shift z.1 (z.1 7) z.2)
    (by
      apply ContDiffAt.analyticAt
      rw [contDiffAt_pi]
      intro i; fin_cases i <;> simp [shift] <;> fun_prop)

theorem A_family (x : Chart) : HolomorphicFamily coefA x 0 :=
  (holomorphic_paramDiff (alongA_family _) (alongA_family _)).comp
    (q := x) (u := fun y => (y,y 7)) (by apply ContDiffAt.analyticAt; fun_prop)

theorem B_family (x : Chart) : HolomorphicFamily coefB x 0 :=
  (holomorphic_paramDiff (alongB_family _) (alongB_family _)).comp
    (q := x) (u := fun y => (y,y 8)) (by apply ContDiffAt.analyticAt; fun_prop)

theorem coefAB (x : Chart) (z : ℂ) : (x 8 : ℂ)*coefB x z + x 7*coefA x z =
    I x.data z - I (shift x 0 0).data z := by
  rw [coefA,coefB,paramDiff_spec,paramDiff_spec]
  simp only [alongA,alongB,shift_self,sub_add_sub_cancel]

theorem divided (x : Chart) :
    ∀ᶠ y : Chart × ℂ in 𝓝 (x,0), y.1 0^2 + y.1 1^2 = 1 →
      I y.1.data y.2 = y.1 8 * coefB y.1 y.2 + y.1 7 * coefA y.1 y.2 +
        y.1 2 * (y.1 6 * I₁ y.1 y.2 + y.1.beta * I₂ y.1 y.2) := by
  filter_upwards [transverse x] with ⟨u,z⟩ h hu
  dsimp only at *
  rw [coefAB,shift_slice u hu,h,sub_add_cancel]

theorem division : Division := by
  intro x _
  obtain ⟨r,hr,he⟩ := family_radius (((I₁_family x).near.and ((I₂_family x).near.and
    ((A_family x).near.and (B_family x).near))).and (divided x))
  refine ⟨r,coefA,coefB,hr,?_,fun y hy h z hz => (he y hy z hz).2 h.1⟩
  intro f hf
  have hg : ∀ y ∈ Metric.ball x r, ∀ z ∈ disc r, HolomorphicFamily f y z := by
    intro y hy z hz
    obtain ⟨h₁,h₂,h₃,h₄⟩ := (he y hy z hz).1
    simp only [mem_insert_iff,mem_singleton_iff] at hf
    rcases hf with rfl|rfl|rfl|rfl
    · exact h₁
    · exact h₂
    · exact h₃
    · exact h₄
  exact ⟨fun _ hw => (hg _ hw.1 _ hw.2).joint,fun _ hy _ hz => (hg _ hy _ hz).slice⟩

end
end SmalePugh.Proof.Cub
end
