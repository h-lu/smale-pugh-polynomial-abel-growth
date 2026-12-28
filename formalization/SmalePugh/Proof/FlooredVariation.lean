module

public import SmalePugh.Proof.ReferenceLevel
import Mathlib.Tactic.Linarith

/-!
# Uniform first variation of the clipped square root in moving time
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Scales
open SmalePugh.Support
@[expose] public section


open Polynomial Nodes Kinetics Gaps Support.Growth Real Scalar

def radicand (d : Construction) (z δ t y : ℝ) :=
  z+(d.F δ).eval t+2*d.h δ*clip (fun _ => 0) δ⁻¹ t y

def amplitude (d : Construction) (z δ t y : ℝ) :=
  floorRoot (d.τ δ) (radicand d z δ t y)

namespace Level
variable {d : Construction} {z : ℝ} (a : Level d z)
    {α : Type} {l : Filter α} {δ x : α → ℝ} {t : ℝ}

theorem rad_limit (hδ : Tendsto δ l pointFilter) (hx : Tendsto x l (𝓝 t)) (Y : α → ℝ) :
    Tendsto (fun i => radicand d z (δ i) (x i) (Y i)) l (𝓝 (a.R t ^ 2)) := by
  have hh : Tendsto (fun i => d.h (δ i)/δ i) l (𝓝 0) := by
    simpa only [Construction.h,pow_one] using pow_ratio (hδ.mono_right nhdsWithin_le_nhds)
      (show 1 < d.q by have := d.qlarge; omega)
  have hv := ((d.F_limit hδ hx).const_add z).add
    (clipped_small (h := fun i => d.h (δ i)) hδ hh Y x)
  rw [add_zero,← a.square] at hv
  exact hv

theorem amp_limit (hδ : Tendsto δ l pointFilter) (hx : Tendsto x l (𝓝 t)) (ht : t ∈ unitSeg)
    (Y : α → ℝ) : Tendsto (fun i => amplitude d z (δ i) (x i) (Y i)) l (𝓝 (a.R t)) :=
  floor_base (d.τ_small.comp hδ) (a.rad_limit hδ hx Y) (a.nonneg _ ht).self_of_nhds

theorem rad_first (hδ : Tendsto δ l pointFilter) (hx : Tendsto x l (𝓝 t)) (Y : α → ℝ) :
    Tendsto (fun i => (radicand d z (δ i) (x i) (Y i)-a.R (x i)^2)/d.θ (δ i)) l
      (𝓝 (2*(d.b.H.eval t ^ 2*d.sm.T.eval t))) := by
  have hh : Tendsto (fun i => d.θ (δ i)/δ i) l (𝓝 0) := by
    simpa only [Construction.θ,pow_one] using pow_ratio (hδ.mono_right nhdsWithin_le_nhds)
      (show 1 < d.half from d.half_large)
  have hv := (d.F_first hδ hx).add (clipped_small (h := fun i => d.θ (δ i)) hδ hh Y x)
  rw [add_zero,mul_assoc] at hv
  refine hv.congr' ?_
  filter_upwards [hδ.eventually self_mem_nhdsWithin] with i hi
  have hp := d.θ_pos (show 0 < δ i from hi)
  rw [radicand,a.square,d.h_eq]
  field_simp
  ring

theorem amp_first (hδ : Tendsto δ l pointFilter) (hx : Tendsto x l (𝓝 t)) (ht : t ∈ unitSeg)
    (Y : α → ℝ) :
    Tendsto (fun i => a.R (x i)*(amplitude d z (δ i) (x i) (Y i)-a.R (x i))/d.θ (δ i)) l
      (𝓝 (d.b.H.eval t ^ 2*d.sm.T.eval t)) := by
  refine floor_first (d.τ_small.comp hδ) (a.rad_limit hδ hx Y) (a.nonneg _ ht).self_of_nhds
    ((a.cr.tendsto _).comp hx) (hx.eventually (a.nonneg _ ht)) (a.rad_first hδ hx Y) ?_ ?_
  · simp only [Construction.τ,Construction.θ,← pow_mul]
    apply pow_ratio (hδ.mono_right nhdsWithin_le_nhds)
    unfold Construction.order
    omega
  intro he
  simp [a.zero t he]


theorem field_expansion {δ : ℝ} (hp : 0 < δ) (v : Control) (i : Bool) (t y : ℝ) :
    ((d.drive δ v i z).field δ (d.h δ) (d.τ δ) t y - a.rate i t)/d.θ δ =
      (d.P δ).eval t*(d.A v).eval t - sgn i *
        ((d.B v).eval t*amplitude d z δ t y +
          a.G t*(a.R t*(amplitude d z δ t y-a.R t)/d.θ δ)) := by
  have hh := d.θ_pos hp
  simp only [Drive.field,clamped,Drive.rhs,d.drive_eval]
  change ((d.forcing δ v).eval t + (C (-sgn i) * d.drag δ v).eval t *
    amplitude d z δ t y - a.rate i t)/d.θ δ = _
  rw [d.force_eval,eval_mul,eval_C,d.drag_eval,rate,a.factor]
  field_simp
  ring

theorem field_first {p : α → Control} {v : Control} (hδ : Tendsto δ l pointFilter)
    (hp : Tendsto p l (𝓝 v)) (hx : Tendsto x l (𝓝 t)) (ht : t ∈ unitSeg)
    (Y : α → ℝ) (i : Bool) :
    Tendsto (fun j => ((d.drive (δ j) (p j) i z).field (δ j) (d.h (δ j)) (d.τ (δ j))
      (x j) (Y j) - a.rate i (x j))/d.θ (δ j)) l (𝓝 (a.variation i v t)) := by
  have hh := ((d.P_limit (hδ.mono_right nhdsWithin_le_nhds) hx).mul (d.A_limit hp hx)).sub
    ((((d.B_limit hp hx).mul (a.amp_limit hδ hx ht Y)).add
      (((a.cg.tendsto _).comp hx).mul (a.amp_first hδ hx ht Y))).const_mul (sgn i))
  exact hh.congr' ((hδ.eventually self_mem_nhdsWithin).mono
    fun j hj => (a.field_expansion hj (p j) i (x j) (Y j)).symm)


end Level

end
end SmalePugh.Proof.Scales
end
