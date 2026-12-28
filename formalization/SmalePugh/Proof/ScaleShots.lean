module

public import SmalePugh.Proof.FlooredVariation
import Mathlib.Tactic.Linarith

/-!
# First-order and unscaled limits of the two families of shots
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Scales
open SmalePugh.Support
@[expose] public section


open Polynomial Nodes Kinetics Gaps Support.Growth Real Scalar

namespace Level
variable {d : Construction} {z : ℝ} (a : Level d z)


variable {α : Type} {l : Filter α} {δ r : α → ℝ} {p : α → Control} {v : Control}
    {c : ℝ} {i : Bool} {X Y : ℝ → ℝ}

theorem first_shot (hδ : Tendsto δ l pointFilter) (hp : Tendsto p l (𝓝 v))
    (hc : c ∈ unitSeg) (hx : Derives X (a.rate i) unitSeg)
    (hy : Derives Y (a.variation i v) unitSeg)
    (hr : Tendsto (fun j => (r j-X c)/d.θ (δ j)) l (𝓝 (Y c))) :
    TendstoUniformlyOn
      (fun j t => (d.shot (δ j) (p j) i z c (r j) t-X t)/d.θ (δ j)) Y l unitSeg := by
  let f j := d.shot (δ j) (p j) i z c (r j)
  let F j := (d.drive (δ j) (p j) i z).field (δ j) (d.h (δ j)) (d.τ (δ j))
  have hb : ∀ᶠ j in l, Based (F j) c (r j) (f j) := by
    filter_upwards [hδ.eventually self_mem_nhdsWithin] with j hj
    exact (d.drive _ _ _ _).based _ hj (d.τ_pos hj) hc _
  refine integrated (V := fun j t => (F j t (f j t)-a.rate i t)/d.θ (δ j)) hc hy ?_ ?_ ?_
  · filter_upwards [hb] with j hj t ht
    exact ((hj.2 t ht).sub (hx t ht)).div_const _
  · exact hr.congr' (hb.mono fun j hj => by
      change (r j-X c)/d.θ (δ j) = (f j c-X c)/d.θ (δ j)
      rw [hj.1])
  intro t ht
  have hu := (a.field_first (hδ.comp tendsto_fst) (hp.comp tendsto_fst)
    (tendsto_snd (g := 𝓝 t)) ht (fun w : α × ℝ => f w.1 w.2) i).sub
    (((a.var_cont i v).tendsto t).comp tendsto_snd)
  rw [sub_self] at hu
  exact hu

theorem zeroth_shot (hδ : Tendsto δ l pointFilter) (hp : Tendsto p l (𝓝 v))
    (hc : c ∈ unitSeg) (hx : Derives X (a.rate i) unitSeg)
    (hr : Tendsto r l (𝓝 (X c))) :
    TendstoUniformlyOn (fun j => d.shot (δ j) (p j) i z c (r j)) X l unitSeg := by
  let E : Drive := ⟨C z + d.b.H^2,0,C (-sgn i)*d.g⟩
  have hu : Drive.Varies l (fun j => d.drive (δ j) (p j) i z) E := by
    constructor
    · intro t
      simp only [E,d.drive_eval,eval_add,eval_C,eval_pow]
      exact (d.F_limit (hδ.comp tendsto_fst) tendsto_snd).const_add _
    · intro t
      simp only [Construction.drive,E,eval_zero]
      exact d.force_limit (hδ.comp tendsto_fst) (hp.comp tendsto_fst) tendsto_snd
    intro t
    simp only [Construction.drive,E,eval_mul,eval_C]
    exact (d.drag_limit (hδ.comp tendsto_fst) (hp.comp tendsto_fst) tendsto_snd).const_mul _
  have hh : Tendsto (fun j => d.h (δ j)/δ j) l (𝓝 0) := by
    simpa only [Construction.h,pow_one] using pow_ratio (hδ.mono_right nhdsWithin_le_nhds)
      (show 1 < d.q by have := d.qlarge; omega)
  have ht : Tendsto (fun j => d.τ (δ j)) l pointFilter :=
    tendsto_nhdsWithin_iff.mpr ⟨d.τ_small.comp hδ,
      (hδ.eventually self_mem_nhdsWithin).mono fun _ h => d.τ_pos h⟩
  refine shot_convergence (h := fun j => d.h (δ j)) hc hu hδ hh ht hr hx (a.rate_cont i) ?_
  intro t ht
  simp only [E,eval_zero,eval_add,eval_mul,eval_C,eval_pow,zero_add,← a.square,
    sqrt_sq (a.nonneg t ht).self_of_nhds,rate]

theorem actual_shot (hδ : Tendsto δ l pointFilter) (hp : Tendsto p l (𝓝 v))
    (hc : c ∈ unitSeg) (hx : Derives X (a.rate i) unitSeg)
    (hr : Tendsto r l (𝓝 (X c))) :
    ∀ᶠ j in l, Correction (d.drive (δ j) (p j) i z) (d.h (δ j)) (d.τ (δ j))
      (d.shot (δ j) (p j) i z c (r j)) := by
  refine take_correction hδ (a.zeroth_shot hδ hp hc hx hr) hx.cont ?_
  filter_upwards [hδ.eventually self_mem_nhdsWithin] with j hj
  exact ((d.drive _ _ _ _).based _ hj (d.τ_pos hj) hc _).2

end Level

end
end SmalePugh.Proof.Scales
end
