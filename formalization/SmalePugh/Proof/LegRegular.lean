module

public import SmalePugh.Proof.LegMotion

/-!
# Local smoothness of the height equations on the safe set
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Compress.Design
open Support Support.Flow Support.Lens Support.Compression Support.Planar
@[expose] public section

variable (D : Design) {σ e δ : ℝ} {o : Bool}

@[fun_prop] theorem X_cont (e : ℝ) : Continuous (Function.uncurry (D.X e)) := by
  unfold Function.uncurry X B V place clearedG
  fun_prop

@[fun_prop] theorem X_C1 (e : ℝ) : ContDiff ℝ 1 (Function.uncurry (D.X e)) := by
  unfold Function.uncurry X B V place clearedG
  fun_prop

@[fun_prop] theorem Y_C1 (e : ℝ) : ContDiff ℝ 1 (Function.uncurry (D.Y e)) := by
  unfold Function.uncurry Y W V place
  fun_prop

@[fun_prop] theorem C_C1 : ContDiff ℝ 1 (Function.uncurry D.C) := by
  unfold Function.uncurry C clearedF
  fun_prop

theorem legV_smooth {x : Plane} (hh : Good o (σ*(e*x.2))) :
    ContDiffAt ℝ 1 (fun z : Plane => D.legV σ o e (time o δ z.1) z.2) x := by
  have hr : ContDiffAt ℝ 1 (fun z : Plane => root o (σ*(e*z.2))) x :=
    hh.smooth.comp _ (f := fun z : Plane => σ*(e*z.2)) (by fun_prop)
  unfold legV
  split
  · fun_prop
  next h =>
    have hn : 1-root o (σ*(e*x.2))^2 ≠ 0 := by
      have hw := window_bounds hh.1
      rw [ite_eq_right h] at hw
      nlinarith [hw.1,hw.2]
    fun_prop (disch := exact hn)

theorem motion_smooth (hη : 0 < D.η) (hδ : Small δ) {x : Plane}
    (hs : D.Safe σ o e δ x.1 x.2) :
    ContDiffAt ℝ 1 (Function.uncurry (D.motion σ o e δ)) x := by
  have hx : D.legX σ o e (time o δ x.1) x.2 ≠ 0 :=
    right_ne_zero_of_mul (right_ne_zero_of_mul hs.2.ne')
  have ht := time_inside hδ o x.1
  have hg := (D.G_pos hη ht.1.le).ne'
  have hk := (Lens.k_pos ht).ne'
  have hr : ContDiffAt ℝ 1 (fun z : Plane => root o (σ*(e*z.2))) x :=
    hs.1.smooth.comp _ (f := fun z : Plane => σ*(e*z.2)) (by fun_prop)
  have hu : ContDiffAt ℝ 1 (fun z : Plane => branchU σ o (e*z.2)) x :=
    (branchU_smooth hs.1).comp _ (f := fun z : Plane => e*z.2) (by fun_prop)
  have hv := D.legV_smooth (δ := δ) hs.1
  have hX : ContDiffAt ℝ 1 (fun z : Plane => D.legX σ o e (time o δ z.1) z.2) x := by
    simp only [legX,B,place,clearedG]
    fun_prop
  have hY : ContDiffAt ℝ 1 (fun z : Plane => D.legY σ o e (time o δ z.1) z.2) x := by
    simp only [legY,W,place]
    fun_prop
  have hc : ContDiffAt ℝ 1 (fun z : Plane => kick o δ z.1) x := by
    have h : ContDiff ℝ 1 k := by unfold k; fun_prop
    unfold kick
    fun_prop (disch := exact hk)
  unfold Function.uncurry
  simp only [motion,slope,dk,C,clearedF]
  fun_prop (disch := first | exact hx | exact hg)

end
end SmalePugh.Proof.Compress.Design
end
