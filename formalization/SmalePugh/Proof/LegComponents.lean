module

public import SmalePugh.Proof.OrderedLimits

/-!
# Component limits on either inverse branch
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Compress
open Support Support.Flow Support.Lens Support.Compression Support.Planar
@[expose] public section

variable {ι : Type} {l : Filter ι} {v : ι → Stages}
  {Y T : ι → ℝ} {y t σ : ℝ} {m n : ℕ} {p : Pair}

theorem height_limit (σ : ℝ) (hv : Tendsto v l stages) (hy : Tendsto Y l (𝓝 y)) :
    Tendsto (fun i => σ*((v i).2.1*Y i)) l (𝓝 0) := by
  simpa only [zero_mul,mul_zero] using
    ((((limit_e hv).mono_right nhdsWithin_le_nhds).mul hy).const_mul σ)

theorem u_limit (σ : ℝ) (o : Bool) (hv : Tendsto v l stages) (hy : Tendsto Y l (𝓝 y)) :
    Tendsto (fun i => branchU σ o ((v i).2.1*Y i)) l (𝓝 (centerU σ o)) := by
  have h := ((limit_e hv).mono_right nhdsWithin_le_nhds).mul hy
  rw [zero_mul] at h
  exact (branchU_limit σ o).comp h

namespace Family
variable (P : Family m n p) (τ : ℝ)

theorem G_limit (hv : Tendsto v l stages) (ht : Tendsto T l (𝓝 t)) :
    Tendsto (fun i => (P.design τ (v i).1).G (T i)) l (𝓝 1) :=
  graph_limit m ((limit_η hv).mono_right nhdsWithin_le_nhds) ht

theorem L_limit (hv : Tendsto v l stages) (ht : Tendsto T l (𝓝 t)) :
    Tendsto (fun i => (P.design τ (v i).1).L (T i)) l (𝓝 1) :=
  chord_limit m ((limit_η hv).mono_right nhdsWithin_le_nhds) ht

theorem theta_limit (hv : Tendsto v l stages) :
    Tendsto (fun i => (P.design τ (v i).1).theta (v i).2.1) l (𝓝 0) :=
  ((P.L_limit τ hv (tendsto_const_nhds (x := 1))).const_mul τ).div_atTop
    (log_limit.comp (limit_e hv))

theorem z_limit (σ : ℝ) (o : Bool) (hv : Tendsto v l stages) (ht : Tendsto T l (𝓝 t))
    (hy : Tendsto Y l (𝓝 y)) :
    Tendsto (fun i => (P.design τ (v i).1).G (T i)*branchU σ o ((v i).2.1*Y i)) l
      (𝓝 (centerU σ o)) := by
  simpa only [one_mul] using (P.G_limit τ hv ht).mul (u_limit σ o hv hy)

theorem B_limit (hσ : σ ∈ signs) (o : Bool) (hv : Tendsto v l stages)
    (ht : Tendsto T l (𝓝 t)) (hy : Tendsto Y l (𝓝 y)) :
    Tendsto (fun i => (P.design τ (v i).1).B (v i).2.1 (T i)
      (branchU σ o ((v i).2.1*Y i))) l (𝓝 (slope (pole o))) := by
  have hz := P.z_limit τ σ o hv ht hy
  have hl := P.L_limit τ hv ht
  have h := ((((hz.pow 2).const_mul (-3)).add ((hz.const_mul 6).mul hl)).sub
    ((hl.pow 2).const_mul 2)).add (((P.theta_limit τ hv).mul ht).mul (hz.sub hl))
  have he : -3*centerU σ o^2 + 6*centerU σ o*1-2*1^2+0*t*(centerU σ o-1) =
      slope (pole o) := by
    rw [centerU_eq,← F_slope hσ,(F_deriv _).deriv]
    ring
  rw [he] at h
  exact h

theorem C_limit (σ : ℝ) (o : Bool) (hv : Tendsto v l stages)
    (ht : Tendsto T l (𝓝 t)) (hy : Tendsto Y l (𝓝 y)) :
    Tendsto (fun i => (P.design τ (v i).1).C (T i) (branchU σ o ((v i).2.1*Y i))) l
      (𝓝 (F (centerU σ o))) := by
  have hz := P.z_limit τ σ o hv ht hy
  have hl := P.L_limit τ hv ht
  simpa only [F,mul_one] using! ((hz.sub hl).mul hz).mul ((hl.const_mul 2).sub hz)

theorem W_limit (hσ : σ ∈ signs) (o : Bool) (hv : Tendsto v l stages)
    (ht : Tendsto T l (𝓝 t)) (hy : Tendsto Y l (𝓝 y)) :
    Tendsto (fun i => (P.design τ (v i).1).W (T i) (branchU σ o ((v i).2.1*Y i))) l
      (𝓝 (if o then 0 else -meanB p)) := by
  have hz := P.z_limit τ σ o hv ht hy
  have hl := P.L_limit τ hv ht
  have h := (hz.const_mul (-meanB p)).mul ((hl.const_mul 2).sub hz)
  have he : -meanB p*centerU σ o*(2*1-centerU σ o) = (if o then 0 else -meanB p) := by
    rcases hσ with hsig | hsig <;> change σ = _ at hsig <;> cases o <;> norm_num [centerU,hsig]
  rw [he] at h
  exact h

theorem V_limit (σ : ℝ) (o : Bool) (hv : Tendsto v l stages)
    (ht : Tendsto T l (𝓝 t)) (hy : Tendsto Y l (𝓝 y)) :
    Tendsto (fun i => (P.design τ (v i).1).legV σ o (v i).2.1 (T i) (Y i)) l
      (𝓝 (if o then σ else y)) := by
  have hg := P.G_limit τ hv ht
  have hr := fun (o : Bool) => (root_limit o).comp (height_limit σ hv hy)
  cases o
  · simpa only [Design.legV,pole,Bool.false_eq_true,ite_false,zero_pow (by decide : 2 ≠ 0),
      sub_zero,div_one,one_mul] using!
      hg.mul (hy.div (((hr false).pow 2).const_sub 1) (by simp [pole]))
  · simpa only [Design.legV,pole,ite_true,one_mul,mul_one] using! hg.mul ((hr true).const_mul σ)

theorem X_limit (hσ : σ ∈ signs) (o : Bool) (hv : Tendsto v l stages)
    (ht : Tendsto T l (𝓝 t)) (hy : Tendsto Y l (𝓝 y)) :
    Tendsto (fun i => (P.design τ (v i).1).legX σ o (v i).2.1 (T i) (Y i)) l
      (𝓝 (if o then -2*σ else y-q p t)) := by
  have h := ((P.B_limit τ hσ o hv ht hy).mul (P.V_limit τ σ o hv ht hy)).sub
    (eval_limit P.Q hv ht hy σ o)
  cases o <;> norm_num [slope,pole] at h ⊢ <;> exact h

theorem Y_limit (hσ : σ ∈ signs) (o : Bool) (hv : Tendsto v l stages)
    (ht : Tendsto T l (𝓝 t)) (hy : Tendsto Y l (𝓝 y)) :
    Tendsto (fun i => (P.design τ (v i).1).legY σ o (v i).2.1 (T i) (Y i)) l
      (𝓝 (if o then 0 else -meanB p*y-(p.1.eval t-meanB p*q p t))) := by
  have h := ((P.W_limit τ hσ o hv ht hy).mul (P.V_limit τ σ o hv ht hy)).sub
    (eval_limit P.A hv ht hy σ o)
  cases o <;> simp only [Bool.false_eq_true,ite_false,ite_true,zero_mul,sub_zero] at h ⊢ <;> exact h

end Family
end
end SmalePugh.Proof.Compress
end
