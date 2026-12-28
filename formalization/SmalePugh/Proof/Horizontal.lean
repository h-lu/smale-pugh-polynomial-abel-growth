module

public import SmalePugh.Proof.HighReturn
import Mathlib.Tactic.FieldSimp

/-!
# Horizontal primitives on the positive half plane

For the term z^α S(t,z) we integrate in t, then differentiate the
primitive in z. The two partial derivatives follow monomial by monomial.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Lens
open Support Support.Lens Support.Flow
@[expose] public section

variable {α t z : ℝ}

theorem partial_t (p : BiPoly) (t z : ℝ) :
    HasDerivAt (fun s => val p s z) (fderiv ℝ (ev p) (t,z) (1,0)) t :=
  ((ev_smooth p).differentiable one_ne_zero (t,z)).hasFDerivAt.comp_hasDerivAt t
    (f := fun r => (r,z)) ((hasDerivAt_id' t).prodMk (hasDerivAt_const _ _))

theorem partial_z (p : BiPoly) (t z : ℝ) :
    HasDerivAt (fun s => val p t s) (fderiv ℝ (ev p) (t,z) (0,1)) z :=
  ((ev_smooth p).differentiable one_ne_zero (t,z)).hasFDerivAt.comp_hasDerivAt z
    (f := fun r => (t,r)) ((hasDerivAt_const _ _).prodMk (hasDerivAt_id' z))

theorem weighted_z (p : BiPoly) (α t : ℝ) (hz : 0 < z) :
    HasDerivAt (fun s => s^α * val p t s)
      (1*α*z^(α-1)*val p t z+z^α*fderiv ℝ (ev p) (t,z) (0,1)) z :=
  ((hasDerivAt_id' z).rpow_const (Or.inl hz.ne')).mul (partial_z p t z)

def density (α : ℝ) (R S : BiPoly) (t z : ℝ) :=
  z^(α-1) * deriv (fun s => val R s z) t + deriv (fun y => y^α * val S t y) z

theorem density_cont (α : ℝ) (R S : BiPoly) (hz : 0 < z) (t : ℝ) :
    ContinuousAt (Function.uncurry (density α R S)) (t,z) := by
  let f (x : Plane) := x.2^(α-1)*fderiv ℝ (ev R) x (1,0) +
    (1*α*x.2^(α-1)*ev S x+x.2^α*fderiv ℝ (ev S) x (0,1))
  have hc (p : BiPoly) (v : Plane) : Continuous (fun x => fderiv ℝ (ev p) x v) :=
    ((ev_smooth p).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have ht (a : ℝ) : ContinuousAt (fun x : Plane => x.2^a) (t,z) :=
    continuous_snd.continuousAt.rpow_const (Or.inl hz.ne')
  have hf : ContinuousAt f (t,z) :=
    ((ht _).mul (hc _ _).continuousAt).add
      ((((continuousAt_const.mul continuousAt_const).mul (ht _)).mul (ev_cont _).continuousAt).add
        ((ht _).mul (hc _ _).continuousAt))
  apply hf.congr
  filter_upwards [continuous_snd.continuousAt.tendsto.eventually
    (lt_mem_nhds hz)] with x hx
  simp only [f,Function.uncurry,density,(partial_t _ _ _).deriv,
    (weighted_z _ _ _ hx).deriv,ev]

structure Horizontal (α : ℝ) (S : BiPoly) where
  P : Plane → ℝ
  Q : Plane → ℝ
  cont : ∀ x : Plane, 0 < x.2 → ContinuousAt Q x
  along : ∀ {s : ℝ} {x : ℝ → Plane} {v : Plane}, 0 < (x s).2 → HasDerivAt x v s →
    HasDerivAt (P ∘ x) ((x s).2^α * ev S (x s)*v.1 + Q (x s)*v.2) s
  across : ∀ t z : ℝ, 0 < z → HasDerivAt (fun u => Q (u,z))
    (deriv (fun y => y^α * val S t y) z) t

namespace Horizontal

def add {p q : BiPoly} (h : Horizontal α p) (g : Horizontal α q) :
    Horizontal α (p+q) where
  P := h.P+g.P
  Q := h.Q+g.Q
  cont x hx := (h.cont x hx).add (g.cont x hx)
  along := by
    intro s x v hx hv
    convert (h.along hx hv).add (g.along hx hv) using 1
    · rfl
    simp only [ev,val,map_add,Pi.add_apply]
    ring
  across := by
    intro t z hz
    convert (h.across t z hz).add (g.across t z hz) using 1
    have he : (fun y => y^α * val (p+q) t y) =
        (fun y => y^α * val p t y) + (fun y => y^α * val q t y) := by
      funext y
      simp only [val,map_add,Pi.add_apply,mul_add]
    rw [he,deriv_add (weighted_z p α t hz).differentiableAt
      (weighted_z q α t hz).differentiableAt]

theorem monomial {S : BiPoly} {a : ℝ} {n m : ℕ}
    (h : ∀ t z, val S t z = a*(t^n*z^m)) (α : ℝ) : Nonempty (Horizontal α S) := by
  let F (t : ℝ) := t^(n+1)/((n:ℝ)+1)
  let G (z : ℝ) := a*z^α*z^m
  let H (z : ℝ) := a*(1*α*z^(α-1))*z^m+a*z^α*((m:ℝ)*z^(m-1)*1)
  have hF (t) : HasDerivAt F (t^n) t := by
    convert ((hasDerivAt_id' t).pow (n+1)).div_const ((n:ℝ)+1) using 1
    simp only [Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel,mul_one]
    field_simp
  have hG {z} (hz : 0 < z) : HasDerivAt G (H z) z :=
    (((hasDerivAt_id' z).rpow_const (Or.inl hz.ne')).const_mul a).mul
      ((hasDerivAt_id' z).pow m)
  refine ⟨fun x => F x.1 * G x.2,fun x => F x.1 * H x.2,?_,?_,?_⟩
  · intro x hx
    have hpow (r : ℝ) : ContinuousAt (fun y : Plane => y.2^r) x :=
      continuous_snd.continuousAt.rpow_const (Or.inl hx.ne')
    unfold F H
    fun_prop (disch := exact Or.inl hx.ne')
  · intro s x v hx hv
    have ht : HasDerivAt (fun s => (x s).1) v.1 s :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s hv
    have hz : HasDerivAt (fun s => (x s).2) v.2 s :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s hv
    convert ((hF _).comp s ht).mul ((hG hx).comp s hz) using 1
    · rfl
    simp only [Function.comp_apply,ev,h,G]
    ring
  · intro t z hz
    have he : (fun y => y^α*val S t y) = fun y => t^n*G y := by
      funext y; rw [h]; unfold G; ring
    rw [he,((hG hz).const_mul (t^n)).deriv]
    exact (hF t).mul_const (H z)

theorem exists_horizontal (α : ℝ) (S : BiPoly) : Nonempty (Horizontal α S) := by
  induction S using MvPolynomial.induction_on' with
  | monomial u a =>
    apply monomial (a := a) (n := u 0) (m := u 1) _ α
    intro t z
    rw [val,MvPolynomial.eval_monomial,Finsupp.prod_fintype _ _ (by simp),Fin.prod_univ_two]
    simp
  | add _ _ h g => exact ⟨add h.some g.some⟩

end Horizontal

end
end SmalePugh.Proof.Lens
end
