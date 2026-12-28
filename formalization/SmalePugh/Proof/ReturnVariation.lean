module

public import SmalePugh.Proof.RegularParameters
import Mathlib.Tactic.Linarith

/-!
# Parameter derivative of the Abel return as an inhomogeneous linear equation
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Generic
open SmalePugh.Support SmalePugh.Support.Growth
@[expose] public section


open Arc

abbrev Band := Arc 0 1 ℝ
abbrev Index := uIcc (0:ℝ) 1

def lift (P : Polynomial ℝ) : Band := Arc.coeff 0 1 P

@[simp] theorem lift_eval (P : Polynomial ℝ) (t : Index) : lift P t = P.eval (t:ℝ) := rfl

theorem lift_rate (P : Polynomial ℝ) : Rate (lift P) (lift P.derivative) := by
  intro t ht
  rw [out_mem _ ht,lift_eval]
  exact (P.hasDerivAt t).hasDerivWithinAt.congr
    (fun _ hs => out_mem _ hs) (out_mem _ ht)

def linear (A B X : Band) := 3*A*X^2 + 2*B*X

variable {p : ℝ → Pair} {s x : ℝ} {A B X : ℝ → Band} {Y Z V : Band}

theorem rate_diff (ha : HasDerivAt A Y s) (hb : HasDerivAt B Z s) (hx : HasDerivAt X V s)
    (h : ∀ᶠ u in 𝓝 s, IVP (A u) (B u) x (X u)) :
    V (initial 0 1) = 0 ∧ Rate V
      (linear (A s) (B s) (X s)*V + (Y*X s^3 + Z*X s^2)) := by
  let F (u : ℝ) := law (A u) (B u) (X u)
  let W := linear (A s) (B s) (X s)*V + (Y*X s^3 + Z*X s^2)
  have hf : HasDerivAt F W s := by
    convert (ha.mul (hx.pow 3)).add (hb.mul (hx.pow 2)) using 1
    · rfl
    unfold W linear
    simp only [Pi.pow_apply]
    push_cast
    ring
  have hg : HasDerivAt (fun u => J (F u)) (J W) s :=
    (J (K := ℝ) (a := 0) (b := 1)).hasFDerivAt.comp_hasDerivAt _ hf
  have he : V = J W := hx.unique ((hg.const_add (const 0 1 x)).congr_of_eventuallyEq
    (h.mono fun _ hu => hu.integral))
  change V (initial 0 1) = 0 ∧ Rate V W
  rw [he]
  exact ⟨J_initial _,rate_J _⟩

theorem Family.variation (h : Family p) (hx : x ∈ domain (p s) 0)
    (ha : HasDerivAt (fun u => lift (p u).1) Y s) (hb : HasDerivAt (fun u => lift (p u).2) Z s) :
    ∃ X V : Band, IVP (lift (p s).1) (lift (p s).2) x X ∧
      V (initial 0 1) = 0 ∧ Rate V
        (linear (lift (p s).1) (lift (p s).2) X*V + (Y*X^3+Z*X^2)) ∧
      deriv (fun u => ret (p u) 0 x) s = V (final 0 1) := by
  obtain ⟨hA,hB⟩ := h 0 1 s
  obtain ⟨u,hu,_,hv⟩ := Arc.analytic_ivp hA hB (analyticAt_const (v := x))
    (Arc.ivp_of_solves (path_solves hx))
  have hd := hu.differentiableAt.hasDerivAt
  obtain ⟨he,hr⟩ := rate_diff ha hb hd hv
  have hh : HasDerivAt (fun r => u r (final 0 1)) (deriv u s (final 0 1)) s :=
    (ContinuousMap.evalCLM ℝ (M := ℝ) (final 0 1)).hasFDerivAt.comp_hasDerivAt _ hd
  exact ⟨_,_,hv.self_of_nhds,he,hr,(hh.congr_of_eventuallyEq (hv.mono fun _ ht => ht.ret_eq.symm)).deriv⟩

theorem finish_pos {g y w : Band} (hy : y (initial 0 1) = 0)
    (h : Rate y (g*y+w)) (hw : ∀ t, 0 ≤ w t) (hw' : ∃ t, 0 < w t) : 0 < y (final 0 1) := by
  have h' : Rate y (g*y+const 0 1 1*w) := h.congr (by
    rw [show const 0 1 (1:ℝ) = (1:Band) by ext; simp,one_mul])
  obtain ⟨m,hm,he⟩ := Arc.response zero_lt_one hw hw' hy h'
  rwa [he,one_mul]

end
end SmalePugh.Proof.Generic
end
