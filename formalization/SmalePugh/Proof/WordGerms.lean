module

public import SmalePugh.Support.Words
public import SmalePugh.Proof.AnalyticDivision
import Mathlib.Tactic.Linarith

/-!
# Local coefficients of analytic motions on the positive half-line
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Fusion
open SmalePugh.Support.Growth
@[expose] public section


abbrev GermFn := ℝ × ℝ → ℝ

variable {z : ℝ} {p q : ℕ} {F G A B : GermFn} {f g : ℝ → ℝ}

def atZero (F : GermFn) (x : ℝ) := F (0,x)

def Head (z : ℝ) (p : ℕ) (f : ℝ → ℝ) (F : GermFn) : Prop :=
  ∃ H : GermFn, AnalyticAt ℝ H (0,z) ∧ atZero H =ᶠ[𝓝 z] f ∧
    ∀ᶠ w in 𝓝 ((0,z) : ℝ × ℝ), F w = w.1^p * H w

theorem factor (h : AnalyticAt ℝ F (0,z)) :
    ∃ H : GermFn, AnalyticAt ℝ H (0,z) ∧
      ∀ w : ℝ × ℝ, F w = atZero F w.2 + w.1 * H w := by
  let G (w : ℝ × ℝ) := F w.swap
  have hG : AnalyticAt ℝ G (z,0) :=
    h.comp (f := fun w : ℝ × ℝ => w.swap) (analyticAt_snd.prod analyticAt_fst)
  refine ⟨fun w => Secant.diff G w.swap,?_,fun w => ?_⟩
  · have ht : AnalyticAt ℝ ((Secant.diff G) ∘ (fun w : ℝ × ℝ => w.swap)) (0,z) := (Secant.analytic_diff_zero (f := G) hG).comp (f := fun w : ℝ × ℝ => w.swap) (analyticAt_snd.prod analyticAt_fst)
    exact ht
  have hd : w.1 * Secant.diff G w.swap = F w - atZero F w.2 := Secant.diff_spec G w.swap
  rw [hd,add_sub_cancel]

theorem Head.analytic (h : Head z p f F) : AnalyticAt ℝ f z := by
  obtain ⟨H,hH,he,_⟩ := h
  exact (hH.comp (f := fun x => (0,x)) (analyticAt_const.prod analyticAt_id)).congr he

theorem Head.swap (h : Head z p f (A-B)) : Head z p (-f) (B-A) := by
  obtain ⟨H,hH,he,hd⟩ := h
  refine ⟨-H,hH.neg,he.mono fun x hx => congrArg Neg.neg hx,?_⟩
  filter_upwards [hd] with w hw
  simpa only [neg_sub,Pi.neg_apply,mul_neg,Pi.sub_apply] using congrArg Neg.neg hw

theorem Head.add (h : Head z p f F) (k : Head z p g G) : Head z p (f+g) (F+G) := by
  obtain ⟨H,hH,he,hd⟩ := h
  obtain ⟨K,hK,ke,kd⟩ := k
  refine ⟨H+K,hH.add hK,he.add ke,?_⟩
  filter_upwards [hd,kd] with w hw kw
  simp only [Pi.add_apply,hw,kw,mul_add]

theorem Head.raise (h : Head z p 0 F) : ∃ f, Head z (p+1) f F := by
  obtain ⟨H,hH,he,hd⟩ := h
  obtain ⟨K,hK,hk⟩ := factor hH
  refine ⟨atZero K,K,hK,EventuallyEq.rfl,?_⟩
  filter_upwards [hd,(continuous_snd.tendsto ((0,z) : ℝ × ℝ)).eventually he] with w hw kw
  rw [hw,hk,kw,Pi.zero_apply,zero_add,pow_succ,mul_assoc]

theorem Head.lower (h : Head z q f F) (hp : p < q) : Head z p 0 F := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hp.le
  obtain ⟨H,hH,_,hd⟩ := h
  refine ⟨fun w => w.1^k * H w,(analyticAt_fst.pow _).mul hH,?_,?_⟩
  · exact Eventually.of_forall fun x => by simp [atZero,zero_pow (show k ≠ 0 by omega)]
  exact hd.mono fun w hw => by rw [hw,pow_add,mul_assoc]

theorem head_id (z : ℝ) (p : ℕ) (A : GermFn) : Head z p 0 (A-A) :=
  ⟨0,analyticAt_const,EventuallyEq.rfl,Eventually.of_forall fun _ => by simp⟩

def Motion (z : ℝ) (A : GermFn) : Prop :=
  AnalyticAt ℝ A (0,z) ∧ atZero A =ᶠ[𝓝 z] id

def act (A H : GermFn) (w : ℝ × ℝ) := H (w.1,A w)

theorem Motion.base (h : Motion z A) : A (0,z) = z := h.2.self_of_nhds

theorem Motion.shift (h : Motion z A) :
    Tendsto (fun w : ℝ × ℝ => (w.1,A w)) (𝓝 (0,z)) (𝓝 (0,z)) := by
  simpa only [h.base] using ((continuous_fst.tendsto ((0,z) : ℝ × ℝ)).prodMk_nhds
    h.1.continuousAt.tendsto)

theorem Motion.act_analytic (h : Motion z A) (k : AnalyticAt ℝ F (0,z)) :
    AnalyticAt ℝ (act A F) (0,z) := by
  exact (show AnalyticAt ℝ F ((0:ℝ),A (0,z)) by rwa [h.base]).comp
    (f := fun w : ℝ × ℝ => (w.1,A w)) (analyticAt_fst.prod h.1)

theorem Motion.slice (h : Motion z A) (F : GermFn) :
    atZero (act A F) =ᶠ[𝓝 z] atZero F := by
  filter_upwards [h.2] with x hx
  exact congrArg (atZero F) hx

theorem Motion.act (h : Motion z A) (k : Motion z B) : Motion z (Fusion.act A B) :=
  ⟨h.act_analytic k.1,(h.slice B).trans k.2⟩

theorem Head.post (h : Head z p f F) (k : Motion z A) : Head z p f (act A F) := by
  obtain ⟨H,hH,he,hd⟩ := h
  exact ⟨act A H,k.act_analytic hH,(k.slice H).trans he,k.shift.eventually hd⟩

end
end SmalePugh.Proof.Fusion
end
