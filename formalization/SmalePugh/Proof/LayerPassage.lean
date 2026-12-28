module

public import SmalePugh.Proof.SingleLayer
import Mathlib.Tactic.Linarith

/-!
# A passage with one active layer and one inactive layer
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Kinetics
open SmalePugh.Support SmalePugh.Support.Growth
@[expose] public section


open Real Scalar Polynomial

structure Passage {ι : Type} (l : Filter ι) (δ : ι → ℝ) (A H : ι → ℝ → ℝ)
    (a b c e d : ℝ) (Q : Polynomial ℝ) : Prop where
  shrinks : Tendsto δ l (𝓝[>] 0)
  profile : Profile Q
  left : d*(a-c) < 0
  right : 0 < d*(b-c)
  distinct : e ≠ c
  continuous : ∀ᶠ i in l, ContinuousOn (A i) (uIcc a b) ∧ ContinuousOn (H i) (uIcc a b) ∧
    ∀ t ∈ uIcc a b, 0 ≤ H i t
  active : TailBound l δ c A H
  speed : LocalLimit l (peak δ c A) (fun _ => d)
  shape : LocalLimit l (closeUp δ c H) (fun v => Q.eval (d*v))
  other : TailBound l δ e A H
  inactive : ∀ v, Quiet l v (peak δ e A) (closeUp δ e H)
  exterior : ∀ t ∈ uIcc a b, t ≠ c → t ≠ e → Quiet l t A H

variable {ι : Type} {l : Filter ι} {δ : ι → ℝ} {A H : ι → ℝ → ℝ}
  {a b c e d : ℝ} {Q : Polynomial ℝ}

def ideal (first : Bool) (δ : ι → ℝ) (c d : ℝ) (Q : Polynomial ℝ) :=
  fieldAt first (fast δ d) (narrow δ c (tilt Q d))

theorem Passage.direction (h : Passage l δ A H a b c e d Q) : 0 < (b-a)*d := by
  linarith [h.left,h.right]

theorem Passage.thin (h : Passage l δ A H a b c e d Q) (first : Bool) (r s : ℝ) :
    Thin l (uIcc a b) (Icc r s) (fun i t x => fieldAt first A H i t x - ideal first δ c d Q i t x) := by
  have hd := right_ne_zero_of_mul h.direction.ne'
  have hp := tilt_profile h.profile hd
  have hh : LocalLimit l (closeUp δ c H) (tilt Q d).eval := fun v => by
    simp only [eval_tilt]; exact h.shape v
  apply thin_pair (a := c) (b := e) isCompact_uIcc
    (active_thin h.shrinks hp hd h.active h.speed hh first r s)
  · obtain ⟨U,hu,ht⟩ := inactive_thin h.other h.shrinks h.inactive first r s
    obtain ⟨u,h₁,h₂⟩ := Metric.mem_nhds_iff.mp (inter_mem hu
      (isClosed_singleton.isOpen_compl.mem_nhds (show e ∈ ({c} : Set ℝ)ᶜ from h.distinct)))
    let B := Metric.closedBall e (u/2)
    have hb : B ⊆ U ∩ ({c} : Set ℝ)ᶜ :=
      (Metric.closedBall_subset_ball (half_lt_self h₁)).trans h₂
    refine ⟨B,Metric.closedBall_mem_nhds e (half_pos h₁),(ht.subset (hb.trans inter_subset_left)).sub
      (fades_thin (isCompact_closedBall _ _) ?_)⟩
    exact fun t h' => (narrow_quiet h.shrinks hp d (show t ≠ c from (hb h').2)).fades first r s
  intro t ht hn hm ε hε
  filter_upwards [(h.exterior t ht hn hm).fades first r s _ (half_pos hε),
    (narrow_quiet h.shrinks hp d hn).fades first r s _ (half_pos hε)] with z hz hw x hx
  exact (abs_sub _ _).trans_lt ((add_lt_add (hz x hx) (hw x hx)).trans_eq (add_halves ε))

theorem regular_rate (first : Bool) {K S : Set ℝ} {A H : ℝ → ℝ} (hk : IsCompact K)
    (hs : IsCompact S) (ha : ContinuousOn A K) (hh : ContinuousOn H K)
    (hp : ∀ t ∈ K, 0 ≤ H t) : RegularOn (rate first A H) (K ×ˢ S) := by
  let F : RHS := fun t x => quotient first (exp x) t
  have hc := (hk.image_of_continuousOn hh).prod hs
  have hf : RegularOn F ((H '' K) ×ˢ S) := by
    apply regular_c1 hc
    rintro ⟨h,x⟩ ⟨⟨t,ht,rfl⟩,_⟩
    have h₀ := hp t ht
    have h₁ : exp x ≠ 0 := (exp_pos _).ne'
    have h₂ : exp x + H t ≠ 0 := by positivity
    have h₃ : exp x + H t ^ 2 ≠ 0 := by positivity
    cases first <;> simp only [F,quotient,kernel,ite_true,Bool.false_eq_true,
      ite_false] <;> fun_prop (disch := assumption)
  obtain ⟨hf,L,hl⟩ := hf
  have h₁ : ContinuousOn (fun z : ℝ × ℝ => A z.1) (K ×ˢ S) := ha.comp
    continuous_fst.continuousOn (fun _ h => h.1)
  have h₂ : ContinuousOn (fun z : ℝ × ℝ => (H z.1,z.2)) (K ×ˢ S) :=
    (hh.comp (s := K ×ˢ S) continuous_fst.continuousOn (fun _ h => h.1)).prodMk continuous_snd.continuousOn
  obtain ⟨M,hM⟩ := hk.exists_bound_of_continuousOn ha
  refine ⟨h₁.mul (hf.comp h₂ (fun z hz => ⟨mem_image_of_mem H hz.1,hz.2⟩)),
    M.toNNReal*L,fun t x y hx hy => ?_⟩
  rw [rate,rate,NNReal.coe_mul,mul_assoc,dist_eq_norm,← mul_sub,norm_mul]
  exact mul_le_mul ((hM _ hx.1).trans (Real.le_coe_toNNReal _))
    (hl _ _ _ ⟨mem_image_of_mem H hx.1,hx.2⟩ ⟨mem_image_of_mem H hy.1,hy.2⟩)
    (norm_nonneg _) M.toNNReal.coe_nonneg

end
end SmalePugh.Proof.Kinetics
end
