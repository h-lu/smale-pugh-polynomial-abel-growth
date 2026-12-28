module

public import SmalePugh.Proof.PackedProfile
import Mathlib.Tactic.Linarith

/-!
# Recovery of every prescribed motion at its own center
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Kinetics
open SmalePugh.Support SmalePugh.Support.Growth
@[expose] public section


open Polynomial Finset

abbrev approach (t : ℝ) := (𝓝[>] (0:ℝ)) ×ˢ 𝓝 t

theorem small_param (t : ℝ) : Tendsto Prod.fst (approach t) (𝓝 0) :=
  tendsto_fst.mono_right nhdsWithin_le_nhds

theorem pos_param (t : ℝ) : ∀ᶠ p in approach t, 0 < p.1 :=
  tendsto_fst.eventually self_mem_nhdsWithin

theorem local_time (t : ℝ) : Tendsto Prod.snd (approach t) (𝓝 t) := tendsto_snd

def place (x c u t : ℝ) := x + u*(c*t)

theorem near_place (x c t : ℝ) :
    Tendsto (fun p : ℝ × ℝ => place x c p.1 p.2) (approach t) (𝓝 x) := by
  simpa only [place,zero_mul,add_zero] using
    ((small_param t).mul ((local_time t).const_mul c)).const_add x

theorem foreign_limit {x y a b : ℝ} {m : ℕ} {M P : Polynomial ℝ}
    (hM : (X-C x) ∣ M) (hP : P.natDegree < m) (s : ℝ) :
    Tendsto (fun p : ℝ × ℝ =>
      M.eval (place x a p.1 p.2) ^ m * P.eval ((place x a p.1 p.2 - y)/(p.1*b)))
      (approach s) (𝓝 0) := by
  obtain ⟨N,rfl⟩ := hM
  have hh := near_place x a s
  have hg := damped_eval (small_param s) ((hh.sub_const y).div_const b) hP
  have hw := ((((local_time s).const_mul a).mul ((N.continuous.tendsto _).comp hh)).pow m).mul hg
  rw [mul_zero] at hw
  apply hw.congr
  intro p
  simp only [Function.comp_apply,eval_mul,eval_sub,eval_X,eval_C,place,add_sub_cancel_left]
  rw [div_div,mul_comm b]
  ring

variable {L m J : ℕ} {w : Fin L → Letter}

def cell (w : Fin L → Letter) (i : Fin L) (u t : ℝ) := point i/u + (w i).1*t

def lifted (m J : ℕ) (w : Fin L → Letter) (i : Fin L) (u t : ℝ) :=
  (packed m J w u).eval (cell w i u t)

theorem cell_eq (w : Fin L → Letter) (i : Fin L) {u : ℝ} (hu : 0 < u) (t : ℝ) :
    u * cell w i u t = place (point i) (w i).1 u t := by
  rw [cell,mul_add,mul_div_cancel₀ _ hu.ne',place]

theorem home_part (m : ℕ) (w : Fin L → Letter) (i : Fin L) (hc : 0 < (w i).1)
    {u : ℝ} (hu : 0 < u) (t : ℝ) :
    (localPart m w u i).eval (place (point i) (w i).1 u t) =
      (cardPoly point i).eval (place (point i) (w i).1 u t) ^ (2*m) * (w i).2.eval t := by
  rw [localPart_eval,place,add_sub_cancel_left,← mul_assoc u,
    mul_div_cancel_left₀ _ (mul_pos hu hc).ne']

theorem lifted_limit (hm : 0 < m) (hw : GoodList m w) (J : ℕ) (i : Fin L) :
    LocalLimit (𝓝[>] 0) (lifted m J w i) (w i).2.eval := by
  intro t
  let pos (p : ℝ × ℝ) := place (point i) (w i).1 p.1 p.2
  have hp := near_place (point i) (w i).1 t
  have hg (j : Fin L) :
      Tendsto (fun p : ℝ × ℝ => (localPart m w p.1 j).eval (pos p)) (approach t)
        (𝓝 (if i = j then (w i).2.eval t else 0)) := by
    by_cases he : i = j
    · subst j
      rw [ite_eq_left rfl]
      have ht := ((((cardPoly point i).continuous.tendsto _).comp hp).pow (2*m)).mul
        (((w i).2.continuous.tendsto _).comp (local_time t))
      rw [cardPoly_self (point_injective L),one_pow,one_mul] at ht
      exact ht.congr' ((pos_param t).mono fun p hu => (home_part m w i (hw i).1 hu p.2).symm)
    rw [ite_eq_right he]
    simp only [localPart_eval]
    exact foreign_limit (cardPoly_dvd point he)
      ((hw j).2.2.trans_lt (by omega : m < 2*m)) t
  have hs := tendsto_finsetSum univ (fun j _ => hg j)
  have he : (supplement m J L).eval (point i) = 0 := by
    rw [supplement,eval_mul,eval_pow,rootsOn_zero _ (mem_univ i),zero_pow (by positivity),zero_mul]
  have hk := (((supplement m J L).continuous.tendsto _).comp hp).add ((small_param t).add hs)
  simp only [he,zero_add,sum_ite_eq,Finset.mem_univ,ite_true] at hk
  apply hk.congr'
  filter_upwards [pos_param t] with p hu
  rw [lifted,packed_eval,cell_eq _ _ hu]
  rfl

end
end SmalePugh.Proof.Kinetics
end
