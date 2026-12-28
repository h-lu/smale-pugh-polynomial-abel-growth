module

public import SmalePugh.Proof.CenterSigns
import Mathlib.Tactic.Linarith

/-!
# A positive endpoint correction retaining all four integral inequalities
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Nodes
open SmalePugh.Support SmalePugh.Support.Growth
@[expose] public section


open Gaps Polynomial

def baseShape (s : Sites) (m : ℕ) := s.vanish^(2*m)

variable {s : Sites} {g P Q : Polynomial ℝ} {m : ℕ} {a : ℝ}

theorem baseShape_pos (m : ℕ) {t : ℝ} (ht : ∀ i, t ≠ s.x i) :
    0 < (baseShape s m).eval t := by
  rw [baseShape,eval_pow,pow_mul]
  exact pow_pos (sq_pos_of_ne_zero (Sites.vanish_ne ht)) _

theorem baseShape_ends (s : Sites) (m : ℕ) :
    0 < (baseShape s m).eval 0 ∧ 0 < (baseShape s m).eval 1 :=
  ⟨baseShape_pos m (fun i => (s.inside i).1.ne),baseShape_pos m (fun i => (s.inside i).2.ne')⟩

theorem end_adjust (s : Sites) (m : ℕ) :
    ∃ D : Polynomial ℝ, D.natDegree ≤ 1 ∧ (∀ t ∈ unitSeg, 0 < D.eval t) ∧
      (baseShape s m*D).eval 0 = (baseShape s m*D).eval 1 := by
  let H := baseShape s m
  obtain ⟨h₀,h₁⟩ := baseShape_ends s m
  refine ⟨C (H.eval 0) * X + C (H.eval 1) * (1-X),?_,?_,?_⟩
  · exact natDegree_add_le _ _ |>.trans (max_le ((natDegree_C_mul_le _ _).trans (by simp))
      ((natDegree_C_mul_le _ _).trans ((one_sub_degree _).trans (by simp))))
  · intro t ht
    simp only [eval_add,eval_mul,eval_sub,eval_X,eval_C,eval_one]
    rcases ht.1.eq_or_lt with he|he
    · simpa only [← he,mul_zero,zero_add,sub_zero,mul_one] using! h₁
    exact add_pos_of_pos_of_nonneg (mul_pos h₀ he) (mul_nonneg h₁.le (sub_nonneg.mpr ht.2))
  simp only [eval_mul,eval_C,eval_add,eval_sub,eval_X,eval_one,mul_zero,mul_one,sub_zero,
    sub_self,zero_add,add_zero,H]; exact mul_comm _ _

structure Background (g : Polynomial ℝ) (s : Sites) (m : ℕ) where
  D : Polynomial ℝ
  E : Polynomial ℝ
  a : ℝ
  pos : ∀ t ∈ unitSeg, 0 < D.eval t
  ends : (baseShape s m * D).eval 0 = (baseShape s m * D).eval 1
  zero : E.eval 0 = 0 ∧ E.eval 1 = 0
  balanced : mass g (baseShape s m * D) 1 = 0
  slope : mass g (baseShape s m * E) 1 = -1/2
  sign : AtSites s g a (baseShape s m * D)

def adjust (P Q R : Polynomial ℝ) (c ε : ℝ) :=
  C ε * R + (C (1-ε*c)*P + Q)

theorem adjust_mass (g H P Q R : Polynomial ℝ) (c ε t : ℝ) :
    mass g (H * adjust P Q R c ε) t =
    ε*mass g (H*R) t + ((1-ε*c)*mass g (H*P) t + mass g (H*Q) t) := by
  rw [adjust,mul_add,mul_add H,mul_left_comm H (C ε),mul_left_comm H (C (1-ε*c)),
    mass_add,mass_add,mass_scale,mass_scale]

theorem adjusted {k : ℕ} (hp : Ridge s g a m P) (hq : Ridge s g (-a) m Q)
    (ha : a ≠ 0) (hd : P.natDegree ≤ k) (he : Q.natDegree ≤ k)
    (hs : AtSites s g a (baseShape s m*(P+Q))) :
    ∃ B : Background g s m, B.D.natDegree ≤ k+1 ∧ B.E.natDegree ≤ k+1 := by
  obtain ⟨R,hR,hr,hR'⟩ := end_adjust s m
  let H := baseShape s m
  let c := mass g (H*R) 1 / a
  have hu : ∀ᶠ ε in pointFilter, AtSites s g a (H * adjust P Q R c ε) := by
    apply eventually_all.mpr
    intro i
    have hc : Continuous (fun ε => sgn i.1 * (-a + 2*mass g (H * adjust P Q R c ε) (s.x i))) := by
      simp only [adjust_mass]
      fun_prop
    have hh : 0 < sgn i.1 * (-a + 2*mass g (H * adjust P Q R c 0) (s.x i)) := by
      simpa only [adjust,zero_mul,sub_zero,map_zero,map_one,one_mul,zero_add] using! hs i
    exact ((hc.tendsto 0).eventually (lt_mem_nhds hh)).filter_mono nhdsWithin_le_nhds
  have hl : ∀ᶠ ε in pointFilter, 0 < 1-ε*c :=
    (((tendsto_id (α := ℝ) (x := 𝓝 (0:ℝ))).mul_const c).const_sub 1).eventually
      (lt_mem_nhds (by norm_num)) |>.filter_mono nhdsWithin_le_nhds
  have he' : ∀ᶠ ε in pointFilter, 0 < ε := self_mem_nhdsWithin
  obtain ⟨ε,hε,hp',hs'⟩ := (he'.and (hl.and hu)).exists
  refine ⟨⟨adjust P Q R c ε,C ((-1/2)/a)*P,a,?_,?_,?_,?_,?_,hs'⟩,?_,?_⟩
  · intro t ht
    rw [adjust,eval_add,eval_add,eval_mul,eval_mul,eval_C,eval_C]
    exact add_pos_of_pos_of_nonneg (mul_pos hε (hr _ ht))
      (add_nonneg (mul_nonneg hp'.le (hp.nn _ ht)) (hq.nn _ ht))
  · simp only [adjust,eval_mul,eval_add,eval_C,hp.ends.1,hp.ends.2,hq.ends.1,hq.ends.2,
      mul_zero,add_zero]
    simp only [eval_mul] at hR'
    linear_combination ε * hR'
  · simp [hp.ends.1,hp.ends.2]
  · rw [adjust_mass,baseShape,hp.mass_eq,hq.mass_eq]
    unfold c H baseShape
    field_simp
    ring
  · rw [mul_left_comm,mass_scale,baseShape,hp.mass_eq,div_mul_cancel₀ _ ha]
  · refine (natDegree_add_le _ _).trans (max_le ?_ ((natDegree_add_le _ _).trans (max_le ?_ ?_)))
    · exact (natDegree_C_mul_le _ _).trans (hR.trans (by omega))
    · exact (natDegree_C_mul_le _ _).trans (by omega)
    omega
  exact (natDegree_C_mul_le _ _).trans (by omega)

end
end SmalePugh.Proof.Nodes
end
