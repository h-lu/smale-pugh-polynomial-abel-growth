module

public import SmalePugh.Proof.SmallFunctional
import Mathlib.Tactic.Linarith

/-!
# Simultaneous nodal values, matching integrals and alternating amplitudes
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Scales
open SmalePugh.Support
@[expose] public section


open Polynomial Support.Moments Nodes

def nodal (i : Tag) := sgn i.2
def skew (i : Tag) := sgn i.1 * nodal i
def motion (i : Tag) := -2 * sgn i.1 * nodal i

theorem across_motion : Across motion := by
  intro i; cases i <;> norm_num [motion,nodal,sgn]

def correction (H : Polynomial ℝ) (k n : ℕ) : Space n →ₗ[ℝ] Polynomial ℝ where
  toFun x := bend H (frame n x.2) + leading H k * frame n x.1
  map_add' := by intros; simp [bend,mul_add]; ring
  map_smul' := by intros; simp [bend,smul_add]

def budget (m k : ℕ) := (k+2)*width m + 4

theorem lead_deg {M : ℕ} {H : Polynomial ℝ} (h : H.natDegree ≤ M) (k : ℕ) :
    (leading H k).natDegree ≤ (k+2)*M := by
  refine natDegree_mul_le.trans ?_
  rw [natDegree_derivative,natDegree_pow,Nat.add_mul,one_mul,Nat.add_mul]
  have := Nat.mul_le_mul_left k h
  omega

structure Samples {m : ℕ} (b : Shape m) (k L : ℕ) (Z : ℝ) where
  T : Polynomial ℝ
  B : Polynomial ℝ
  Tdeg : T.natDegree ≤ k*width m+1
  Bdeg : B.natDegree ≤ budget m k
  ends : Support.Moments.ends 0 T
  atSite : ∀ i, B.eval (b.s.x i) = nodal i
  balance : gaps b.s b.H (B+leading b.H k*T) = 0
  w : Fin (L+1) → ℝ
  high : ∀ j, Z < w j
  order : StrictMono w
  sign : ∀ j, functional b.H k T B (w j) = (-1:ℝ)^j.val

variable {m k L : ℕ} {b : Shape m} {Z : ℝ}

theorem make_samples (h : Independent b.H (width m) k Z) (hZ : 0 < Z)
    (hc : L+1+(2*k+1)+5 ≤ 2*(k*width m)) :
    Nonempty (Samples b k L Z) := by
  let n := k*width m
  let R := (gaps b.s b.H).comp (correction b.H k n)
  obtain ⟨z,hz,hu,he⟩ := h.samples hZ R (N := L+1) (by simpa [Stop,Tag] using hc)
  let D := b.fill nodal
  obtain ⟨x,hx,hx'⟩ := he fun j => (-1:ℝ)^j.val - basic b.H D (z j)
  let S := frame n x.2
  let T := frame n x.1
  refine ⟨⟨T,D+bend b.H S,frame_degree _,?_,frame_ends _,?_,?_,z,hu,hz,?_⟩⟩
  · have ha := frame_degree x.2
    have hd : D.natDegree ≤ width m + 4 := b.fill_degree _
    have hm := b.degree
    have hb := natDegree_mul_le (p := b.H^2) (q := S)
    rw [natDegree_pow] at hb
    refine (natDegree_add_le _ _).trans ?_
    rw [bend,natDegree_derivative,budget,Nat.add_mul]
    unfold S at hb ⊢
    unfold n at hb ⊢
    omega
  · intro i
    rw [eval_add,bend_at _ _ _ (b.vanish i),add_zero]
    exact b.fill_at _ _
  · change gaps b.s b.H (bend b.H S+leading b.H k*T) = 0 at hx
    rw [add_assoc,map_add,hx,add_zero]
    exact b.fill_gaps _
  intro j
  rw [functional_split _ _ _ _ (frame_ends _) (hZ.trans (hu j))]
  have ht : response b.H (b.H^k*T-S) (z j) = (-1:ℝ)^j.val - basic b.H D (z j) := hx' j
  rw [ht]; ring

end
end SmalePugh.Proof.Scales
end
