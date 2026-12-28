module

public import SmalePugh.Proof.Plane
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.Polynomial.Eval.Degree

/-!
# Polynomial realizations of planar formulas with total degree control
-/

set_option autoImplicit false
noncomputable section
open Set
namespace SmalePugh.Proof
open Support Support.Planar Support.Flow
@[expose] public section

def Represented (F : Plane → ℝ) (d : ℕ) : Prop :=
  ∃ f : BiPoly, f.totalDegree ≤ d ∧ ∀ z, MvPolynomial.eval ![z.1,z.2] f = F z

namespace Represented
open MvPolynomial
variable {F G : Plane → ℝ} {d e : ℕ}

theorem mono (h : Represented F d) (hde : d ≤ e) : Represented F e := by
  obtain ⟨f,hf,he⟩ := h
  exact ⟨f,hf.trans hde,he⟩

theorem first : Represented Prod.fst 1 :=
  ⟨X 0, (totalDegree_X _).le, fun z => by rw [eval_X]; rfl⟩

theorem second : Represented Prod.snd 1 :=
  ⟨X 1, (totalDegree_X _).le, fun z => by rw [eval_X]; rfl⟩

theorem const (a : ℝ) : Represented (fun _ => a) 0 :=
  ⟨C a,(totalDegree_C a).le,fun _ => eval_C a⟩

theorem neg (h : Represented F d) : Represented (fun z => -F z) d := by
  obtain ⟨f,hf,he⟩ := h
  exact ⟨-f,by rwa [totalDegree_neg], fun _ => by rw [map_neg,he]⟩

theorem add (h : Represented F d) (k : Represented G e) :
    Represented (fun z => F z + G z) (max d e) := by
  obtain ⟨f,hf,he⟩ := h
  obtain ⟨g,hg,hg'⟩ := k
  exact ⟨f+g,(totalDegree_add _ _).trans (max_le_max hf hg),fun _ => by rw [map_add,he,hg']⟩

theorem sub (h : Represented F d) (k : Represented G e) :
    Represented (fun z => F z - G z) (max d e) := by
  simpa only [sub_eq_add_neg] using h.add k.neg

theorem mul (h : Represented F d) (k : Represented G e) :
    Represented (fun z => F z * G z) (d+e) := by
  obtain ⟨f,hf,he⟩ := h
  obtain ⟨g,hg,hg'⟩ := k
  exact ⟨f*g,(totalDegree_mul _ _).trans (Nat.add_le_add hf hg),fun _ => by rw [map_mul,he,hg']⟩

theorem pow (h : Represented F d) (n : ℕ) :
    Represented (fun z => F z ^ n) (n*d) := by
  obtain ⟨f,hf,he⟩ := h
  exact ⟨f^n,(totalDegree_pow _ _).trans (Nat.mul_le_mul_left n hf),fun _ => by rw [map_pow,he]⟩

theorem comp {p : Polynomial ℝ} (hp : p.natDegree ≤ d) (h : Represented F e) :
    Represented (fun z => p.eval (F z)) (d*e) := by
  obtain ⟨f,hf,he⟩ := h
  refine ⟨∑ i ∈ p.support, C (p.coeff i) * f^i, totalDegree_finsetSum_le ?_,?_⟩
  · intro i hi
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C,zero_add]
    exact (totalDegree_pow _ _).trans
      (Nat.mul_le_mul ((Polynomial.le_natDegree_of_mem_supp _ hi).trans hp) hf)
  · intro z
    simp only [Polynomial.eval_eq_sum,Polynomial.sum_def,map_sum,map_mul,eval_C,map_pow,he]

theorem pair (h : Represented F d) (k : Represented G d) :
    ∃ f g, DegreeField f g d ∧ ∀ z, field f g z = (F z,G z) := by
  obtain ⟨f,hf,he⟩ := h
  obtain ⟨g,hg,hg'⟩ := k
  exact ⟨f,g,⟨hf,hg⟩,fun z => Prod.ext (he z) (hg' z)⟩

end Represented
end
end SmalePugh.Proof
end
