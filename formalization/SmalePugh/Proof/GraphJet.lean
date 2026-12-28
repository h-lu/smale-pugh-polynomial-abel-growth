module

public import SmalePugh.Proof.Exponents
public import SmalePugh.Proof.Clearing
public import SmalePugh.Proof.Active

/-!
# Jointly smooth restrictions to the graph

Coefficients of the bivariate polynomial may diverge as η tends to zero.
The joint extension concerns only the restricted function.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Compress
open Support Support.Flow Support.Planar Support.Compression
@[expose] public section

variable {m n : ℕ}

def Approx (m n : ℕ) (f : ℝ → ℝ) : Prop :=
  ∃ H : ℝ × ℝ → ℝ, ContDiff ℝ 1 H ∧ (∀ t, H (0,t) = f t) ∧
    ∀ η : ℝ, 0 < η → ∃ G, Represented G n ∧ ∀ t, G (t,graph m η t) = H (η,t)

theorem represented_sum {ι : Type} (s : Finset ι) {G : ι → Plane → ℝ}
    (h : ∀ i ∈ s, Represented (G i) n) :
    Represented (fun z => ∑ i ∈ s, G i z) n := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Represented.const 0).mono (Nat.zero_le n)
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact ((h i (Finset.mem_insert_self _ _)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))).mono (max_le le_rfl le_rfl)

namespace Approx
variable {f g : ℝ → ℝ}

theorem sub (hf : Approx m n f) (hg : Approx m n g) :
    Approx m n (fun t => f t - g t) := by
  obtain ⟨F,hF,hf,hf'⟩ := hf
  obtain ⟨G,hG,hg,hg'⟩ := hg
  refine ⟨_,hF.sub hG,fun t => by simp [hf,hg],fun η hη => ?_⟩
  obtain ⟨U,hu,he⟩ := hf' η hη
  obtain ⟨V,hv,he'⟩ := hg' η hη
  exact ⟨_,(hu.sub hv).mono (max_le le_rfl le_rfl),fun t => by simp [he,he']⟩

theorem scale (hf : Approx m n f) (a : ℝ) :
    Approx m n (fun t => a * f t) := by
  obtain ⟨F,hF,hf,hf'⟩ := hf
  refine ⟨fun z => a * F z,contDiff_const.mul hF,fun t => by simp [hf],fun η hη => ?_⟩
  obtain ⟨U,hu,he⟩ := hf' η hη
  exact ⟨_,((Represented.const a).mul hu).mono (by omega),fun t => by simp [he]⟩

theorem sum {ι : Type} (s : Finset ι) {F : ι → ℝ → ℝ}
    (h : ∀ i ∈ s, Approx m n (F i)) :
    Approx m n (fun t => ∑ i ∈ s, F i t) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨fun _ => 0,contDiff_const,fun t => by simp,
      fun _ _ => ⟨_,(Represented.const 0).mono (Nat.zero_le _),fun _ => rfl⟩⟩
  | @insert i s hi ih =>
    have h' := (h i (Finset.mem_insert_self _ _)).sub
      ((ih fun j hj => h j (Finset.mem_insert_of_mem hj)).scale (-1))
    simpa [Finset.sum_insert hi] using h'

theorem power (hm : m ≤ n) {b : ℕ} (hb : b < capacity n m) :
    Approx m n (fun t => t^b) := by
  obtain ⟨w,R,h⟩ := jet hm hb
  have hr : ContDiff ℝ 1 (fun t => R.eval t) :=
    contDiff_iff_contDiffAt.mpr fun t => (analytic_poly R t).contDiffAt
  refine ⟨fun z => z.2^b + z.1^(capacity n m-b)*z.2^(capacity n m)*R.eval (z.1*z.2),
    ?_,fun t => by simp [zero_pow (Nat.sub_pos_of_lt hb).ne'],fun η hη => ?_⟩
  · exact (contDiff_snd.pow _).add (((contDiff_fst.pow _).mul (contDiff_snd.pow _)).mul
      (hr.comp (contDiff_fst.mul contDiff_snd)))
  let G (i : Index m n) (z : Plane) :=
    w i / η^b * ((1+η*z.1)^i.1.val * z.2^i.2.val)
  refine ⟨_,represented_sum Finset.univ (G := G) ?_,fun t => ?_⟩
  · intro i _
    have hu := (Represented.const 1).add ((Represented.const η).mul Represented.first)
    apply ((Represented.const _).mul ((hu.pow _).mul (Represented.second.pow _))).mono
    simp only [zero_add,Nat.zero_max,mul_one]
    omega
  · apply mul_right_cancel₀ (pow_ne_zero b hη.ne')
    rw [Finset.sum_mul]
    calc
      _ = ∑ i, w i * (1+η*t)^(exponent i) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [G,graph,exponent,pow_add,pow_mul]
        field_simp
      _ = _ := by
        rw [h, mul_pow, mul_pow, show η^(capacity n m) = η^(capacity n m-b)*η^b by
          rw [← pow_add,Nat.sub_add_cancel hb.le]]
        ring

end Approx
end
end SmalePugh.Proof.Compress
end
