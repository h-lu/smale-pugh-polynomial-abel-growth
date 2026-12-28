module

public import SmalePugh.Proof.Deflation
public import SmalePugh.Proof.Isolation
public import SmalePugh.Support.Multiplicity
import Mathlib.Tactic.Linarith

/-!
# Analytic multiplicity on arbitrary sets and comparison with the distinct count
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof
open SmalePugh.Support SmalePugh.Support.Cubic
@[expose] public section

variable {K L : Type} [RCLike K] [RCLike L] {f : K → K} {g : L → L}
  {S T : Set K} {x : K}

theorem tsum_one_encard {α : Type} (S : Set α) : (∑' _ : S, (1 : ℕ∞)) = S.encard := by
  rcases S.finite_or_infinite with h|h
  · let := h.fintype
    simp [tsum_fintype]
  rw [encard_eq_top h,ENat.eq_top_iff_forall_ge]
  let := h.to_subtype
  intro n
  obtain ⟨r,hr⟩ := Infinite.exists_subset_card_eq S n
  simpa only [Finset.sum_const,hr,nsmul_eq_mul,mul_one] using
    (sum_le_tsum r (f := fun _ : S => (1:ℕ∞)))

theorem zeros_single (f : K → K) (x : K) : zeros f {x} = analyticOrderAt f x :=
  tsum_singleton x _

theorem zeros_union (f : K → K) (hd : Disjoint S T) :
    zeros f (S ∪ T) = zeros f S + zeros f T := tsum_union_of_disjoint hd

theorem zeros_split (f : K → K) (h : T ⊆ S) :
    zeros f S = zeros f T + zeros f (S \ T) := by
  rw [← zeros_union f disjoint_sdiff_right, union_comm,sdiff_union_of_subset h]

theorem zeros_mono (f : K → K) (h : T ⊆ S) : zeros f T ≤ zeros f S :=
  tsum_le_of_subset h

theorem order_le_zeros (f : K → K) (hx : x ∈ S) : analyticOrderAt f x ≤ zeros f S :=
  (zeros_single f x) ▸ zeros_mono f (singleton_subset_iff.mpr hx)

theorem zeros_eq_zero (hf : ∀ x ∈ S, f x ≠ 0) : zeros f S = 0 :=
  tsum_eq_zero_iff.mpr fun x => analyticOrderAt_eq_zero.mpr (Or.inr (hf _ x.2))

theorem zeros_on (ht : T ⊆ S) (hf : ∀ x ∈ S, f x = 0 → x ∈ T) :
    zeros f S = zeros f T := by
  rw [zeros_split f ht,zeros_eq_zero (S := S \ T) (f := f)
    (fun x hx h => hx.2 (hf x hx.1 h)),add_zero]

theorem zeros_roots (f : K → K) (S : Set K) :
    zeros f S = zeros f {x ∈ S | f x = 0} :=
  zeros_on (fun _ h => h.1) fun _ h he => ⟨h,he⟩

theorem zeros_image {u : K → L} (hu : InjOn u S)
    (he : ∀ x ∈ S, analyticOrderAt g (u x) = analyticOrderAt f x) :
    zeros g (u '' S) = zeros f S := by
  let e := (hu.bijOn_image).equiv u
  unfold zeros
  rw [← e.tsum_eq]
  exact tsum_congr fun x => he _ x.2

theorem encard_le_zeros (hf : AnalyticOnNhd K f S) :
    {x ∈ S | f x = 0}.encard ≤ zeros f S := by
  rw [zeros_roots,← tsum_one_encard]
  exact tsum_le_tsum fun x => Order.one_le_iff_pos.mpr (pos_of_ne_zero
    ((hf x x.2.1).analyticOrderAt_ne_zero.mpr x.2.2))

theorem zeros_eq_encard (he : ∀ x ∈ S, f x = 0 → analyticOrderAt f x = 1) :
    zeros f S = {x ∈ S | f x = 0}.encard := by
  rw [zeros_roots,← tsum_one_encard]
  exact tsum_congr fun x => he x x.2.1 x.2.2

theorem analyticCounting : AnalyticCounting := by
  intro K _ f S hf
  exact ⟨fun x hx => ⟨(hf x hx).analyticOrderAt_eq_zero,analyticOrderAt_eq_top⟩,
    encard_le_zeros hf,zeros_eq_encard,fun _ h => zeros_split f h⟩

end
end SmalePugh.Proof
end
