module

public import SmalePugh.Proof.FiniteMass
import Mathlib.Tactic.Linarith

/-!
# Conjugate pairs and real zeros including both endpoints
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof
open SmalePugh.Support SmalePugh.Support.Cubic
@[expose] public section


open scoped ComplexConjugate
variable {p : Pair} {ρ : ℝ}

theorem real_disc_mass (h : Extension p ρ) :
    zeros (DC p) (Complex.ofReal '' {r ∈ realDomain p | |r| ≤ ρ}) =
      zeros (D p) {r ∈ realDomain p | |r| ≤ ρ} := by
  apply zeros_image Complex.ofReal_injective.injOn
  exact fun _ hr => order_real (real_iff.mp (extension_disc h (real_disc.mpr hr.2)))

theorem parity : Parity := by
  intro p ρ hρ h hn
  have hfin := disc_finite hρ.le h hn
  let S := {r ∈ realDomain p | |r| ≤ ρ}
  let T := {z ∈ disc ρ | 0 < z.im}
  have hs : Complex.ofReal '' S ⊆ disc ρ := image_subset_iff.mpr fun _ hr => real_disc.mpr hr.2
  have ht : T ⊆ disc ρ := fun _ hz => hz.1
  have hi (z : ℂ) : z ∈ Complex.ofReal '' S ↔ z ∈ disc ρ ∧ z.im = 0 := by
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨real_disc.mpr hx.2,Complex.ofReal_im _⟩
    rintro ⟨hz,hz'⟩
    have he : (z.re : ℂ) = z := by apply Complex.ext <;> simp [hz']
    rw [← he] at hz
    exact ⟨z.re,⟨real_iff.mp (extension_disc h hz),real_disc.mp hz⟩,he⟩
  have hj (z : ℂ) : z ∈ conj '' T ↔ z ∈ disc ρ ∧ z.im < 0 := by
    constructor
    · rintro ⟨x,⟨hx,hx'⟩,rfl⟩
      simpa [mem_disc] using (show x ∈ disc ρ ∧ 0 < x.im from ⟨hx,hx'⟩)
    rintro ⟨hz,hz'⟩
    exact ⟨conj z,⟨by simpa [mem_disc] using hz,by simpa using hz'⟩,starRingEnd_self_apply _⟩
  have hu : disc ρ \ Complex.ofReal '' S = T ∪ conj '' T := by
    ext z
    simp only [Set.mem_sdiff,hi,mem_union,hj,T,mem_ofPred_eq]
    grind [lt_or_gt_of_ne]
  have hd : Disjoint T (conj '' T) :=
    disjoint_left.mpr fun z hz hz' => (hj z |>.mp hz').2.not_ge hz.2.le
  have he : zeros (DC p) (conj '' T) = zeros (DC p) T :=
    zeros_image Complex.isometry_conj.injective.injOn fun _ hz =>
      order_conj (extension_disc h hz.1)
  obtain ⟨n,hN⟩ := ENat.ne_top_iff_exists.mp ((zeros_mono (DC p) ht).trans_lt hfin).ne
  refine ⟨hfin,n,?_⟩
  rw [zeros_split _ hs,hu,zeros_union _ hd,he,real_disc_mass h,← hN,two_mul,Nat.cast_add]

theorem mass_le_joined (h : Extension p ρ) :
    mass p ≤ zeros (DC p) (joined p ρ) := by
  have h₁ : zeros (DC p) (Complex.ofReal '' realDomain p) = mass p :=
    zeros_image (f := D p) Complex.ofReal_injective.injOn fun r hr => (h.2.2.2.2 r hr).2
  rw [← h₁]
  exact zeros_mono _ subset_union_right

end
end SmalePugh.Proof
end
