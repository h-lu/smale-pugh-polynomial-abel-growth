module

public import SmalePugh.Support.Compression
import Mathlib.Tactic.Linarith

/-!
# Finite selections and degree bounds

The selections below include the empty one. The supremum of their sizes is
taken in the extended naturals, so no finiteness assumption is needed to
pass from a finite selection to the full comparison.
-/

set_option autoImplicit false
noncomputable section
open Set
namespace SmalePugh.Proof
open Support Support.Planar
public section

theorem uniformityReading : UniformityReading := by
  unfold UniformityReading PlanarUniformity Hpl
  simp only [iSup_le_iff]

theorem attainment : Attainment := by
  intro S B hne hb
  have ht := (sSup_le hb).trans_lt (ENat.natCast_lt_top B)
  let : Nonempty S := hne.to_subtype
  exact ⟨ht, ENat.sSup_mem_of_nonempty_of_lt_top ht⟩

theorem exists_degree (d : ℕ) : ∃ p, DegreeLE p d :=
  ⟨(0,0), by simp [DegreeLE]⟩

theorem count_le_HP {d : ℕ} {p : Pair} (hp : DegreeLE p d) :
    count p 0 ≤ HP d :=
  le_iSup₂ (f := fun p (_ : DegreeLE p d) => count p 0) p hp

theorem signed_le_Hplus {d : ℕ} {p : Pair} (hp : DegreeLE p d) :
    signed p 0 1 ≤ Hplus d :=
  le_iSup₂ (f := fun p (_ : DegreeLE p d) => signed p 0 1) p hp

theorem bounded_attained (d B : ℕ) (hb : ∀ p, DegreeLE p d → count p 0 ≤ B) :
    HP d < ⊤ ∧ ∃ p : Pair, DegreeLE p d ∧ count p 0 = HP d := by
  let S := {n : ℕ∞ | ∃ p, DegreeLE p d ∧ count p 0 = n}
  obtain ⟨p,hp⟩ := exists_degree d
  have he : HP d = sSup S := by
    apply le_antisymm
    · exact iSup₂_le fun x hx => le_sSup (s := S) ⟨x,hx,rfl⟩
    · apply sSup_le
      rintro _ ⟨x,hx,rfl⟩
      exact count_le_HP hx
  rw [he]
  apply attainment S B ⟨_,p,hp,rfl⟩
  rintro _ ⟨x,hx,rfl⟩
  exact hb x hx

theorem selection_iff (p : Pair) (pos : Bool) (n : ℕ) :
    (∃ s : Fin n → ℝ, Selection p pos s) ↔
      (n : ℕ∞) ≤ {r ∈ isolated p 0 | r ≠ 0 ∧ (pos = true → 0 < r)}.encard := by
  rw [le_encard_iff_exists_fin_injective]
  simp only [Selection, mem_ofPred_eq, and_comm]

theorem recoverCounts : RecoverCounts := by
  intro p
  have h (pos : Bool) :
      (⨆ n, ⨆ (_ : ∃ s : Fin n → ℝ, Selection p pos s), (n : ℕ∞)) =
      {r ∈ isolated p 0 | r ≠ 0 ∧ (pos = true → 0 < r)}.encard := by
    apply le_antisymm
    · exact iSup₂_le fun n hs => (selection_iff p pos n).mp hs
    · exact ENat.forall_natCast_le_iff_le.mp fun n hn =>
        le_iSup₂ (f := fun n (_ : ∃ s : Fin n → ℝ, Selection p pos s) => (n : ℕ∞))
          n ((selection_iff p pos n).mpr hn)
  rw [h, h]
  constructor
  · rw [add_comm]
    refine (encard_le_encard_sdiff_add_encard (isolated p 0) {0}).trans ?_
    simp only [encard_singleton]
    refine add_le_add_left (encard_le_encard ?_) _
    exact fun _ hr => ⟨hr.1, hr.2, by simp⟩
  · unfold signed
    congr 1
    ext x
    simp only [mem_ofPred_eq, one_mul, true_implies]
    exact and_congr_right fun _ => ⟨fun hx => ⟨hx.ne', hx⟩, And.right⟩

theorem degreeThreshold : Support.Compression.Threshold := by
  intro d hd
  let n := compressionDegree d
  have h : Real.sqrt (8 * (d : ℝ) + 65) ≤ 2 * (n : ℝ) + 3 := by
    have hc : (Real.sqrt (8 * (d : ℝ) + 65) - 3) / 2 ≤ (n : ℝ) := Nat.le_ceil _
    linarith
  have hh := (Real.sqrt_le_iff.mp h).2
  have hc : 2 * (d+8) ≤ (n+2)*(n+1) := by
    have hl : 2 * ((d : ℝ)+8) ≤ ((n : ℝ)+2)*(n+1) := by nlinarith
    exact_mod_cast hl
  have hn : 3 ≤ n := by
    by_contra! hl
    have ha : (n+2)*(n+1) ≤ 4*3 := Nat.mul_le_mul (by omega) (by omega)
    omega
  have hcap : d+8 ≤ Nat.choose (n+2) 2 := by
    rw [Nat.choose_two_right, show n+2-1 = n+1 by omega]
    omega
  refine ⟨hn, hcap, ?_, ?_⟩
  · change d+2 ≤ Nat.choose (n+2) 2 - Nat.choose (n-(n-2)+2) 2
    rw [show n-(n-2)+2 = 4 by omega, show Nat.choose 4 2 = 6 by decide]
    omega
  · change max ((n-2)+5) (n+3) = n+3
    omega

theorem fieldWith_le {d N : ℕ} (h : FieldWith d N) : ↑N ≤ Hpl d := by
  obtain ⟨f,g,⟨hf,hg⟩,hn⟩ := h
  exact le_iSup_of_le f (le_iSup_of_le g (le_iSup_of_le hf (le_iSup_of_le hg hn)))

/-- The common count argument for both lifts that use reciprocal graphs. -/
theorem omit_origin {d D k : ℕ}
    (lift : ∀ (p : Pair) (n : ℕ) (s : Fin n → ℝ), DegreeLE p d →
      Selection p false s → FieldWith D (n+(k+1))) :
    HP d + ↑k ≤ Hpl D := by
  unfold HP
  rw [ENat.biSup_add' (exists_degree d)]
  apply iSup₂_le
  intro p hp
  refine (add_le_add_left (recoverCounts p).1 _).trans ?_
  have hne : ∃ n, ∃ s : Fin n → ℝ, Selection p false s :=
    ⟨0,(selection_iff p false 0).mpr (by simp)⟩
  rw [add_comm 1, add_assoc, add_comm 1, ENat.biSup_add' hne]
  refine iSup₂_le ?_
  rintro n ⟨s,hs⟩
  simpa only [Nat.cast_add, Nat.cast_one] using fieldWith_le (lift p n s hp hs)

/-- On the positive branch the reciprocal omits no member of the selection. -/
theorem positive_count {d D k : ℕ}
    (lift : ∀ (p : Pair) (n : ℕ) (s : Fin n → ℝ), DegreeLE p d →
      Selection p true s → FieldWith D (n+k)) :
    Hplus d + ↑k ≤ Hpl D := by
  unfold Hplus
  rw [ENat.biSup_add' (exists_degree d)]
  apply iSup₂_le
  intro p hp
  have hne : ∃ n, ∃ s : Fin n → ℝ, Selection p true s :=
    ⟨0,(selection_iff p true 0).mpr (by simp)⟩
  rw [(recoverCounts p).2, ENat.biSup_add' hne]
  refine iSup₂_le ?_
  rintro n ⟨s,hs⟩
  simpa only [Nat.cast_add] using fieldWith_le (lift p n s hp hs)

end
end SmalePugh.Proof
end
