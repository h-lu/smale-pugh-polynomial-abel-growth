module

public import SmalePugh.Proof.SampleSelection
import Mathlib.Tactic.Linarith

/-!
# Persistence of the small-amplitude interpolation rank near the limiting polynomial
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Scales
open SmalePugh.Support
@[expose] public section


open Polynomial Support.Moments Metric Module

variable {α ι : Type} [Fintype ι] {l : Filter α}
    {H : Polynomial ℝ} {Z : ℝ} {A : α → Polynomial ℝ} {M k N : ℕ}

def Independent (H : Polynomial ℝ) (M k : ℕ) (Z : ℝ) : Prop :=
  ∀ x : Space (k*M), obstruction M k x = 0 →
    (∀ z, Z < z → response H (direction H k (k*M) x) z = 0) → x = 0

theorem stable (hM : 0 < M) (hZ : 0 < Z) (k : ℕ)
    (h : PolyLimit l A (W M) M) : ∀ᶠ i in l, Independent (A i) M k Z := by
  let S := sphere (0 : Space (k*M)) 1
  have hu : ∀ᶠ i in l, ∀ x ∈ S, obstruction M k x = 0 →
      ∃ z, Z < z ∧ response (A i) (direction (A i) k (k*M) x) z ≠ 0 := by
    apply filter_uniform (isCompact_sphere _ _)
    intro x hx
    have hn : x ≠ 0 := by
      intro he; simp [he] at hx
    by_cases ho : obstruction M k x = 0
    · obtain ⟨z,hz,he⟩ : ∃ z, Z < z ∧ response (W M) (direction (W M) k (k*M) x) z ≠ 0 := by
        by_contra! he
        exact hn (separate hM ho he)
      have hh := response_limit (h.comp (tendsto_fst (g := 𝓝 x))) tendsto_snd k (hZ.trans hz)
      filter_upwards [hh.eventually_ne he] with p hp _
      exact ⟨z,hz,hp⟩
    have ht := (((obstruction M k).continuous_of_finiteDimensional.tendsto x).comp
      (tendsto_snd (f := l))).eventually_ne ho
    filter_upwards [ht] with p hp he
    exact (hp he).elim
  filter_upwards [hu] with i hi x ho hr
  by_contra hn
  let a := ‖x‖⁻¹
  have ht : a • x ∈ S := by
    rw [show S = _ from rfl,mem_sphere,dist_zero_right,norm_smul]
    simp [a,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn)]
  obtain ⟨z,hz,he⟩ := hi _ ht (by simp [ho])
  apply he
  let R := sampleMap (A i) (hZ.trans hz)
  change R (direction (A i) k (k*M) (a • x)) = 0
  have hr' : R (direction (A i) k (k*M) x) = 0 := hr z hz
  rw [map_smul,map_smul,hr',smul_zero]

theorem Independent.samples (h : Independent H M k Z) (hZ : 0 < Z)
    (L : Space (k*M) →ₗ[ℝ] (ι → ℝ))
    (hn : N+(2*k+1)+Fintype.card ι ≤ 2*(k*M)) :
    ∃ z : Fin N → ℝ, StrictMono z ∧ (∀ i, Z < z i) ∧
      ∀ v : Fin N → ℝ, ∃ x, L x = 0 ∧
        ∀ j, response H (direction H k (k*M) x) (z j) = v j := by
  let D := (obstruction M k).prod L
  let R (z : Ioi Z) := (sampleMap H (hZ.trans z.property)).comp (direction H k (k*M))
  have hs (x) (he : D x = 0) (hx : ∀ z, R z x = 0) : x = 0 :=
    h x (congrArg Prod.fst he) (fun z hz => hx ⟨z,hz⟩)
  have hc : N + finrank ℝ (Vec (2*k+1) × (ι → ℝ)) ≤ finrank ℝ (Space (k*M)) := by
    simp only [Space,Vec,finrank_prod,finrank_pi,Fintype.card_fin]
    omega
  obtain ⟨z,hz,hu⟩ := sample_order D R hs hc
  refine ⟨fun i => z i,fun _ _ h => hz h,fun i => (z i).property,fun v => ?_⟩
  obtain ⟨x,hx,hx'⟩ := hu v
  exact ⟨x,congrArg Prod.snd hx,hx'⟩

end
end SmalePugh.Proof.Scales
end
