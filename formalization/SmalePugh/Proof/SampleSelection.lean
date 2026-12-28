module

public import SmalePugh.Proof.LevelContinuity
import Mathlib.Tactic.Linarith

/-!
# Selecting ordered, freely prescribable samples after linear constraints
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Scales
open SmalePugh.Support
@[expose] public section


open Module

variable {E V β : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    [LinearOrder β] {n : ℕ}

theorem sample_set (L : E →ₗ[ℝ] V) (R : β → E →ₗ[ℝ] ℝ)
    (hs : ∀ x, L x = 0 → (∀ z, R z x = 0) → x = 0)
    (hn : n + finrank ℝ V ≤ finrank ℝ E) :
    ∃ s : Finset β, s.card = n ∧ ∀ v : β → ℝ, ∃ x, L x = 0 ∧ ∀ z ∈ s, R z x = v z := by
  induction n with
  | zero => exact ⟨∅,rfl,fun _ => ⟨0,map_zero _,by simp⟩⟩
  | succ n ih =>
    obtain ⟨s,hc,hu⟩ := ih (by omega)
    let A := L.prod (LinearMap.pi fun z : s => R z.val)
    have ha : LinearMap.ker A ≠ ⊥ := by
      apply LinearMap.ker_ne_bot_of_finrank_lt
      rw [finrank_prod,finrank_pi,Fintype.card_coe,hc]
      omega
    obtain ⟨w,hw,hw'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ha
    change (L w,fun z : s => R z.val w) = (0,0) at hw
    have hw₁ := congrArg Prod.fst hw
    have hw₂ (z) (hz : z ∈ s) : R z w = 0 := congrFun (congrArg Prod.snd hw) ⟨z,hz⟩
    obtain ⟨z,hz⟩ : ∃ z, R z w ≠ 0 := by
      by_contra! he
      exact hw' (hs _ hw₁ he)
    have hz' : z ∉ s := fun h => hz (hw₂ z h)
    refine ⟨insert z s,by rw [Finset.card_insert_of_notMem hz',hc],fun v => ?_⟩
    obtain ⟨x,hx,hx'⟩ := hu v
    let a := (v z-R z x)/R z w
    change L w = 0 at hw₁
    refine ⟨x+a • w,by simp [hx,hw₁],fun t ht => ?_⟩
    rw [map_add,map_smul,smul_eq_mul]
    rcases Finset.mem_insert.mp ht with h | h
    · subst t
      rw [show a*R z w = v z-R z x from div_mul_cancel₀ _ hz]
      ring
    rw [hw₂ _ h,mul_zero,add_zero,hx' _ h]

theorem sample_order (L : E →ₗ[ℝ] V) (R : β → E →ₗ[ℝ] ℝ)
    (hs : ∀ x, L x = 0 → (∀ z, R z x = 0) → x = 0)
    (hn : n + finrank ℝ V ≤ finrank ℝ E) :
    ∃ z : Fin n → β, StrictMono z ∧ ∀ v : Fin n → ℝ, ∃ x, L x = 0 ∧ ∀ j, R (z j) x = v j := by
  obtain ⟨s,hc,hu⟩ := sample_set L R hs hn
  let z := s.orderEmbOfFin hc
  refine ⟨z,z.strictMono,fun v => ?_⟩
  obtain ⟨x,hx,hx'⟩ := hu (Function.extend z v 0)
  exact ⟨x,hx,fun j => (hx' _ (s.orderEmbOfFin_mem hc j)).trans
    (z.injective.extend_apply v 0 j)⟩

end
end SmalePugh.Proof.Scales
end
