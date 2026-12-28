module

public import SmalePugh.Proof.DirectMixture
import Mathlib.Tactic.Linarith

/-!
# Compactness of the normalized divided inverse and forward maps
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Cub
open SmalePugh.Support SmalePugh.Support.Cubic
@[expose] public section

open Polynomial

open Metric
def liftRay (x : Chart) : Bundle := (x,ray x)

theorem extract_ray (p : ℕ → Pair) (hp : ∀ n, NormalizedNoncenter (p n)) :
    ∃ (l : ℕ → ℕ) (u : ℕ → Chart) (y : Bundle), StrictMono l ∧
      (∀ n, (u n).valid ∧ (u n).data = p (l n) ∧ 0 < (u n).delta) ∧
      Tendsto (liftRay ∘ u) atTop (𝓝 y) ∧ Admissible y := by
  choose x hx he using (fun n => (coverage (p n)).mp (hp n).1)
  have hd (n : ℕ) : 0 < (x n).delta :=
    (centers _ (hx n)).2.2 (by rw [he]; exact (hp n).2.2)
  obtain ⟨B,hB⟩ := chart_bound 1
  have hb (n : ℕ) : liftRay (x n) ∈ closedBall (0:Bundle) (max B 1) := by
    rw [mem_closedBall,dist_zero_right,Prod.norm_def]
    refine max_le_max (hB (x n) (hx n) ?_) (ray_bound _ (hx n) (hd n))
    rw [he]
    exact normalized_vec (hp n).1 (hp n).2.1
  obtain ⟨y,_,l,hl,hy⟩ := (isCompact_closedBall (0:Bundle) (max B 1)).tendsto_subseq hb
  refine ⟨l,x ∘ l,y,hl,fun n => ⟨hx _,he _,hd _⟩,hy,admissible_closed.mem_of_tendsto hy ?_⟩
  exact Eventually.of_forall fun n => admissible_ray (x (l n)) (hx _) (by rw [he]; exact hp _)

theorem divided_limit {u : ℕ → Chart} {y : Bundle} (hu : Tendsto (liftRay ∘ u) atTop (𝓝 y))
    (hv : ∀ i, (u i).valid) (hd : ∀ i, 0 < (u i).delta)
    {f : Pair → ℂ → ℂ} {g : Bundle → ℂ → ℂ}
    (hg : HolomorphicFamily g y 0)
    (hs : ∀ᶠ x : Chart × ℂ in 𝓝 (y.1,0), x.1.valid →
      f x.1.data x.2 = (x.1.delta:ℂ)*g (x.1,ray x.1) x.2) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), LimitOn r (dividedBy f u) (g y) := by
  apply extract_limit hg hu
  have hm : Continuous (fun v : Bundle × ℂ => (v.1.1,v.2)) := by fun_prop
  filter_upwards [(hm.tendsto (y,0)).eventually hs] with ⟨x,z⟩ h i hi
  change x = liftRay (u i) at hi
  subst x
  change g (liftRay (u i)) z = f (u i).data z / ((u i).delta : ℂ)
  rw [eq_div_iff (Complex.ofReal_ne_zero.mpr (hd i).ne'),mul_comm]
  exact (h (hv i)).symm

theorem compactDivision : CompactDivision := by
  intro p hp
  obtain ⟨l,u,y,hl,h,hu,hy⟩ := extract_ray p hp
  have h₁ := divided_limit hu (fun i => (h i).1) (fun i => (h i).2.2)
    (mix_family y) (f := I) (mix_spec _)
  have h₂ := divided_limit hu (fun i => (h i).1) (fun i => (h i).2.2)
    (restored_family y) (f := DC) (restored_spec _)
  obtain ⟨r,hr,hr'⟩ := (h₁.and h₂).exists
  exact ⟨l,u,y.1,mix y,restored y,r,hl,h,hu.fst_nhds,hy.valid,hy.normalized,hr,hr',
    restored_order y,(restored_order y) ▸ mix_bound hy⟩

end
end SmalePugh.Proof.Cub
end
