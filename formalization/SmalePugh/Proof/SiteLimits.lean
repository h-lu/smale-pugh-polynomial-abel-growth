module

public import SmalePugh.Proof.MarkedSites
import Mathlib.Tactic.Linarith

/-!
# Joining the active and inactive estimates on each side of the cut
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Nodes
open SmalePugh.Support SmalePugh.Support.Growth
@[expose] public section


open Generic Kinetics Fusion Polynomial Scalar

variable {ι : Type} {l : Filter ι} {δ : ι → ℝ} {A H : ι → ℝ → ℝ} {s : Sites}
  {D : Tag → ℝ} {Q : Bool → Polynomial ℝ} {i : Bool}

structure Layers (l : Filter ι) (δ : ι → ℝ) (s : Sites) (D : Tag → ℝ)
    (Q : Bool → Polynomial ℝ) (i : Bool) (A H : ι → ℝ → ℝ) : Prop where
  shrinks : Tendsto δ l (𝓝[>] 0)
  profile : ∀ j, Profile (Q j)
  across : Across D
  continuous : ∀ᶠ v in l, ContinuousOn (A v) (Icc 0 1) ∧ ContinuousOn (H v) (Icc 0 1) ∧
    ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ H v t
  tail : ∀ u, TailBound l δ (s.x u) A H
  speed : ∀ j, LocalLimit l (Kinetics.peak δ (s.x (i,j)) A) (fun _ => D (i,j))
  shape : ∀ j, LocalLimit l (closeUp δ (s.x (i,j)) H) (fun v => (Q j).eval (D (i,j)*v))
  inactive : ∀ j v, Quiet l v (Kinetics.peak δ (s.x (!i,j)) A) (closeUp δ (s.x (!i,j)) H)
  exterior : ∀ t ∈ Icc (0:ℝ) 1, (∀ u, t ≠ s.x u) → Quiet l t A H

theorem Layers.passage (h : Layers l δ s D Q i A H) (j : Bool) :
    Kinetics.Passage l δ A H ((s.join D i).a j) ((s.join D i).b j)
      (s.x (i,j)) (s.x (!i,j)) (D (i,j)) (Q j) := by
  have hs := uIcc_subset_Icc ((s.join D i).a_mem j) ((s.join D i).b_mem j)
  have hd := s.direction h.across i j
  refine ⟨h.shrinks,h.profile j,hd.1,hd.2,s.inj.ne (by simp),?_,h.tail _,
    h.speed _,h.shape _,h.tail _,h.inactive _,?_⟩
  · exact h.continuous.mono fun _ hv =>
      ⟨hv.1.mono hs,hv.2.1.mono hs,fun _ ht => hv.2.2 _ (hs ht)⟩
  intro t ht hn hm
  apply h.exterior t (hs ht)
  rw [s.half] at ht
  exact s.no_site ht hn hm

theorem Layers.pattern (h : Layers l δ s D Q i A H) {first : Bool} {n : ℕ}
    {u : ℕ → ℝ} {p : ι → Pair} {X : ι → RHS} {κ : ℝ} {S : ι → Strip}
    (ha : Alternates (2^n) u (step first (1,Q true)) (step first (1,Q false)))
    (hr : Ready l p (fun v => kernelField first (A v) (H v)) X κ S) :
    ∀ᶠ v in l, Pattern (p v) (S v) (2^n-1) :=
  pattern_of_passages (k := s.join D i) (c := fun j => s.x (i,j))
    (d := fun j => D (i,j)) (e := fun j => s.x (!i,j)) (Q := Q) hr ha h.passage

structure Data (first : Bool) (n q : ℕ) where
  Q : Bool → Polynomial ℝ
  u : ℕ → ℝ
  length : 4 ≤ q
  even : Even q
  shape : ∀ j, PositiveProfile q (Q j)
  alt : Alternates (2^n) u (step first (1,Q true)) (step first (1,Q false))

theorem profiles {first : Bool} {n q : ℕ} (p : Data first n q) (j : Bool) :
    Profile (p.Q j) := (p.shape j).profile (by have := p.length; omega) p.even

theorem data_exists {first : Bool} {n q : ℕ} (hq : 4 ≤ q) (he : Even q)
    (h : AlternatingPair first n q) : Nonempty (Data first n q) := by
  obtain ⟨P,Q,u,hP,hQ,ha⟩ := h
  exact ⟨⟨fun j => if j then P else Q,u,hq,he,by intro j; cases j; exact hQ; exact hP,ha⟩⟩

end
end SmalePugh.Proof.Nodes
end
