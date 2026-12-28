module

public import SmalePugh.Proof.CubeSum
import Mathlib.Tactic.Linarith

/-!
# The parity of a cubical coloring with opposite boundary values
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Cube
open SmalePugh.Support SmalePugh.Support.Growth
@[expose] public section


open Finset

variable {ι : Type} [DecidableEq ι] {f : ι → Grid ι → Bit} {N : ℕ}
  {i : ι} {L : List ι} {x : Grid ι}

theorem edge_vanish (hf : BoundaryData N f) (_hi : i ∈ L)
    (hd : L.Nodup) (hx : x i = 0) {H : Grid ι → Bit} {F : List ι} (hF : i ∈ F) :
    total N (L.erase i) (fun y =>
      H (move i N y) * parity f F (L.toFinset.erase i) (move i N y) -
      H y * parity f F (L.toFinset.erase i) y) x = 0 := by
  rw [← total_zero N (L.erase i) x]
  apply total_congr
  intro y hy
  have he : y i = 0 := (hy i (by simp [hd.mem_erase_iff])).trans hx
  have he' : move i N y i = N := by rw [move_here,he,zero_add]
  rw [face_zero hf hF (notMem_erase _ _) (.inr he'),face_zero hf hF (notMem_erase _ _) (.inl he),
    mul_zero,mul_zero,sub_self]

theorem total_parity (hf : BoundaryData N f) (hd : L.Nodup)
    (hx : ∀ i ∈ L, x i = 0) : total N L (parity f L L.toFinset) x = 1 := by
  induction L generalizing x with
  | nil => rfl
  | cons i L ih =>
    rw [parity,total_boundary,sum_eq_single_of_mem i (by simp)]
    · obtain ⟨hi,hL⟩ := List.nodup_cons.mp hd
      rw [List.erase_cons_head,List.toFinset_cons,erase_insert (by simpa using hi)]
      have he : total N L (fun y => f i (move i N y) * parity f L L.toFinset (move i N y) -
          f i y * parity f L L.toFinset y) x =
          total N L (fun y => parity f L L.toFinset (move i N y)) x := by
        apply total_congr
        intro y hy
        have h₀ := (hy i hi).trans (hx i (by simp))
        rw [(hf i y).1 h₀,(hf i (move i N y)).2 (by rw [move_here,h₀,zero_add]),
          one_mul,zero_mul,sub_zero]
      rw [he,total_move]
      apply ih hL
      intro j hj
      rw [move_other (show j ≠ i from fun he => hi (he ▸ hj)),hx _ (by simp [hj])]
    · intro j hj hj'
      have hm := List.mem_toFinset.mp hj
      exact edge_vanish hf hm hd (hx _ hm) ((List.mem_cons.mp hm).resolve_left hj')

theorem color_change [Fintype ι] (hf : BoundaryData N f) :
    ∃ x : Grid ι, ∀ i, ∃ y : Grid ι, Vertex Finset.univ x y ∧ f i y ≠ f i x := by
  let L := (Finset.univ : Finset ι).toList
  have he : L.toFinset = Finset.univ := by simp [L]
  have hh := total_parity hf (Finset.nodup_toList (Finset.univ : Finset ι))
    (x := fun _ => 0) (fun _ _ => rfl)
  have ht : ∃ x, parity f L L.toFinset x ≠ 0 := by
    by_contra! hn
    have hz : parity f L L.toFinset = fun _ => 0 := funext hn
    change total N L (parity f L L.toFinset) _ = 1 at hh
    rw [hz,total_zero] at hh
    exact zero_ne_one hh
  obtain ⟨x,hx⟩ := ht
  rw [he] at hx
  exact ⟨x,fun i => parity_changes hx (by simp [L])⟩

end
end SmalePugh.Proof.Cube
end
