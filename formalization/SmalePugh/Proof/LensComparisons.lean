module

public import SmalePugh.Proof.ExtraOvals
public import SmalePugh.Proof.Counts

/-!
# Both linear degree comparisons with extended counts
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof
open Support Support.Lens Support.Planar
@[expose] public section

theorem concatenate_crossings {n m : ℕ} {f g : BiPoly} {S : Set (ℝ × ℝ)} {H : ℝ × ℝ → ℝ}
    {I : Fin n → ℝ × ℝ} {J : Fin m → ℝ × ℝ}
    (hI : Crossings f g S H I) (hJ : Crossings f g S H J)
    (h : ∀ i j, (I i).2 < (J j).1) :
    Crossings f g S H (Fin.append I J) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i
    cases i using Fin.addCases with
    | left i => rw [Fin.append_left]; exact hI.1.1 i
    | right i => rw [Fin.append_right]; exact hJ.1.1 i
  · intro i j
    cases i using Fin.addCases <;> cases j using Fin.addCases <;>
      simp only [Fin.append_left,Fin.append_right] <;> intro hn
    · exact hI.1.2 _ _ fun e => hn (congrArg (Fin.castAdd _) e)
    · exact disjoint_intervals (h _ _)
    · exact (disjoint_intervals (h _ _)).symm
    · exact hJ.1.2 _ _ fun e => hn (congrArg (Fin.natAdd _) e)
  intro i
  cases i using Fin.addCases with
  | left i => rw [Fin.append_left]; exact hI.2 i
  | right i => rw [Fin.append_right]; exact hJ.2 i

namespace Lens

theorem finite {r N : ℕ} {p : Pair} {pos : Bool} {s : Fin N → ℝ} (hr : 2 ≤ r)
    (hd : DegreeLE p (allowed r pos)) (hs : Selection p pos s) :
    FieldWith (bound r pos) (N+(r-1)) := by
  obtain ⟨δ,α,M,_,_,hm,_,hn,I,hI,hT⟩ := chooseHeight p pos N s hs 1 one_pos
  obtain ⟨_,_,hc⟩ := extraOvals _ pos r N α M I hr (degree_shift δ hd) hm hn hI hT
  obtain ⟨_,f,g,hfg,_,hi,J,hj,_,h⟩ := (hc 0).exists
  exact field_of_crossings hfg (concatenate_crossings hi hj h)

theorem finite_pair (r d N : ℕ) (p : Pair) (s : Fin N → ℝ) (hr : 2 ≤ r) (hp : DegreeLE p d) :
    (d ≤ 2*r+1 → Selection p false s → FieldWith (r+3) (N+(r-1))) ∧
    (d ≤ 2*r-1 → Selection p true s → FieldWith (r+2) (N+(r-1))) := by
  exact ⟨fun hd hs => finite (pos := false) hr ⟨hp.1.trans hd,hp.2.trans hd⟩ hs,
    fun hd hs => finite (pos := true) hr ⟨hp.1.trans hd,hp.2.trans hd⟩ hs⟩

theorem comparison (r d : ℕ) (hr : 2 ≤ r) (hd : d ≤ 2*r+1) :
    HP d + ↑(r-2) ≤ Hpl (r+3) := by
  apply omit_origin
  intro p N s hp hs
  rw [show r-2+1 = r-1 by omega]
  exact (finite_pair r d N p s hr hp).1 hd hs

theorem positive_comparison (r d : ℕ) (hr : 2 ≤ r) (hd : d ≤ 2*r-1) :
    Hplus d + ↑(r-1) ≤ Hpl (r+2) :=
  positive_count fun p N s hp => (finite_pair r d N p s hr hp).2 hd

end Lens
end
end SmalePugh.Proof
end
