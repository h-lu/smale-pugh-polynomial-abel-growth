module

public import SmalePugh.Proof.ExtraGraph
public import SmalePugh.Proof.Chain
public import SmalePugh.Proof.InversePaths
import Mathlib.Tactic.Linarith

/-!
# Inward and outward matches with bounds along each half of the trajectory
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Generic
open SmalePugh.Support SmalePugh.Support.Growth
@[expose] public section


open Arc

structure Cut where
  c : ℝ
  inward : Bool
  mem : c ∈ Icc (0:ℝ) 1

def Cut.a (k : Cut) (l : Bool) := if k.inward then edge l else k.c
def Cut.b (k : Cut) (l : Bool) := if k.inward then k.c else edge l

structure Strip where
  C : Set ℝ
  D : Set ℝ
  openC : IsOpen C
  openD : IsOpen D
  connC : OrdConnected C
  connD : OrdConnected D

variable {p : Pair} {k : Cut} {S : Strip} {x y : ℝ}

def run (p : Pair) (k : Cut) (l : Bool) (x : ℝ) := out (shot p (k.a l) (k.b l) x)

def input (p : Pair) (k : Cut) (x : ℝ) := run p k true x 0

def gap (p : Pair) (k : Cut) (x : ℝ) :=
  endpoint p (k.a true) (k.b true) x - endpoint p (k.a false) (k.b false) x

structure Fits (p : Pair) (k : Cut) (S : Strip) (x : ℝ) : Prop where
  dom : ∀ l, x ∈ shotDomain p (k.a l) (k.b l)
  entry : input p k x ∈ S.C
  flow : ∀ l t, run p k l x t ∈ S.D

def hits (p : Pair) (S : Strip) :=
  {r ∈ S.C | Hyperbolic p 0 r ∧ ∀ t ∈ Icc (0:ℝ) 1, path p 0 r t ∈ S.D}

theorem Cut.left (k : Cut) : uIcc (k.a true) (k.b true) = Icc 0 k.c := by
  cases he : k.inward <;> simp [Cut.a,Cut.b,edge,he,uIcc_of_le k.mem.1,uIcc_of_ge k.mem.1]

theorem Cut.right (k : Cut) : uIcc (k.a false) (k.b false) = Icc k.c 1 := by
  cases he : k.inward <;> simp [Cut.a,Cut.b,edge,he,uIcc_of_le k.mem.2,uIcc_of_ge k.mem.2]

theorem Fits.solve (h : Fits p k S x) (l : Bool) :
    Solves p (k.a l) (k.b l) x (run p k l x) := shot_solves (h.dom l)

theorem run_end (p : Pair) (k : Cut) (l : Bool) (x : ℝ) :
    run p k l x (k.b l) = endpoint p (k.a l) (k.b l) x := out_final _

theorem Fits.matching (h : Fits p k S x) (he : gap p k x = 0) :
    input p k x ∈ closed p 0 ∧ ∀ t ∈ Icc (0:ℝ) 1, path p 0 (input p k x) t ∈ S.D := by
  let L := run p k true x
  let R := run p k false x
  have hl : Solves p 0 k.c (input p k x) L ∧ Solves p k.c 1 (R k.c) R ∧
      L k.c = R k.c ∧ R 1 = input p k x := by
    have h₁ := h.solve true
    have h₂ := h.solve false
    have h₃ : L (k.b true) = R (k.b false) := by
      unfold L R
      rw [run_end,run_end]
      exact sub_eq_zero.mp he
    change Solves p _ _ x L at h₁
    change Solves p _ _ x R at h₂
    change Solves p 0 k.c (L 0) L ∧ _ ∧ _ ∧ R 1 = L 0
    cases hi : k.inward <;> simp only [Cut.a,Cut.b,edge,hi,ite_true,ite_false,
      Bool.false_eq_true] at h₁ h₂ h₃
    · exact ⟨reverse_solves h₁,h₂.1.symm ▸ h₂,h₁.1.trans h₂.1.symm,h₃.symm⟩
    · exact ⟨h₁.1.symm ▸ h₁,reverse_solves h₂,h₃,h₂.1.trans h₁.1.symm⟩
  obtain ⟨u,hu,hL,hR⟩ := Compress.join_paths (F := velocity (𝕂 := ℝ) p) k.mem.1 k.mem.2
    hl.1 hl.2.1 hl.2.2.1
  have hu' : Solves p 0 1 (input p k x) u := hu
  refine ⟨⟨⟨u,hu'⟩,(eq_return hu').symm.trans
    ((hR (right_mem_Icc.mpr k.mem.2)).trans hl.2.2.2)⟩,?_⟩
  intro t ht
  rw [← eq_path hu' (Icc_subset_uIcc ht)]
  rcases le_total t k.c with h'|h'
  · rw [hL ⟨ht.1,h'⟩]
    exact h.flow true t
  · rw [hR ⟨h',ht.2⟩]
    exact h.flow false t

theorem Fits.strict (h : Fits p k S x) (h' : Fits p k S y) (hxy : x < y)
    (l : Bool) (t : ℝ) : run p k l x t < run p k l y t :=
  shot_strict (h.dom l) (h'.dom l) hxy (projIcc _ _ inf_le_sup t)

end
end SmalePugh.Proof.Generic
end
