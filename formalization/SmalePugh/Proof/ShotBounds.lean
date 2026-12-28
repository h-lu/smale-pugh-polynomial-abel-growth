module

public import SmalePugh.Proof.OrientedShots
import Mathlib.Tactic.Linarith

/-!
# Open strip conditions persist under perturbation and between neighboring shots
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Generic
open SmalePugh.Support SmalePugh.Support.Growth
@[expose] public section


open Arc
variable {p : Pair} {k : Cut} {S : Strip} {x y z : ℝ}

theorem build_fits {u : Bool → ℝ → ℝ}
    (h : ∀ l, Solves p (k.a l) (k.b l) x (u l)) (hc : u true 0 ∈ S.C)
    (hd : ∀ l t, t ∈ uIcc (k.a l) (k.b l) → u l t ∈ S.D) :
    Fits p k S x ∧ gap p k x = u true (k.b true) - u false (k.b false) := by
  have hh := fun l => shot_of_solves (h l)
  refine ⟨⟨fun l => (hh l).1,?_,?_⟩,by rw [gap,(hh true).2.2,(hh false).2.2]⟩
  · have ht : (0:ℝ) ∈ uIcc (k.a true) (k.b true) := by
      rw [k.left]; exact left_mem_Icc.mpr k.mem.1
    rwa [input,run,(hh true).2.1 ht]
  intro l t
  let v := projIcc (k.a l ⊓ k.b l) (k.a l ⊔ k.b l) inf_le_sup t
  change shot p (k.a l) (k.b l) x v ∈ S.D
  rw [(shot_ivp (hh l).1).unique (ivp_of_solves (h l))]
  exact hd l _ v.property

theorem Fits.between (h : Fits p k S x) (h' : Fits p k S y) (hz : z ∈ uIcc x y) :
    Fits p k S z := by
  have hd (l : Bool) := (shot_connected _ _ _).uIcc_subset (h.dom l) (h'.dom l) hz
  have hu (l : Bool) (t : ℝ) : run p k l z t ∈ uIcc (run p k l x t) (run p k l y t) := by
    let v := projIcc _ _ (inf_le_sup (a := k.a l) (b := k.b l)) t
    rcases mem_uIcc.mp hz with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · exact mem_uIcc_of_le (shot_mono (h.dom l) (hd l) h₁ v) (shot_mono (hd l) (h'.dom l) h₂ v)
    · exact mem_uIcc_of_ge (shot_mono (h'.dom l) (hd l) h₁ v) (shot_mono (hd l) (h.dom l) h₂ v)
  exact ⟨hd,S.connC.uIcc_subset h.entry h'.entry (hu true 0),
    fun l t => S.connD.uIcc_subset (h.flow l t) (h'.flow l t) (hu l t)⟩

theorem Fits.cont (h : Fits p k S x) : ContinuousAt (gap p k) x :=
  (end_cont (h.dom true)).sub (end_cont (h.dom false))

variable {q : ℝ → Pair} {s : ℝ}

theorem Fits.near (h : Fits (q s) k S x) (hq : Family q) :
    ∀ᶠ v in 𝓝 s, Fits (q v) k S x := by
  have h₁ (l : Bool) := hq.shot_near (h.dom l)
  have h₂ (l : Bool) : ∀ᶠ v in 𝓝 s, ∀ t, run (q v) k l x t ∈ S.D := by
    have hD : range (shot (q s) (k.a l) (k.b l) x) ⊆ S.D := by
      rintro _ ⟨u,rfl⟩
      have hu := h.flow l u
      rwa [run,out_mem _ u.prop] at hu
    filter_upwards [(h₁ l).1.continuousAt.eventually
      (ContinuousMap.eventually_range_subset S.openD hD)] with v hv t
    exact hv ⟨projIcc _ _ inf_le_sup t,rfl⟩
  have hc : ContinuousAt (fun v => input (q v) k x) s :=
    (ContinuousMap.evalCLM ℝ (M := ℝ)
      (projIcc _ _ (inf_le_sup (a := k.a true) (b := k.b true)) 0)).continuous.continuousAt.comp
        (h₁ true).1.continuousAt
  filter_upwards [hc.eventually (S.openC.eventually_mem h.entry),
    eventually_all.mpr (fun l => (h₁ l).2),eventually_all.mpr h₂] with v hC hd hD
  exact ⟨hd,hC,hD⟩

theorem Fits.gap_cont (h : Fits (q s) k S x) (hq : Family q) :
    ContinuousAt (fun v => gap (q v) k x) s :=
  (end_near hq (h.dom true)).sub (end_near hq (h.dom false))

end
end SmalePugh.Proof.Generic
end
