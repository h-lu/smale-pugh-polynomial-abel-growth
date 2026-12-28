module

public import SmalePugh.Proof.StripCircuit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Simultaneous analytic returns for all compressed brackets
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Compress
open Support Support.Flow Support.Lens Support.Compression Support.Planar
@[expose] public section

variable {p : Pair} {m n : ℕ} {σ τ ε : ℝ} {T : ℝ → ℝ} {I : ℝ × ℝ}

namespace Family
variable (P : Family m n p)

theorem returns (hm : 1 ≤ m) (hmn : m ≤ n) (h : Factored p τ σ I T) (hε : 0 < ε) :
    ∀ᶠ w in stages, ∀ f g, (P.design τ w.1).realizes w.2.1 w.2.2 f g →
      ∃ R, SectionMap f g (sectionSet m w.1 w.2.2) (H m w.1 w.2.1) σ (Icc I.1 I.2) R ∧
        (∀ a ∈ Icc I.1 I.2, |R a-factor σ τ*T a| < ε) ∧ Bracket (fun a => R a-a) I := by
  let V := fun a => factor σ τ*T a
  have hab := h.2.1.1
  have h₀ := left_mem_Icc.mpr hab.le
  have h₁ := right_mem_Icc.mpr hab.le
  have ht : V I.1 < V I.2 :=
    mul_lt_mul_of_pos_left (factored_order h h₀ h₁ hab) (factor_pos σ τ)
  obtain ⟨d,hd,hb⟩ := stable_bracket (T := V) h.2.1
  let b := min ε (min d ((V I.2-V I.1)/2))
  have hpos : 0 < b := lt_min hε (lt_min hd (half_pos (sub_pos.mpr ht)))
  filter_upwards [good_parameters,P.full_response hm hmn h b hpos] with w hw hp f g hf
  let S := sectionSet m w.1 w.2.2
  let Y := H m w.1 w.2.1
  let R := shot f g σ S Y
  have hS := strip_regular m hw.1 hw.2.1 w.2.2
  have hr (a) (ha : a ∈ Icc I.1 I.2) :
      |R a-V a| < b ∧ ∃ u v, Y u = a ∧ Passage f g σ S u v := by
    obtain ⟨s,hs,he⟩ := hp _ _ hf _ ha
    obtain ⟨u,v,hu,hv,hp'⟩ := hs.passage
    have heq := shot_eq hS.1 hp'.flight
    rw [hu,hv] at heq
    exact ⟨by rw [show R a = s from heq]; exact he,u,v,hu,hp'⟩
  have ho : R I.1 < R I.2 := by
    have hle : b ≤ (V I.2-V I.1)/2 := (min_le_right _ _).trans (min_le_right _ _)
    linarith [(abs_lt.mp (hr _ h₀).1).2,(abs_lt.mp (hr _ h₁).1).1]
  have hm' := section_of_passages hS h.1 hab (fun _ h => (hr _ h).2) ho
  exact ⟨R,hm',fun a ha => (hr a ha).1.trans_le (min_le_left _ _),
    hb R hm'.2.2.1.continuousOn fun _ h => (hr _ h).1.trans_le
      ((min_le_right _ _).trans (min_le_left _ _))⟩

end Family

theorem compressedCircuit : CompressedCircuit := by
  intro p τ d n m N I σ T hp hm hmn hd hI hT ε hε
  let P := (family_exists hp hm hmn hd).some
  have hu := eventually_all.mpr (fun i => P.returns hm hmn (hT i) hε)
  have hv := good_parameters.and hu
  simp only [stages,eventually_curry_iff] at hv
  filter_upwards [hv,P.approx hε,self_mem_nhdsWithin] with η he hq hη
  refine ⟨P.Q.poly η,P.A.poly η,P.fits hη,hq,?_⟩
  filter_upwards [he] with e hδ
  filter_upwards [hδ] with δ h
  obtain ⟨f,g,hfg,hfield⟩ := clearingDegree n m (meanB p) τ η e δ _ _ hm hmn hη
    h.1.2.1 h.1.2.2.1 (P.fits hη)
  refine ⟨f,g,hfg,hfield,⟨hI,fun i => ?_⟩,fun i => ?_⟩
  · obtain ⟨R,hR,_,hb⟩ := h.2 i f g hfield
    exact ⟨σ i,R,hR,hb⟩
  obtain ⟨R,hR,ha,_⟩ := h.2 i f g hfield
  exact ⟨R,hR,ha⟩

theorem finite (d N : ℕ) (p : Pair) (s : Fin N → ℝ) (hd : 1 ≤ d) (hp : DegreeLE p d)
    (hs : Selection p false s) : FieldWith (compressionDegree d+3) (N+2) := by
  obtain ⟨c,_,_,_,_,_,h⟩ := factorBrackets p N s hs 1 one_pos
  obtain ⟨τ,_,_,I,hI,hT,_⟩ := h 0
  choose σ T hh using hT
  let n := compressionDegree d
  obtain ⟨hn,_,hc,hmax⟩ := degreeThreshold d hd
  obtain ⟨η,Q,A,_,_,he⟩ := (compressedCircuit _ τ d n (n-2) _ I σ T (degree_shift c hp)
    (by omega) (by omega) hc hI hh 1 one_pos).exists
  obtain ⟨e,hδ⟩ := he.exists
  obtain ⟨δ,f,g,hfg,_,hr,_⟩ := hδ.exists
  rw [hmax] at hfg
  exact field_of_crossings hfg hr

theorem comparison (d : ℕ) (hd : 1 ≤ d) : HP d + 1 ≤ Hpl (compressionDegree d+3) := by
  simpa using omit_origin (k := 1) (d := d) (D := compressionDegree d+3)
    (fun p N s => finite d N p s hd)

theorem finiteLifts : FiniteLifts := ⟨Lens.finite_pair,finite⟩

end
end SmalePugh.Proof.Compress
end
