module

public import SmalePugh.Proof.EndCuts
public import SmalePugh.Proof.ElementaryPowers
import Mathlib.Tactic.Linarith

/-!
# Approximation of a finite forward word by one positive profile
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Kinetics
open SmalePugh.Support SmalePugh.Support.Growth
@[expose] public section


open Real Polynomial Fusion

variable {m J : ℕ} {w : Word} {z : ℝ} {first : Bool}

theorem good_get (hw : Admissible m w) : GoodList m w.get :=
  fun i => hw (w.get i) (List.get_mem _ _)

theorem packed_limit (first : Bool) (hm : 0 < m) (hw : Admissible m w)
    (hl : 0 < w.length) (hJ : w.length ≤ J) (hz : 0 < z) :
    Tendsto (fun u => step first (1,packed m J w.get u) z) (𝓝[>] 0) (𝓝 (run first w z)) := by
  have hg := good_get hw
  let P (u : ℝ) := packed m J w.get u
  have hp (u : ℝ) (hu : 0 < u) : Profile (P u) := packed_profile hm hJ (hl.trans_le hJ) hg hu
  have hv (u : ℝ) (hu : 0 < u) := elementary_log (a := (1,P u)) first one_pos (hp u hu) hz
  choose! X h₁ h₂ hd using hv
  obtain ⟨d,h₀,he⟩ := limits_at_cuts hl (X := X) (fun u hu => ⟨h₁ u hu,h₂ u hu⟩)
  have hcut (k : ℕ) (hk : k ≤ w.length) :
      Tendsto (fun u => X u (d.value k u/u)) (𝓝[>] 0) (𝓝 (log (run first (w.take k) z))) := by
    induction k with
    | zero => simpa only [List.take_zero] using! h₀
    | succ k ih =>
      have hi : k < w.length := hk
      have ht : Admissible m (w.take k) := fun a ha => hw a (List.mem_of_mem_take ha)
      rw [List.take_succ_eq_append_getElem hi,run_append]
      exact advance_cut (J := J) (d := d) (first := first) hg hm
        (fun u hu t => by simpa only [one_mul] using! hd u hu t)
        ⟨k,hi⟩ (hz.trans_le (run_le ht hz)) (ih (by omega))
  have ht := hcut w.length le_rfl
  rw [List.take_length] at ht
  have h := (ht.congr_dist he).rexp
  rw [exp_log (hz.trans_le (run_le hw hz))] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  exact exp_log (hz.trans (step_strict (a := (1,P u)) first one_pos (hp u hu) hz))

theorem nonempty_lists {v : Word} {x : ℕ → ℝ} {N : ℕ} (hn : 2 ≤ N) (hw : Admissible m w)
    (hv : Admissible m v) (ha : Alternates N x (run first w) (run first v)) :
    0 < w.length ∧ 0 < v.length := by
  have h₀ := ha.2.2 0 (by omega)
  have h₁ := ha.2.2 1 (by omega)
  constructor
  · by_contra! h
    have he : w = [] := List.length_eq_zero_iff.mp (by omega)
    rw [he,show run first [] (x 0) = x 0 from rfl] at h₀
    linarith [run_le (first := first) hv (ha.2.1 0)]
  by_contra! h
  have he : v = [] := List.length_eq_zero_iff.mp (by omega)
  rw [he,show run first [] (x 1) = x 1 from rfl] at h₁
  linarith [run_le (first := first) hw (ha.2.1 1)]

def PositiveProfile (q : ℕ) (Q : Polynomial ℝ) := Q.natDegree = q ∧ ∀ t : ℝ, 0 < Q.eval t

theorem PositiveProfile.profile {q : ℕ} {Q : Polynomial ℝ} (h : PositiveProfile q Q)
    (hq : 0 < q) (he : Even q) : Profile Q :=
  ⟨h.1.symm ▸ hq,h.1.symm ▸ he,fun t => (h.2 t).le⟩

def AlternatingPair (first : Bool) (n q : ℕ) :=
  ∃ (P Q : Polynomial ℝ) (x : ℕ → ℝ), PositiveProfile q P ∧ PositiveProfile q Q ∧
    Alternates (2^n) x (step first (1,P)) (step first (1,Q))

theorem single_pair {n : ℕ} (hn : 0 < n) (hJ : 0 < J) (hm : 0 < m)
    (h : ShortPair first n J m) : AlternatingPair first n (2*m*J) := by
  obtain ⟨w,v,x,hw,hv,hl,hk,ha⟩ := h
  obtain ⟨hw',hv'⟩ := nonempty_lists (Nat.one_lt_two_pow hn.ne') hw hv ha
  let P (u : ℝ) := packed m J w.get u
  let Q (u : ℝ) := packed m J v.get u
  have ht : ∀ᶠ u : ℝ in 𝓝[>] 0, ∀ i ∈ Finset.range (2^n),
      0 < (-1:ℝ)^i * (step first (1,P u) (x i)-step first (1,Q u) (x i)) := by
    apply (Finset.eventually_all _).mpr
    intro i hi
    have h₁ := packed_limit first hm hw hw' hl (ha.2.1 i)
    have h₂ := packed_limit first hm hv hv' hk (ha.2.1 i)
    exact ((h₁.sub h₂).const_mul ((-1:ℝ)^i)).eventually
      (lt_mem_nhds (ha.2.2 i (Finset.mem_range.mp hi)))
  obtain ⟨u,hu,hu'⟩ := (ht.and eventually_mem_nhdsWithin).exists
  exact ⟨P u,Q u,x,⟨degree_packed hm hl hJ (good_get hw) hu',packed_pos J (good_get hw) hu'⟩,
    ⟨degree_packed hm hk hJ (good_get hv) hu',packed_pos J (good_get hv) hu'⟩,
    ha.1,ha.2.1,fun i hi => hu i (Finset.mem_range.mpr hi)⟩

theorem positive_profiles :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ first : Bool, ∃ q : ℕ, 4 ≤ q ∧ Even q ∧
      (q:ℝ) ≤ 2*exp (C*cost n) ∧ AlternatingPair first n q := by
  obtain ⟨C,hC,he⟩ := short_pairs
  refine ⟨C,hC,?_⟩
  filter_upwards [he,eventually_gt_atTop 0] with n hn hn' first
  obtain ⟨J,m,hj,hm,hb,hh⟩ := hn first
  refine ⟨2*m*J,by nlinarith,(even_two.mul_right _).mul_right _,?_,
    single_pair hn' hj (by omega) hh⟩
  push_cast
  linarith

end
end SmalePugh.Proof.Kinetics
end
