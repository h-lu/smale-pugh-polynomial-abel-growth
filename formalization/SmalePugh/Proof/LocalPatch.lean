module

public import SmalePugh.Proof.InsertedLimits
import Mathlib.Tactic.Linarith

/-!
# A local polynomial and its positive high-order remainder
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Nodes
open SmalePugh.Support SmalePugh.Support.Growth
@[expose] public section


open Gaps Kinetics Polynomial Real

def bulk (k q : ℕ) (δ r : ℝ) := δ^k * (r/δ)^q

def sizeAt (k q m : ℕ) (δ r : ℝ) := bulk k q δ r + r^(2*m)

structure Patch (c : ℝ) (m k q : ℕ) (Q : Polynomial ℝ) (b : ℝ) (P : ℝ → ℝ → ℝ) : Prop where
  order : k < 2*m
  degree : Q.natDegree = q
  positive : 0 < b
  even : Even q
  lead : 0 < Q.leadingCoeff
  width : 0 < q
  form : ∃ M : ℝ → ℝ, Tendsto M pointFilter (𝓝 b) ∧ Contact c m P
    (fun δ t => δ^k * M δ * Q.eval (zoom c δ t))

variable {α : Type} {l : Filter α} {c b : ℝ} {m k q : ℕ} {P : ℝ → ℝ → ℝ}
    {Q : Polynomial ℝ} {δ r : α → ℝ}

theorem bulk_pos (k : ℕ) {d t : ℝ} (he : Even q) (hd : 0 < d) (ht : t ≠ 0) :
    0 < bulk k q d t :=
  mul_pos (pow_pos hd k) (he.pow_pos (div_ne_zero ht hd.ne'))

theorem size_pos (k m : ℕ) {d t : ℝ} (he : Even q) (hd : 0 < d) (ht : t ≠ 0) :
    0 < sizeAt k q m d t :=
  add_pos (bulk_pos k he hd ht) (by rw [pow_mul]; exact pow_pos (sq_pos_of_ne_zero ht) _)

theorem pow_ratio {u : α → ℝ} {i j : ℕ} (hu : Tendsto u l (𝓝 0)) (h : i < j) :
    Tendsto (fun z => u z^j/u z^i) l (𝓝 0) := by
  have hh := hu.pow (j-i)
  rw [zero_pow (by omega)] at hh
  refine hh.congr fun z => ?_
  rcases eq_or_ne (u z) 0 with he|he
  · simp [he,zero_pow (by omega : j ≠ 0),zero_pow (by omega : j-i ≠ 0)]
  exact pow_sub₀ _ he h.le

theorem Patch.near (hp : Patch c m k q Q b P) :
    LocalLimit pointFilter (fun d v => P d (readAt c d v)/d^k) (fun v => b*Q.eval v) := by
  obtain ⟨M,hM,E,a,_,ht,he⟩ := hp.form
  intro v
  have hh := ((hM.comp tendsto_fst).mul ((Q.continuous.tendsto _).comp (local_time v))).add
    (((pow_ratio (small_param v) hp.order).mul ((local_time v).pow (2*m))).mul
      (ht.comp (at_site c v)))
  rw [zero_mul,zero_mul,add_zero] at hh
  refine hh.congr' ?_
  filter_upwards [tendsto_fst.eventually he,pos_param v] with z hz hd
  simp only [Function.comp_apply,Function.uncurry,hz,zoom_read _ _ hd.ne']
  rw [show readAt c z.1 z.2 - c = z.1*z.2 by unfold readAt; ring,mul_pow]
  field_simp

theorem Patch.mark (hp : Patch c m k q Q b P) (hq : 0 < Q.eval 0) :
    ∀ᶠ d in pointFilter, 0 < P d c := by
  have ht := (hp.near 0).comp (tendsto_id.prodMk (tendsto_const_nhds (x := (0:ℝ))))
  filter_upwards [ht.eventually (lt_mem_nhds (mul_pos hp.positive hq)),self_mem_nhdsWithin]
    with d hd he
  simp only [Function.comp_apply,id,readAt,mul_zero,add_zero] at hd
  exact (div_pos_iff_of_pos_right (pow_pos (show 0 < d from he) _)).mp hd

theorem outer_facts (h : Outer l δ r) :
    ∀ᶠ i in l, 0 < δ i ∧ r i ≠ 0 := (h.small.eventually self_mem_nhdsWithin).and h.nonzero

theorem outer_read (h : Outer l δ r) (c v : ℝ) :
    Tendsto (fun z : α × ℝ => (δ z.1,readAt c (r z.1) z.2)) (l ×ˢ 𝓝 v) (approach c) := by
  have ht : Tendsto (fun z : α × ℝ => readAt c (r z.1) z.2) (l ×ˢ 𝓝 v) (𝓝 c) := by
    simpa [readAt] using (((h.near.comp tendsto_fst).mul tendsto_snd).const_add c)
  exact (h.small.comp tendsto_fst).prodMk ht

end
end SmalePugh.Proof.Nodes
end
