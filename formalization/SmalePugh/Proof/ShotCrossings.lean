module

public import SmalePugh.Proof.ShotBounds
import Mathlib.Tactic.Linarith

/-!
# Counting distinct hyperbolic matches from finitely many sign changes
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Generic
open SmalePugh.Support SmalePugh.Support.Growth
@[expose] public section


variable {p : Pair} {k : Cut} {S : Strip} {x y : ℝ} {n : ℕ} {u : ℕ → ℝ}

theorem Fits.cross (h : Fits p k S x) (h' : Fits p k S y) (hs : gap p k x * gap p k y < 0) :
    ∃ z ∈ uIoo x y, Fits p k S z ∧ gap p k z = 0 := by
  have hc : ContinuousOn (gap p k) (uIcc x y) :=
    fun _ hz => (h.between h' hz).cont.continuousWithinAt
  have hz : (0:ℝ) ∈ uIcc (gap p k x) (gap p k y) := by
    rcases mul_neg_iff.mp hs with ⟨ha,hb⟩|⟨ha,hb⟩
    · exact mem_uIcc_of_ge hb.le ha.le
    · exact mem_uIcc_of_le ha.le hb.le
  obtain ⟨z,hz,he⟩ := intermediate_value_uIcc hc hz
  refine ⟨z,?_,h.between h' hz,he⟩
  have hn : z ≠ x := by rintro rfl; simp [he] at hs
  have hm : z ≠ y := by rintro rfl; simp [he] at hs
  rcases mem_uIcc.mp hz with ⟨hl,hr⟩|⟨hl,hr⟩
  · exact mem_uIoo_of_lt (hl.lt_of_ne hn.symm) (hr.lt_of_ne hm)
  exact mem_uIoo_of_gt (hl.lt_of_ne hm.symm) (hr.lt_of_ne hn)

def Ordered (n : ℕ) (u : ℕ → ℝ) :=
  StrictMonoOn u (Iic n) ∨ StrictAntiOn u (Iic n)

theorem Ordered.injective (h : Ordered n u) {z : Fin n → ℝ}
    (hz : ∀ i : Fin n, z i ∈ uIoo (u i.val) (u (i.val+1))) :
    Function.Injective z := by
  rcases h with h|h
  · have he (i : Fin n) : z i ∈ Ioo (u i.val) (u (i.val+1)) := by
      rw [← uIoo_of_lt (h i.isLt.le i.isLt (Nat.lt_succ_self i.val))]; exact hz i
    refine StrictMono.injective (fun i j hij => ?_)
    exact (he i).2.trans_le ((h.monotoneOn i.isLt j.isLt.le (show i.val+1 ≤ j.val from hij)).trans
      (he j).1.le)
  have he (i : Fin n) : z i ∈ Ioo (u (i.val+1)) (u i.val) := by
    rw [← uIoo_of_gt (h i.isLt.le i.isLt (Nat.lt_succ_self i.val))]; exact hz i
  refine StrictAnti.injective (fun i j hij => ?_)
  exact (he j).2.trans_le ((h.antitoneOn i.isLt j.isLt.le (show i.val+1 ≤ j.val from hij)).trans
    (he i).1.le)

structure Brackets (p : Pair) (k : Cut) (S : Strip) (n : ℕ) (u : ℕ → ℝ) : Prop where
  order : Ordered n u
  fits : ∀ j ≤ n, Fits p k S (u j)
  sign : ∀ j < n, gap p k (u j) * gap p k (u (j+1)) < 0

def Simple (p : Pair) (S : Strip) :=
  ∀ x ∈ S.C, x ∈ closed p 0 → Hyperbolic p 0 x

theorem Brackets.count (h : Brackets p k S n u) (hs : Simple p S) :
    (n:ℕ∞) ≤ (hits p S).encard := by
  choose z hz hf hg using fun j : Fin n =>
    (h.fits j.val j.isLt.le).cross (h.fits (j.val+1) j.isLt) (h.sign _ j.isLt)
  refine (le_encard_iff_exists_fin_injective _ _).mpr ⟨fun j => input p k (z j),?_,?_⟩
  · intro j
    obtain ⟨hc,hd⟩ := (hf j).matching (hg j)
    exact ⟨(hf j).entry,hs _ (hf j).entry hc,hd⟩
  intro i j he
  apply h.order.injective hz
  rcases lt_trichotomy (z i) (z j) with h|h|h
  · exact ((hf i).strict (hf j) h true 0).ne he |>.elim
  · exact h
  · exact ((hf j).strict (hf i) h true 0).ne he.symm |>.elim

def Pattern (p : Pair) (S : Strip) (n : ℕ) := ∃ k u, Brackets p k S n u

theorem Pattern.count (h : Pattern p S n) (hs : Simple p S) : (n:ℕ∞) ≤ (hits p S).encard :=
  let ⟨_,_,hb⟩ := h
  hb.count hs

theorem Pattern.near {q : ℝ → Pair} {s : ℝ} (h : Pattern (q s) S n) (hq : Family q) :
    ∀ᶠ v in 𝓝 s, Pattern (q v) S n := by
  obtain ⟨k,u,h⟩ := h
  have hf : ∀ᶠ v in 𝓝 s, ∀ j ≤ n, Fits (q v) k S (u j) :=
    (finite_Iic n).eventually_all.mpr fun j hj => (h.fits j hj).near hq
  have hg : ∀ᶠ v in 𝓝 s, ∀ j < n, gap (q v) k (u j) * gap (q v) k (u (j+1)) < 0 := by
    apply (finite_Iio n).eventually_all.mpr
    intro j hj
    have hj' : j < n := hj
    exact (((h.fits j hj'.le).gap_cont hq).mul
      ((h.fits (j+1) hj').gap_cont hq)).eventually (gt_mem_nhds (h.sign j hj'))
  exact (hf.and hg).mono fun _ h' => ⟨k,u,h.order,h'.1,h'.2⟩

end
end SmalePugh.Proof.Generic
end
