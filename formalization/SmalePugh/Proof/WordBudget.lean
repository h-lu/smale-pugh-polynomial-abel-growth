module

public import SmalePugh.Proof.WordModels
import Mathlib.Tactic.Linarith

/-!
# Uniform degree and length bounds after changing the initial letters
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Fusion
open SmalePugh.Support.Growth
@[expose] public section


def Budget (J m : ℕ) (a : Family) (u : ℝ) : Prop :=
  Admissible m (a u) ∧ (a u).length ≤ J

variable {J L m p s : ℕ} {u : ℝ} {a b x y : Family} {first : Bool} {f g : ℝ → ℝ}

theorem Budget.mono (h : Budget J m a u) {J' m' : ℕ} (hj : J ≤ J') (hm : m ≤ m') :
    Budget J' m' a u := by
  refine ⟨fun l hl => ?_,h.2.trans hj⟩
  obtain ⟨hp,hq,he⟩ := h.1 l hl
  exact ⟨hp,hq,he.trans hm⟩

theorem Budget.cat (h : Budget J m a u) (k : Budget L m b u) :
    Budget (J+L) m (Fusion.cat a b) u := by
  refine ⟨fun l hl => ?_,?_⟩
  · rcases List.mem_append.mp hl with h'|h'
    · exact h.1 _ h'
    · exact k.1 _ h'
  · rw [Fusion.cat,List.length_append]
    exact Nat.add_le_add h.2 k.2

theorem budget_iff : Represents first J m p f ↔ 0 < p ∧ ∃ a b : Family,
    (∀ᶠ u : ℝ in 𝓝[>] 0, Budget J m a u ∧ Budget J m b u) ∧
      Leading (program first a) (program first b) p f := by
  unfold Represents
  refine and_congr_right fun _ => exists_congr fun a => exists_congr fun b => ?_
  exact and_congr_left fun _ => eventually_congr (Eventually.of_forall fun u =>
    by unfold Budget; tauto)

theorem suffix_budget (h : Budget J m a u) (k : Budget J m b u)
    (l : Budget J m x u) (r : Budget J m y u) (n : ℕ) :
    let w := suffix cat a b n
    Budget (2^(n+1)*J) m (cat x w.1) u ∧ Budget (2^(n+1)*J) m (cat y w.2) u := by
  induction n generalizing x y with
  | zero =>
    rw [show 2^(0+1)*J = J+J by ring]
    exact ⟨l.cat k,r.cat h⟩
  | succ n ih =>
    obtain ⟨l₁,r₁⟩ := ih l r
    obtain ⟨h₁,k₁⟩ := ih h k
    rw [show 2^(n+1+1)*J = 2^(n+1)*J + 2^(n+1)*J by ring]
    have assoc (a b c : Family) : cat (cat a b) c = cat a (cat b c) :=
      funext fun _ => List.append_assoc _ _ _
    rw [suffix]
    exact ⟨by simpa only [assoc] using l₁.cat k₁,by simpa only [assoc] using r₁.cat h₁⟩

theorem rep_larger (h : Represents first J m p f) {J' m' : ℕ} (hj : J ≤ J') (hm : m ≤ m') :
    Represents first J' m' p f := by
  obtain ⟨hp,a,b,he,hl⟩ := budget_iff.mp h
  exact budget_iff.mpr ⟨hp,a,b,he.mono fun _ hw => ⟨hw.1.mono hj hm,hw.2.mono hj hm⟩,hl⟩

theorem rep_sum (h : Represents first J m p f) (k : Represents first L m p g) :
    Represents first (J+L) m p (f+g) := by
  obtain ⟨hp,a,b,he,hl⟩ := budget_iff.mp h
  obtain ⟨_,x,y,ke,kl⟩ := budget_iff.mp k
  refine budget_iff.mpr ⟨hp,cat a x,cat b y,(he.and ke).mono fun _ hw =>
    ⟨hw.1.1.cat hw.2.1,hw.1.2.cat hw.2.2⟩,leading_iff.mpr fun z hz => ?_⟩
  obtain ⟨A,B,ha,hb,hd⟩ := leading_iff.mp hl z hz
  obtain ⟨X,Y,hx,hy,kd⟩ := leading_iff.mp kl z hz
  exact ⟨_,_,models_cat ha hx,models_cat hb hy,hd.concat ha.1 hb.1 hx.1 kd⟩

theorem rep_lie (h : Represents first J m p f) (k : Represents first L m s g) :
    Represents first (2^(s+1)*(J+L)) m (p+s) (lie f g) := by
  obtain ⟨hp,a,b,he,hl⟩ := budget_iff.mp h
  obtain ⟨_,x,y,ke,kl⟩ := budget_iff.mp k
  let w := suffix cat (cat a y) (cat b y) s
  refine budget_iff.mpr ⟨by omega,cat (cat a x) w.1,cat (cat b x) w.2,?_,
    leading_iff.mpr fun z hz => ?_⟩
  · filter_upwards [he,ke] with u hu ku
    exact suffix_budget (hu.1.cat ku.2) (hu.2.cat ku.2) (hu.1.cat ku.1) (hu.2.cat ku.1) s
  obtain ⟨A,B,ha,hb,hd⟩ := leading_iff.mp hl z hz
  obtain ⟨X,Y,hx,hy,kd⟩ := leading_iff.mp kl z hz
  obtain ⟨hw,hw'⟩ := suffix_rel (R := fun a A => Models z (program first a) A)
    (op := cat) (op' := act) models_cat (models_cat ha hy) (models_cat hb hy) s
  exact ⟨_,_,models_cat (models_cat ha hx) hw,models_cat (models_cat hb hx) hw',
    bracket_head ha.1 hb.1 hx.1 hy.1 hd kd⟩

end
end SmalePugh.Proof.Fusion
end
