module

public import SmalePugh.Proof.TurnLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Bracketing both outgoing heights on a compact range
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Compress
open Support Support.Flow Support.Lens Support.Compression Support.Planar
@[expose] public section

namespace Turn

def dir (o : Bool) : ℝ := if o then 1 else -1
def tilt (o : Bool) (σ τ : ℝ) := pole o*σ*τ
def goal (o : Bool) (σ τ h : ℝ) := (if o then factor σ τ else 1)*h
def margin (ε z : ℝ) := min (ε/2) (z/2)
def start (o : Bool) (e h : ℝ) := root (!o) (e*h)
def near (o : Bool) (e ε z : ℝ) := root o (e*(z+margin ε z))
def far (o : Bool) (e ε z : ℝ) := root o (e*(z-margin ε z))

variable {o : Bool} {σ τ ε z e C h l : ℝ}

theorem dir_sign (o : Bool) : dir o ∈ signs := by cases o <;> simp [dir,signs]

theorem goal_pos (o : Bool) (σ τ : ℝ) (hh : 0 < h) : 0 < goal o σ τ h := by
  unfold goal factor
  split <;> positivity

theorem goal_lift (o : Bool) (σ τ : ℝ) (hh : 0 < h) :
    lift o (tilt o σ τ) (goal o σ τ h) = lift (!o) (tilt o σ τ) h := by
  cases o
  · simp [lift,tilt,pole,goal]
  simp only [lift,tilt,pole,goal,ite_true,Bool.not_true,Bool.false_eq_true,ite_false,
    factor,Real.log_mul (Real.exp_pos _).ne' hh.ne',Real.log_exp]
  ring

theorem margin_pos (hε : 0 < ε) (hz : 0 < z) : 0 < margin ε z :=
  lt_min (half_pos hε) (half_pos hz)

theorem margin_lt (hε : 0 < ε) (z : ℝ) : margin ε z < ε :=
  (min_le_left _ _).trans_lt (half_lt_self hε)

theorem low_pos (ε : ℝ) (hz : 0 < z) : 0 < z-margin ε z :=
  sub_pos.mpr ((min_le_right _ _).trans_lt (half_lt_self hz))

structure Trials (o : Bool) (l C e ε h z : ℝ) : Prop where
  epos : 0 < e
  hpos : 0 < h
  zpos : 0 < z
  eps : 0 < ε
  input : Good (!o) (e*h)
  early : Good o (e*(z+margin ε z))
  late : Good o (e*(z-margin ε z))
  lower : pot (drift l e) (-dir o*C*e) (start o e h) <
    pot (drift l e) (-dir o*C*e) (near o e ε z)
  upper : pot (drift l e) (dir o*C*e) (far o e ε z) <
    pot (drift l e) (dir o*C*e) (start o e h)

theorem trials {ι : Type} {f : Filter ι} {E H : ι → ℝ}
    (o : Bool) (σ τ C : ℝ) (hε : 0 < ε)
    (he : Tendsto E f (𝓝[>] 0)) (hh : Tendsto H f (𝓝 h)) (hp : 0 < h) :
    ∀ᶠ i in f, Trials o (tilt o σ τ) C (E i) ε (H i) (goal o σ τ (H i)) := by
  let l := tilt o σ τ
  let z := goal o σ τ h
  have hz : 0 < z := goal_pos o σ τ hp
  have hz' : Tendsto (fun i => goal o σ τ (H i)) f (𝓝 z) := hh.const_mul _
  have hm : Tendsto (fun i => margin ε (goal o σ τ (H i))) f (𝓝 (margin ε z)) :=
    tendsto_const_nhds.min (hz'.div_const 2)
  have hd := margin_pos hε hz
  have ha := add_pos hz hd
  have hb := low_pos ε hz
  have ha' : lift (!o) l h < lift o l (z+margin ε z) := by
    rw [show lift (!o) l h = lift o l z from (goal_lift o σ τ hp).symm]
    exact add_lt_add_left (Real.log_lt_log hz (lt_add_of_pos_right z hd)) _
  have hb' : lift o l (z-margin ε z) < lift (!o) l h := by
    rw [show lift (!o) l h = lift o l z from (goal_lift o σ τ hp).symm]
    exact add_lt_add_left (Real.log_lt_log hb (sub_lt_self z hd)) _
  have h₁ := Tendsto.eventually_lt (level_limit (!o) l (-dir o*C) he hh hp)
    (level_limit o l (-dir o*C) he (hz'.add hm) ha) ha'
  have h₂ := Tendsto.eventually_lt (level_limit o l (dir o*C) he (hz'.sub hm) hb)
    (level_limit (!o) l (dir o*C) he hh hp) hb'
  filter_upwards [root_data (!o) he hh hp,root_data o he (hz'.add hm) ha,
    root_data o he (hz'.sub hm) hb,h₁,h₂] with i hi hpos hneg h₁ h₂
  exact ⟨hi.1,hi.2.1,goal_pos o σ τ hi.2.1,hε,hi.2.2,hpos.2.2,hneg.2.2,
    (sub_lt_sub_iff_right _).mp h₁,(sub_lt_sub_iff_right _).mp h₂⟩

theorem mild_event (l C : ℝ) : ∀ᶠ e in 𝓝[>] (0:ℝ), Mild (drift l e) (C*e) := by
  have ht : Tendsto (fun e : ℝ => C*e) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi 0) (tendsto_id (x := 𝓝 (0:ℝ)))).const_mul C
  exact ((drift_zero l).abs.eventually (gt_mem_nhds (by norm_num))).and
    (ht.abs.eventually (gt_mem_nhds (by norm_num)))

end Turn

end
end SmalePugh.Proof.Compress
end
