module

public import SmalePugh.Proof.DriverBoundary
public import SmalePugh.Proof.Tracking

/-!
# Regularity of the actual (positive e) equations
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Lens.Frame
open Support Support.Flow
@[expose] public section

variable (A : Frame) {x : Plane} {q κ s c : ℝ}

theorem aux_smooth (hz : x.2 ≠ 0) (q : ℝ) (hκ : 1-κ*A.M ≠ 0) :
    ContDiffAt ℝ 1 (fun u : Plane × ℝ × ℝ => A.numerator u.1 u.2.1 u.2.2) (x,q,κ) ∧
    ContDiffAt ℝ 1 (fun u : Plane × ℝ × ℝ => A.denominator u.1 u.2.1 u.2.2) (x,q,κ) := by
  have hp : ContDiffAt ℝ 1 (fun u : Plane × ℝ × ℝ => u.1.2^A.α) (x,q,κ) :=
    (contDiffAt_snd.comp _ contDiffAt_fst).rpow_const_of_ne hz
  have hv : ContDiffAt ℝ 1 (fun u : Plane × ℝ × ℝ => A.invV u.1 u.2.2) (x,q,κ) := by
    unfold invV
    split
    · exact (contDiffAt_snd.comp _ contDiffAt_snd).mul hp
    · exact (contDiffAt_snd.comp _ contDiffAt_snd).div
        (contDiffAt_const.sub ((contDiffAt_snd.comp _ contDiffAt_snd).mul contDiffAt_const)) hκ
  have hm (p : Polynomial ℝ) : ContDiffAt ℝ 1
      (fun u : Plane × ℝ × ℝ => p.eval u.1.1) (x,q,κ) :=
    ((analytic_poly p _).comp (analyticAt_fst.comp analyticAt_fst)).contDiffAt
  unfold numerator denominator R S D₀ reduced Support.Lens.dk Support.Lens.w Support.Lens.k
  split <;> constructor <;> fun_prop

def core (z : ℝ × ℝ × ℝ) :=
  radius A.α z.1 z.2.1 ^ 2 *
    A.numerator (point A.α z.1 z.2.1) (A.ratio z.1 z.2.1) z.2.2 /
      A.den z.1 z.2.1 z.2.2

theorem core_smooth (h : A.safe s c κ) : ContDiffAt ℝ 1 A.core (s,c,κ) := by
  obtain ⟨hc,hκ,hD⟩ := h
  have hi := point_inside A.positive s hc
  let P := fun z : ℝ × ℝ × ℝ => (z.1,z.2.1)
  have hp : ContDiffAt ℝ 1 P (s,c,κ) := by unfold P; fun_prop
  have hx := (point_smooth A.positive s hc).comp (s,c,κ) (f := P) hp
  have hr := (radius_smooth A.positive s hc).comp (s,c,κ) (f := P) hp
  have hq : ContDiffAt ℝ 1 (fun z : ℝ × ℝ × ℝ => A.ratio z.1 z.2.1) (s,c,κ) := by
    have hk : ContDiff ℝ 1 Support.Lens.k := by unfold Support.Lens.k; fun_prop
    exact (contDiffAt_snd.comp _ hx).div (hk.contDiffAt.comp _ (contDiffAt_fst.comp _ hx)) hi.kpos.ne'
  let Z := fun z : ℝ × ℝ × ℝ => (point A.α z.1 z.2.1,A.ratio z.1 z.2.1,z.2.2)
  have hZ : ContDiffAt ℝ 1 Z (s,c,κ) :=
    hx.prodMk (hq.prodMk (contDiffAt_snd.comp _ contDiffAt_snd))
  obtain ⟨hn,hd⟩ := A.aux_smooth hi.2.1.ne' (A.ratio s c) hκ
  exact ((hr.pow 2).mul (hn.comp (s,c,κ) (f := Z) hZ)).div
    (hd.comp (s,c,κ) (f := Z) hZ) hD.ne'

def motion (b e s y : ℝ) := A.drive s (b+e*y) (e/(b+e*y))
def valid (b e s y : ℝ) := A.safe s (b+e*y) (e/(b+e*y))

theorem motion_regular {C : Set (ℝ × ℝ)} (hC : IsCompact C)
    {b e : ℝ} (h : ∀ z ∈ C, A.valid b e z.1 z.2) :
    Scalar.RegularOn (A.motion b e) C := by
  let g := fun s y => A.core (s,b+e*y,e/(b+e*y))
  have heq : A.motion b e = fun s y => sweep A.α s * g s y := by
    ext
    simp only [motion,drive,g,core]
    ring
  rw [heq]
  apply Scalar.RegularOn.weight _ hC (sweep_cont _)
  apply Scalar.regular_c1 hC
  intro z hz
  let P := fun w : ℝ × ℝ => (w.1,b+e*w.2,e/(b+e*w.2))
  have hn : b+e*z.2 ≠ 0 := (h z hz).1.1.ne'
  have hp : ContDiffAt ℝ 1 P z := by unfold P; fun_prop (disch := exact hn)
  exact (A.core_smooth (h z hz)).comp z (f := P) hp

end
end SmalePugh.Proof.Lens.Frame
end
