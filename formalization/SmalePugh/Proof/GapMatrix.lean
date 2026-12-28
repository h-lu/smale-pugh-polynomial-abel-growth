module

public import SmalePugh.Proof.GapRoots
import Mathlib.Tactic.Linarith

/-!
# Independently adjusting the five integrals at fixed nodal values
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Scales
open SmalePugh.Support
@[expose] public section


open Nodes Polynomial Support.Moments Module

abbrev Rows := Stop → ℝ

def gaps (s : Sites) (H : Polynomial ℝ) : Polynomial ℝ →ₗ[ℝ] Rows where
  toFun P i := Nodes.mass H P (stop s i)
  map_add' := by intros; ext; exact mass_add _ _ _ _
  map_smul' a P := by
    funext i
    simp only [smul_eq_C_mul,Pi.smul_apply,RingHom.id_apply,smul_eq_mul]
    exact mass_scale _ _ _ _

namespace Shape
variable {m : ℕ} (b : Shape m)

def block := (gaps b.s (b.H^2)).comp (vecPoly 5)

theorem block_at (x : Vec 5) (i : Stop) :
    b.block x i = Nodes.mass (b.H^2) (poly x) (stop b.s i) := rfl

theorem block_inj : Function.Injective b.block := by
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro x hx
  exact vec_zero (five_roots b.s (pow_ne_zero 2 b.H_ne)
    (fun t _ => by rw [eval_pow]; exact sq_nonneg _) (fun j => congrFun hx j)
    (degree_poly x))

def transform : Vec 5 ≃ₗ[ℝ] Rows :=
  LinearEquiv.ofBijective b.block ⟨b.block_inj,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
      simp [Vec,Rows,Stop,Tag])).mp b.block_inj⟩

def lift (v : Rows) := b.H * poly (b.transform.symm v)

theorem lift_at (v : Rows) (i : Tag) : (b.lift v).eval (b.s.x i) = 0 := by
  rw [lift,eval_mul,b.vanish,zero_mul]

theorem lift_deg (v : Rows) : (b.lift v).natDegree ≤ width m + 4 :=
  natDegree_mul_le_of_le b.degree (degree_poly _)

theorem lift_zero : b.lift 0 = 0 := by simp [lift,poly]

theorem lift_gaps (v : Rows) : gaps b.s b.H (b.lift v) = v := by
  refine Eq.trans ?_ (b.transform.apply_symm_apply v)
  funext i
  change Nodes.mass b.H (b.lift v) (stop b.s i) = b.block (b.transform.symm v) i
  simp only [block_at,lift,Nodes.mass,eval_mul,sq,mul_assoc]

theorem lift_limit {α : Type} {l : Filter α} {v : α → Rows} {w : Rows}
    {t : α → ℝ} {u : ℝ} (hv : Tendsto v l (𝓝 w)) (ht : Tendsto t l (𝓝 u)) :
    Tendsto (fun i => (b.lift (v i)).eval (t i)) l (𝓝 ((b.lift w).eval u)) := by
  simp only [lift,eval_mul]
  exact ((b.H.continuous.tendsto _).comp ht).mul
    (vec_limit ((b.transform.symm.toLinearMap.continuous_of_finiteDimensional.tendsto w).comp hv) ht)

def fill (v : Tag → ℝ) :=
  let Q := interpolate b.s.x v
  Q - b.lift (gaps b.s b.H Q)

theorem fill_at (v : Tag → ℝ) (i : Tag) : (b.fill v).eval (b.s.x i) = v i := by
  rw [fill,eval_sub,b.lift_at,sub_zero,interp_at b.s.inj]

theorem fill_degree (v : Tag → ℝ) : (b.fill v).natDegree ≤ width m + 4 :=
  (natDegree_sub_le _ _).trans
    (max_le ((interp_degree _ _).trans (by simp [Tag,width])) (b.lift_deg _))

theorem fill_gaps (v : Tag → ℝ) : gaps b.s b.H (b.fill v) = 0 := by
  rw [fill,map_sub,b.lift_gaps,sub_self]

end Shape

end
end SmalePugh.Proof.Scales
end
