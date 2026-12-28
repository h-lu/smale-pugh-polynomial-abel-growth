module

public import SmalePugh.Proof.LegLimit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Coordinates on the open strip for the compressed polynomial field
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Compress
open Support Support.Flow Support.Lens Support.Compression Support.Planar
@[expose] public section

structure Design where
  μ : ℝ
  τ : ℝ
  m : ℕ
  η : ℝ
  Q : BiPoly
  A : BiPoly

namespace Design

variable (D : Design) {t u s e δ σ : ℝ} {f g : BiPoly}

def realizes (e δ : ℝ) (f g : BiPoly) :=
  Cleared f g D.μ D.τ D.m D.η e δ D.Q D.A
def G (t : ℝ) := graph D.m D.η t
def L (t : ℝ) := chord D.m D.η t
def T (t : ℝ) := 1 + D.η*t
def J (t : ℝ) := k t*D.T t
def theta (e : ℝ) := D.τ*D.L 1/Real.log (1/e)
def place (t u : ℝ) : Plane := (t,D.G t*u)
def V (e t u : ℝ) := D.G t*(u-1)/e
def B (e t u : ℝ) := clearedG (D.theta e) t (D.G t*u) (D.L t)
def C (t u : ℝ) := clearedF (D.G t*u) (D.L t)
def W (t u : ℝ) := -D.μ*(D.G t*u)*(2*D.L t-D.G t*u)
def X (e t u : ℝ) := D.B e t u*D.V e t u - Lens.ev D.Q (D.place t u)
def Y (e t u : ℝ) := D.W t u*D.V e t u - Lens.ev D.A (D.place t u)
def U (e δ t u : ℝ) :=
  (-δ*dk t/k t*D.C t u*D.V e t u + e*D.Y e t u)/D.G t

theorem G_pos (hη : 0 < D.η) (ht : 0 ≤ t) : 0 < D.G t := graph_pos _ hη ht
theorem L_pos (hη : 0 < D.η) (ht : 0 ≤ t) : 0 < D.L t := chord_pos _ hη ht
theorem T_pos (hη : 0 < D.η) (ht : 0 ≤ t) : 0 < D.T t := linear_pos hη ht
theorem J_pos (hη : 0 < D.η) (ht : t ∈ Ioo (0:ℝ) 1) : 0 < D.J t :=
  mul_pos (Lens.k_pos ht) (D.T_pos hη ht.1.le)

@[fun_prop] theorem G_C1 : ContDiff ℝ 1 D.G := by unfold G graph; fun_prop
@[fun_prop] theorem L_C1 : ContDiff ℝ 1 D.L := by unfold L chord; fun_prop
@[fun_prop] theorem G_cont : Continuous D.G := D.G_C1.continuous
@[fun_prop] theorem L_cont : Continuous D.L := D.L_C1.continuous
@[fun_prop] theorem J_cont : Continuous D.J := by unfold J T k; fun_prop
@[fun_prop] theorem place_cont : Continuous (Function.uncurry D.place) :=
  continuous_fst.prodMk ((D.G_cont.comp continuous_fst).mul continuous_snd)

theorem ratio (hg : D.G t ≠ 0) (u : ℝ) :
    (D.place t u).2 / graph D.m D.η (D.place t u).1 = u :=
  mul_div_cancel_left₀ u hg

theorem place_H (hg : D.G t ≠ 0) (u e : ℝ) :
    H D.m D.η e (D.place t u) = F u / e := by rw [H,D.ratio hg]

theorem G_deriv (ht : D.T t ≠ 0) :
    HasDerivAt D.G ((D.m:ℝ)*D.η/D.T t*D.G t) t := by
  convert (((hasDerivAt_id' t).const_mul D.η).const_add 1).pow D.m using 1
  · rfl
  unfold G graph
  unfold T at *
  cases D.m with
  | zero => simp
  | succ n =>
    rw [Nat.add_sub_cancel,pow_succ]
    field_simp

theorem field_strip (hη : 0 < D.η) (hf : D.realizes e δ f g)
    (ht : t ∈ Ioo (0:ℝ) 1) (u : ℝ) :
    field f g (D.place t u) = D.J t •
      (D.X e t u, (D.m:ℝ)*D.η/D.T t*(D.G t*u)*D.X e t u+D.G t*D.U e δ t u) := by
  have hg := (D.G_pos hη ht.1.le).ne'
  have hl := (D.L_pos hη ht.1.le).ne'
  rw [place,hf t ht,U,mul_div_cancel₀ _ hg]
  change D.J t • slow _ _ _ _ _ _ _ _ _ = _
  congr 1
  have hv : (D.G t*u-D.G t)/e = D.V e t u := by rw [V,mul_sub,mul_one]
  simp only [slow,← G.eq_def,← L.eq_def,hv,scaledG hl]
  rw [mul_assoc (δ*dk t/k t) (D.L t^3),scaledF hl,mul_assoc e (D.L t^2),scaledW hl,
    neg_mul,neg_div,neg_mul,neg_mul,← add_assoc,← sub_eq_add_neg]
  rfl

theorem field_first (hη : 0 < D.η) (hf : D.realizes e δ f g)
    (ht : t ∈ Ioo (0:ℝ) 1) (u : ℝ) :
    (field f g (D.place t u)).1 = D.J t*D.X e t u := by
  rw [D.field_strip hη hf ht]; rfl

theorem velocity {a b w : ℝ → ℝ} {K : Set ℝ}
    (hη : 0 < D.η) (hf : D.realizes e δ f g)
    (ht : a s ∈ Ioo (0:ℝ) 1)
    (ha : HasDerivWithinAt a (w s*σ*D.J (a s)*D.X e (a s) (b s)) K s)
    (hb : HasDerivWithinAt b (w s*σ*D.J (a s)*D.U e δ (a s) (b s)) K s) :
    HasDerivWithinAt (fun s => D.place (a s) (b s))
      (w s • σ • field f g (D.place (a s) (b s))) K s := by
  have hg := (D.G_deriv (D.T_pos hη ht.1.le).ne').comp_hasDerivWithinAt s ha
  rw [D.field_strip hη hf ht]
  convert ha.prodMk (hg.mul hb) using 1
  · rfl
  simp only [Prod.smul_mk,smul_eq_mul,Function.comp_apply]
  congr 1 <;> ring

end Design
end
end SmalePugh.Proof.Compress
end
