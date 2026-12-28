module

public import SmalePugh.Proof.FreeDensity
public import SmalePugh.Proof.GraphJet

/-!
# Simultaneous polynomial changes of all free coefficients
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
namespace SmalePugh.Proof.Lens
open Support Support.Lens Support.Flow
@[expose] public section

variable {α b : ℝ} {r : ℕ} {a : Fin (r-1) → ℝ} {c d : Coefficients}

theorem chord_int (R S : BiPoly) (hα : 0 < α) (hb : b ∈ Ioo 0 (peak α)) :
    IntervalIntegrable (fun z =>
      ∫ t in left α b z..right α b z, density α R S t z)
        volume (bottom α b) (top α b) := by
  let p := (Horizontal.exists_horizontal α S).some
  have he : EqOn (fun z => p.form R (right α b z,z)-p.form R (left α b z,z))
      (fun z => ∫ t in left α b z..right α b z, density α R S t z)
      (uIcc (bottom α b) (top α b)) :=
    fun _ hz => (p.form_integral R _ _ (bottom_pos hα hb hz)).symm
  apply ContinuousOn.intervalIntegrable
  apply ContinuousOn.congr _ he.symm
  intro z hz
  have hp := bottom_pos hα hb hz
  exact (((p.form_cont R (x := (right α b z,z)) hp).comp (f := fun y => (right α b y,y))
    ((right_cont α b hp).prodMk continuousAt_id)).sub
    ((p.form_cont R (x := (left α b z,z)) hp).comp (f := fun y => (left α b y,y))
      ((left_cont α b hp).prodMk continuousAt_id))).continuousWithinAt

theorem vary_oval (h : Vary (r := r) a c d) (hα : 0 < α) (hb : b ∈ Ioo 0 (peak α)) :
    oval d α b = oval c α b - ∑ i, a i * areaTransform α (direction α (i.val+1)) b := by
  have hs (i : Fin (r-1)) := (slice_int hα hb (direction α (i.val+1))).const_mul (a i)
  rw [oval_eq _ hα hb,oval_eq _ hα hb]
  simp only [area_eq hα hb,← intervalIntegral.integral_const_mul]
  rw [← intervalIntegral.integral_finsetSum
    (f := fun i z => a i * slice α b (direction α (i.val+1)) z) (fun i _ => hs i)]
  have hi := IntervalIntegrable.sum (s := Finset.univ) (fun i _ => hs i)
  rw [show (∑ i, fun x => a i*slice α b (direction α (i.val+1)) x) =
    (fun z => ∑ i, a i*slice α b (direction α (i.val+1)) z) by ext; simp] at hi
  unfold chords
  rw [show ∀ x y : ℝ, -x-y = -(x+y) from fun x y => by ring]
  congr 1
  rw [← intervalIntegral.integral_add (chord_int c.R₀ c.S₀ hα hb)
    (g := fun z => ∑ i, a i * slice α b (direction α (i.val+1)) z) hi]
  exact intervalIntegral.integral_congr fun _ hz => vary_slice h α b (bottom_pos hα hb hz)

theorem vary_data {p : Pair} {pos : Bool} (hd : Data p pos r c)
    (a : Fin (r-1) → ℝ) : ∃ d, Data p pos r d ∧ Vary (r := r) a c d := by
  have hR : Represented (fun z => ∑ i, a i*z.1*z.2^(i.val+1)) r := by
    apply Compress.represented_sum
    intro i _
    exact ((((Represented.const (a i)).mul Represented.first).mul
      (Represented.second.pow (i.val+1)))).mono (by omega)
  have hS : Represented (fun z => ∑ i, a i*(2*z.2-z.1)*z.2^i.val) (r-1) := by
    apply Compress.represented_sum
    intro i _
    exact (((Represented.const (a i)).mul (((Represented.const 2).mul
      Represented.second).sub Represented.first)).mul
      (Represented.second.pow i.val)).mono (by omega)
  obtain ⟨R,hr,hR⟩ := ((represented_val hd.1.1).add hR).mono (max_le le_rfl le_rfl)
  obtain ⟨S,hs,hS⟩ := ((represented_val hd.1.2.1).add hS).mono (max_le le_rfl le_rfl)
  let d := Coefficients.mk R S c.R₁ c.S₁
  have hv : Vary (r := r) a c d := ⟨rfl,rfl,fun t z => ⟨hR (t,z),hS (t,z)⟩⟩
  refine ⟨d,⟨⟨hr,hs,fun t => ?_⟩,hd.2⟩,hv⟩
  rw [(hv.2.2 t _).1,(hv.2.2 t _).2,mul_add,mul_add,← hd.1.2.2 t,Finset.mul_sum,Finset.mul_sum]
  have he : (∑ i, dk t*(a i*t*k t^(i.val+1))) = ∑ i, k t*(a i*(2*k t-t)*k t^i.val) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pow_succ]
    unfold dk k
    ring
  rw [he]
  ring

end
end SmalePugh.Proof.Lens
end
