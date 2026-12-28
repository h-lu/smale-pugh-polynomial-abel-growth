module

public import SmalePugh.Proof.LegRealization

/-!
# Coefficients chosen before the two subsequent limits

Only the restrictions to the graph have a joint continuous extension
at η = 0. The coefficients of the bivariate polynomials need not do so.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Compress
open Support Support.Flow Support.Lens Support.Compression Support.Planar
@[expose] public section

variable {m n d : ℕ} {p : Pair} {f : ℝ → ℝ}

structure Realization (m n : ℕ) (f : ℝ → ℝ) where
  poly : ℝ → BiPoly
  extn : Plane → ℝ
  smooth : ContDiff ℝ 1 extn
  limit : ∀ t, extn (0,t) = f t
  degree : ∀ η, 0 < η → (poly η).totalDegree ≤ n
  eqn : ∀ η, 0 < η → ∀ t, val (poly η) t (graph m η t) = extn (η,t)

theorem Realization.close (P : Realization m n f) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ η in 𝓝[>] (0:ℝ), CloseC1 (Icc 0 1) ε
      (fun t => val (P.poly η) t (graph m η t)) f := by
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds (uniform_C1 P.smooth P.limit hε),
    self_mem_nhdsWithin] with η hη hp
  simpa only [P.eqn _ hp] using hη

theorem realize_extension {U : Plane → ℝ} (hu : ContDiff ℝ 1 U)
    (he : ∀ t, U (0,t) = f t)
    (hv : ∀ η : ℝ, 0 < η → ∃ G, Represented G n ∧ ∀ t, G (t,graph m η t) = U (η,t)) :
    ∃ P : Realization m n f, P.extn = U := by
  have h (η : ℝ) : ∃ Q : BiPoly, 0 < η →
      Q.totalDegree ≤ n ∧ ∀ t, val Q t (graph m η t) = U (η,t) := by
    by_cases hη : 0 < η
    · obtain ⟨G,⟨Q,hQ,hG⟩,h'⟩ := hv η hη
      exact ⟨Q,fun _ => ⟨hQ,fun t => (hG (t,graph m η t)).trans (h' t)⟩⟩
    exact ⟨0,fun h => (hη h).elim⟩
  choose Q hQ using h
  exact ⟨⟨Q,U,hu,he,fun η h => (hQ η h).1,fun η h => (hQ η h).2⟩,rfl⟩

theorem Approx.realize (h : Approx m n f) : Nonempty (Realization m n f) := by
  obtain ⟨_,h,h',h''⟩ := h
  obtain ⟨P,_⟩ := realize_extension h h' h''
  exact ⟨P⟩

theorem Approx.realize_corrected (h : Approx m n f) (hn : 1 ≤ n)
    (h₀ : f 0 = 0) (h₁ : f 1 = 0) :
    ∃ P : Realization m n f, ∀ η, P.extn (η,0) = 0 ∧ P.extn (η,1) = 0 := by
  obtain ⟨H,hc,he,hg⟩ := h
  let U (z : Plane) := H z - H (z.1,0) - (H (z.1,1)-H (z.1,0))*z.2
  have hu : ContDiff ℝ 1 U := by unfold U; fun_prop
  have hlim : ∀ t, U (0,t) = f t := by simp [U,he,h₀,h₁]
  have hv (η : ℝ) (hη : 0 < η) : ∃ G, Represented G n ∧
      ∀ t, G (t,graph m η t) = U (η,t) := by
    obtain ⟨G,hG,hg'⟩ := hg η hη
    exact ⟨_,((hG.sub (Represented.const (H (η,0)))).sub
       ((Represented.const (H (η,1)-H (η,0))).mul Represented.first)).mono (by omega),
       fun t => by simp only [U,hg']⟩
  obtain ⟨P,hP⟩ := realize_extension hu hlim hv
  exact ⟨P,fun η => by simp [hP,U]⟩

structure Family (m n : ℕ) (p : Pair) where
  Q : Realization m n (q p)
  A : Realization m n (fun t => p.1.eval t - meanB p*q p t)
  fixed : ∀ η, Q.extn (η,0) = 0 ∧ Q.extn (η,1) = 0

theorem family_exists (hp : DegreeLE p d) (hm : 1 ≤ m) (hmn : m ≤ n)
    (hd : d+2 ≤ capacity n m) : Nonempty (Family m n p) := by
  have hq := Approx.primitive hmn hd p hp
  have ha := (Approx.poly hmn hd hp.1).sub (hq.scale (meanB p))
  obtain ⟨Q,hQ⟩ := hq.realize_corrected (hm.trans hmn) (q_zero p) (q_one p)
  exact ⟨Q,ha.realize.some,hQ⟩

namespace Family
variable (P : Family m n p)

def design (τ η : ℝ) : Design := ⟨meanB p,τ,m,η,P.Q.poly η,P.A.poly η⟩

theorem fits {η : ℝ} (hη : 0 < η) : Fits m n η (P.Q.poly η) (P.A.poly η) := by
  refine ⟨⟨P.Q.degree η hη,P.A.degree η hη⟩,?_⟩
  rw [P.Q.eqn _ hη,P.Q.eqn _ hη]
  exact P.fixed η

theorem approx {ε : ℝ} (hε : 0 < ε) : ∀ᶠ η in 𝓝[>] (0:ℝ),
    Approximates p m η ε (P.Q.poly η) (P.A.poly η) :=
  (P.Q.close hε).and (P.A.close hε)

end Family
end
end SmalePugh.Proof.Compress
end
