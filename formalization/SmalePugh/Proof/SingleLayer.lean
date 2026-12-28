module

public import SmalePugh.Proof.ScaledRates
import Mathlib.Tactic.Linarith

/-!
# An oriented copy of one whole-line profile
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.Kinetics
open SmalePugh.Support SmalePugh.Support.Growth
@[expose] public section


open Real Scalar Polynomial

variable {ι : Type} {l : Filter ι} {δ : ι → ℝ} {c t d : ℝ} {A H : ι → ℝ → ℝ}
  {Q : Polynomial ℝ}

def tilt (Q : Polynomial ℝ) (d : ℝ) := Q.comp (C d * X)

@[simp] theorem eval_tilt (Q : Polynomial ℝ) (d v : ℝ) :
    (tilt Q d).eval v = Q.eval (d*v) := by simp [tilt,eval_comp]

theorem tilt_degree (Q : Polynomial ℝ) (hd : d ≠ 0) :
    (tilt Q d).natDegree = Q.natDegree := by
  simp [tilt,natDegree_comp,natDegree_C_mul hd]

theorem tilt_profile (hp : Profile Q) (hd : d ≠ 0) : Profile (tilt Q d) := by
  unfold Profile
  rw [tilt_degree _ hd]
  exact ⟨hp.1,hp.2.1,fun t => by rw [eval_tilt]; exact hp.2.2 _⟩

def fast (δ : ι → ℝ) (d : ℝ) (i : ι) (_ : ℝ) := d/δ i
def narrow (δ : ι → ℝ) (c : ℝ) (Q : Polynomial ℝ) (i : ι) (t : ℝ) :=
  Q.eval (zoom c (δ i) t)

theorem narrow_tail (hd : Tendsto δ l (𝓝[>] 0)) (hp : Profile Q) (hne : d ≠ 0) (c : ℝ) :
    TailBound l δ c (fast δ d) (narrow δ c Q) := by
  obtain ⟨a,T,ha,_,he⟩ := profile_tail hp
  refine ⟨|d|/a,T,by positivity,?_⟩
  filter_upwards [tendsto_fst.eventually (hd.eventually self_mem_nhdsWithin)] with z hz ht
  have hz' : 0 < δ z.1 := hz
  refine ⟨hp.2.2 _,?_⟩
  rw [fast,mul_div_cancel₀ _ hz'.ne',div_mul_eq_mul_div,le_div_iff₀ ha,mul_assoc,mul_comm _ a]
  exact mul_le_mul_of_nonneg_left (he _ ht) (abs_nonneg _)

theorem narrow_quiet (hd : Tendsto δ l (𝓝[>] 0)) (hp : Profile Q) (d : ℝ) (hn : t ≠ c) :
    Quiet l t (fast δ d) (narrow δ c Q) := by
  obtain ⟨a,T,ha,_,he⟩ := profile_tail hp
  have hl : Tendsto (fun z : ι × ℝ => δ z.1) (l ×ˢ 𝓝 t) (𝓝 0) :=
    (tendsto_nhdsWithin_iff.mp hd).1.comp tendsto_fst
  have hr : Tendsto (fun z : ι × ℝ => z.2-c) (l ×ˢ 𝓝 t) (𝓝 (t-c)) :=
    tendsto_snd.sub_const _
  intro ε hε
  have ht := sub_ne_zero.mpr hn
  filter_upwards [tendsto_fst.eventually (hd.eventually self_mem_nhdsWithin),
    (hl.const_mul T).eventually_lt hr.abs (by rw [mul_zero]; exact abs_pos.mpr ht),
    (hl.const_mul |d|).eventually_lt ((hr.pow 2).const_mul (ε*a))
      (by rw [mul_zero]; positivity)] with z hz hz' hw
  have hz₀ : 0 < δ z.1 := hz
  have hk : T ≤ |zoom c (δ z.1) z.2| := by
    rw [zoom,abs_div,abs_of_pos hz₀,le_div_iff₀ hz₀]
    exact hz'.le
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left (he _ hk) hε.le)
  rw [fast,abs_div,abs_of_pos hz₀,zoom]
  field_simp
  linarith

theorem active_thin (hd : Tendsto δ l (𝓝[>] 0)) (hp : Profile Q) (hne : d ≠ 0)
    (ht : TailBound l δ c A H) (ha : LocalLimit l (peak δ c A) (fun _ => d))
    (hh : LocalLimit l (closeUp δ c H) Q.eval) (first : Bool) (r s : ℝ) :
    ∃ U ∈ 𝓝 c, Thin l U (Icc r s) (fun i t x => fieldAt first A H i t x -
      fieldAt first (fast δ d) (narrow δ c Q) i t x) := by
  apply ((ht.tails first r s).sub ((narrow_tail hd hp hne c).tails first r s)).thin hd
  intro R ε hε
  filter_upwards [local_rate (first := first) hp hh ha r s R hε,
    hd.eventually self_mem_nhdsWithin] with i hi hi' v hv x hx
  have hi₀ : 0 < δ i := hi'
  rw [focus,mul_sub,fieldAt,fieldAt,rate,rate,fast,narrow,zoom_read _ _ hi₀.ne',
    ← mul_assoc,← mul_assoc (δ i) (d/δ i),mul_div_cancel₀ _ hi₀.ne']
  exact hi v hv x hx

end
end SmalePugh.Proof.Kinetics
end
