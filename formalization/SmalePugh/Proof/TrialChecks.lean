module

public import SmalePugh.Proof.TrialData
import Mathlib.Tactic.Linarith

/-!
# Coefficient tests for the approximants and differential residuals
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace SmalePugh.Proof.PF
open SmalePugh.Support
@[expose] public section

open Bern


def check3 (p : Idx → Bool) := p 0 && p 1 && p 2

def under (a m : Co) := ok (minus m a) && ok (plus m a)

def low (u v w : Idx) : Co :=
  prod (minus (prod (col u) (col₁ v)) (prod (col v) (col₁ u))) (col₂ w)

def second : Co := minus (prod (col 0) (col₁ 1)) (prod (col 1) (col₁ 0))
def third : Co := plus (plus (low 0 1 2) (low 1 2 0)) (low 2 0 1)

set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

theorem shape_ok : check3 (fun i =>
    bound (4*den) 64 (col i) && bound (4*den) 64 (col₁ i) &&
    bound (4*den) 64 (col₂ i)) = true := by decide +kernel

theorem res_ok : check3 (fun i =>
    under (times 1000000 (resData i)) (0::0::0::0::times den (binom 68)) &&
    under (times 10000 (diff 72 (resData i))) (0::0::0::times den (binom 69))) = true := by
  decide +kernel

theorem second_ok : ok (minus (times 10 second) (times (den^2) (binom 128))) = true := by
  decide +kernel

theorem third_ok : ok (minus (times 5 third) (0::0::times (den^3) (binom 190))) = true := by
  decide +kernel


end
end SmalePugh.Proof.PF
end
