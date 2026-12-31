import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Statements.Part09
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part05.Part01
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part05.Part03
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part04.Part06
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part04.Part05

noncomputable section
namespace ProPGrothendieck.CurveTowers.O
open IntermediateField ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G ProPGrothendieck.SurfaceActionLimitTower.A
open AbsoluteGrothendieck.L0 (Qb)
abbrev mxE {k F : Type} [Field k] [Field F] [Algebra k F] (V : ValuationSubring F) (a : F) (c : k) : Prop := V.valuation (a - algebraMap k F c) < 1
def regularAtPlacesSubring {F : Type} [Field F] (P : ValuationSubring F → Prop) : Subring F where
  carrier := {a | ∀ V, P V → a ∈ V}
  mul_mem' := fun a b V h => mul_mem (a V h) (b V h)
  one_mem' := fun _ _ => one_mem _
  add_mem' := fun a b V h => add_mem (a V h) (b V h)
  zero_mem' := fun _ _ => zero_mem _
  neg_mem' := fun a V h => neg_mem (a V h)
variable {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} (T : BranchedGaloisCover (Qb p) Y.Q) (v : AbsoluteValue T.KK ℝ)
structure mxH (O : Subgroup Y.Q) (P : ValuationSubring T.KK → Prop) (t : T.KK) : Prop where
  na : IsNonarchimedean v
  vc : ∀ c : Qb p, v (algebraMap _ _ c) = ‖c‖
  vi : ∀ d a, v (T.af d a) = v a
  pl : ∀ {V}, P V → IsPlaceTrivialOnConstants (Qb p) V
  res : ∀ {V a}, P V → a ∈ V → ∃ c : Qb p, mxE V a c
  tM : ∀ d, T.af d t = t
  t1 : ∀ c : Qb p, ‖c‖ < 1 → v (t - algebraMap _ _ c) = 1
  t2 : ∀ {V}, P V → ∃ c : Qb p, ‖c‖ < 1 ∧ mxE V t c
  cj : ∀ {V V'} {c : Qb p}, P V → P V' → mxE V t c → mxE V' t c → ∃ d, ∀ z, T.af d z ∈ V ↔ z ∈ V'
  mv : ∀ {V}, P V → ∀ d, ∃ V', P V' ∧ ∀ z, T.af d z ∈ V ↔ z ∈ V'
  ur : ∀ {V} {c : Qb p}, P V → mxE V t c → ∀ w, V.valuation w < 1 → V.valuation w ≤ V.valuation (t - algebraMap _ _ c)
  dv : ∀ {V y} {c : Qb p}, P V → mxE V t c → y ≠ 0 → ∃ n : ℤ, V.valuation y = V.valuation (t - algebraMap _ _ c) ^ n
  fn : ∀ {y}, y ≠ 0 → {c : Qb p | ∃ V, P V ∧ mxE V t c ∧ V.valuation y ≠ 1}.Finite
  sp : ∀ {V d}, P V → d ∉ O → ∃ b ∈ regularAtPlacesSubring P, b ∈ fx (Qb p) T.af O ∧ ¬ V.valuation (T.af d b - b) < 1
  bd : ∀ {V a} {c : Qb p}, P V → a ∈ regularAtPlacesSubring P → mxE V a c → ‖c‖ ≤ v a
  ne : ∃ V, P V
end ProPGrothendieck.CurveTowers.O
