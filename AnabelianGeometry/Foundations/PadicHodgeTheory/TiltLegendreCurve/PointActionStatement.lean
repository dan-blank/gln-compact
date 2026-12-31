import Mathlib
import AnabelianGeometry.Foundations.PadicHodgeTheory.TiltLegendreCurve.LiftExistence
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory

def LegendrePointMap₂ {B : Type} [Field B] {t : B} (T : B →+* B) (ht : T t = t) (h2 : (2 : B) ≠ 0) (h0 : t ≠ 0)
    (h1 : t ≠ 1) : Pt t → Pt t
  | .zero => 0
  | .some x y h => .some (T x) (T y) (legendre_nonsingular_of_equation₂ h2 h0 h1 (by
      have e := legendre_equation_of_coords₂ (⟨h, rfl⟩ : HasAffineCoordinates₂ (WeierstrassCurve.Affine.Point.some x y h) x y)
      have := congrArg T e
      simp only [map_pow, map_mul, map_sub, map_one, ht] at this
      exact this))

def PointMapCommutesWithRationalMap : Prop := ∀ (l : ℕ) [Fact l.Prime] (κ B : Type) [Field κ] [Field B] [Algebra κ B] (a : κ) (ε : ℤˣ),
  l ≠ 2 → CharP κ l → IsAlgClosed κ → PadicSections.V.IsAlgebraicOverFiniteField κ → IsAlgClosed B → IsSupersingularParameter l ε a →
  ∀ (T : B →+* B) (ht : T (algebraMap κ B a) = algebraMap κ B a) (h2 : (2 : B) ≠ 0) (h0 : algebraMap κ B a ≠ 0)
    (h1 : algebraMap κ B a ≠ 1), (∀ c : κ, c ^ l ^ 2 = c → T (algebraMap κ B c) = algebraMap κ B c) →
  ∀ I' : AddMonoid.End (Pt (algebraMap κ B a)), IsRationalEndomorphism (algebraMap κ B a) (Set.range (algebraMap κ B)) I' →
    ∀ p, I' (LegendrePointMap₂ T ht h2 h0 h1 p) = LegendrePointMap₂ T ht h2 h0 h1 (I' p)

end PadicSections.G.LocalCurveModels
