import Mathlib
import AnabelianGeometry.Foundations.LFunctions.FunctionalEquation.HeckeStatements
import AnabelianGeometry.Foundations.LFunctions.FunctionalEquation.DivisorFunction

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

def HeckeLFunctionRoots : Prop :=
  ∀ (l p : ℕ) [Fact l.Prime], p.Prime → l ≠ p →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (g : ℤ) (K0 : B.HDiv ka K) (om : (B.HPlace ka K → K) →ₗ[ka] ka)
    (ψ : AddChar ka (PadicAlgCl l)) (pi : B.HPlace ka K → Kˣ), FunctionalEquationEnv g K0 om ψ pi →
  ∀ (M : Finset (B.HPlace ka K)) (ch : Ide ka K →* (PadicAlgCl l)ˣ), IsHecke M ch →
    ∃ Bp Bm : Multiset (PadicAlgCl l),
      (∀ m : ℕ, 1 ≤ m →
        tS pi (HeckeConductorPlaces M ch) (fun _ => (1 : PadicAlgCl l)) ch m = ps Bm m - ps Bp m ∧
        tS pi (HeckeConductorPlaces M ch) (fun _ => (1 : PadicAlgCl l)) ch⁻¹ m =
          ps (Bm.map fun b => (Nat.card ka : PadicAlgCl l) / b) m -
            ps (Bp.map fun b => (Nat.card ka : PadicAlgCl l) / b) m) ∧
      (∀ b ∈ Bp + Bm, ‖b‖ = 1) ∧ (Bp.card : ℤ) - Bm.card = cC g M ch ∧
      (Bp.prod = epC g K0 om ψ pi M ch * Bm.prod ∨ Bp.prod = -(epC g K0 om ψ pi M ch * Bm.prod)) ∧
      (Bm = 0 ∨ ∃ ze : PadicAlgCl l, Bm = {ze, (Nat.card ka : PadicAlgCl l) * ze} ∧
        ∀ (x : Ide ka K) (D : B.HDiv ka K), IsIdDiv x D → (ch x : PadicAlgCl l) = ze ^ D.deg)

def EulerProductCoefficientIdentity : Prop :=
  ∀ (ka K : Type) [Field ka] [Finite ka] [Field K] [Algebra ka K], B.IsFunField ka K → DivisorPlaceFiniteness ka K →
  ∀ (l : ℕ) [Fact l.Prime] (pi : B.HPlace ka K → Kˣ) (f : Finset (B.HPlace ka K))
    (la : B.HDiv ka K → PadicAlgCl l) (y : HE.GK K → PadicAlgCl l) (ch : Ide ka K →* (PadicAlgCl l)ˣ)
    (A : B.HPlace ka K → Multiset (PadicAlgCl l)),
    (∀ E : B.HDiv ka K, 0 ≤ E → (∀ v ∈ f, E v = 0) → la E = ∏ x ∈ E.support, hC (A x) (E x).toNat) →
    (∀ x, x ∉ f → ∀ k : ℕ, 1 ≤ k → y (frX x ^ k) = ps (A x) k) →
    ∀ Bp Bm : Multiset (PadicAlgCl l),
      (∀ m : ℕ, 1 ≤ m → tS pi f y ch m = ps Bm m - ps Bp m) ↔
        PowerSeries.mk (fun n : ℕ => cf pi la ch f (n : ℤ)) *
            (Bm.map fun b => 1 - PowerSeries.C b * PowerSeries.X).prod =
          (Bp.map fun b => 1 - PowerSeries.C b * PowerSeries.X).prod

end FunctionFieldLFunctionRoots
end G
end PadicSections
