import AnabelianGeometry.Foundations.TraceFormula.FiniteLevels.Defs
import AnabelianGeometry.Foundations.Statements.MarkedCurves.WeilSchmidt
import AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.Basic
import AnabelianGeometry.Foundations.Statements.MarkedCurves.GroupRingFunctions

noncomputable section

namespace PadicSections
namespace G
namespace AbelianisedLayerKummer

open B PadicSections.G.FiniteLevelTraceDefs

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}
  {S : Set (HPlace k L)}

def SingleFunctionFieldTorsion : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ (k N : Type) [Field k] [IsAlgClosed k] [CharP k p] [Field N] [Algebra k N],
    (∀ x : k, ∃ n : ℕ, 1 ≤ n ∧ x ^ (p ^ n) = x) → IsFunField k N →
    ∀ (g : ℕ), IsGenus k N g → ∀ (d : ℕ), 1 ≤ d → ∀ s : ConstantPreservingAut₃ k N,
    (∀ c : k, s.σ (algebraMap k N c) = algebraMap k N (c ^ (p ^ d))) →
    (∀ x : N, {y | ∃ m : ℕ, (⇑s.σ)^[m] x = y}.Finite) →
    ∀ P : Polynomial ℤ, P.Monic → P.natDegree = 2 * g → HR.WeilFixedPlaceCount (p ^ d) s P →
    ∀ PP : ValuationSubring HR.Qb, PP.valuation (p : HR.Qb) < 1 →
      Nat.card (Pic0Tors k N p) =
        p ^ (((P.map (Int.castRingHom HR.Qb)).roots.filter fun a => PP.valuation a = 1).card)

end AbelianisedLayerKummer
end G
end PadicSections
