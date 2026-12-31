import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.TowerReduction.Defs

noncomputable section
namespace PadicSections
namespace G
open PadicSections.B PadicSections.V

def BaseReductionDatum : Prop :=
  ∀ (k L A F : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] [Algebra k A]
    [IsScalarTower k L A] [Field F] [Algebra A F] [Algebra L F],
    IsBaseChangeFunctionField k L A F → ∀ (S : Set (HPlace k L)) (z : HPlace k L), S.Finite → z ∉ S →
    ∀ (O : ValuationSubring A) [Algebra (IsLocalRing.ResidueField O) L],
      O.comap (algebraMap L A) = z.1 →
      (∀ (c : k) (h : algebraMap k A c ∈ O),
        algebraMap (IsLocalRing.ResidueField O) L (IsLocalRing.residue O ⟨_, h⟩) =
          algebraMap k L c) →
      ∀ G : GoodRed A O F L, (∀ a : L, ∃ h : algebraMap L F a ∈ G.A, G.res ⟨_, h⟩ = a) →
        ∃ R : GoodReductionWithPlaces A O F L (ConstantAndGenericPlaces k L A F S), R.Gr = G

end G
end PadicSections
