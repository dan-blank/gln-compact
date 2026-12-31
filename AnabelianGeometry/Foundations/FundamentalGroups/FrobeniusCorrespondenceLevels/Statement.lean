import Mathlib
import AnabelianGeometry.Foundations.Statements.FrobeniusCorrespondence.Clauses

noncomputable section

namespace PadicSections
namespace G
namespace HE

def CorrespondenceConjInvariant : Prop :=
  ∀ (K : Type) [Field K] (p : ℕ) [Fact p.Prime] (D : Datum K) (e1 : D.Om → RatFuncZModClosure p) (t : D.Om)
    (H : Subgroup (GK K)) (k0 : Set D.Om) (g : GK K) (x c : RatFuncZModGaloisGroup p),
    (g, x) ∈ PartnerPairLimitSet p D e1 t H k0 → c ∈ ConstantsFixingSubgroup₂ p D e1 k0 → (g, c * x * c⁻¹) ∈ PartnerPairLimitSet p D e1 t H k0

def FrobeniusActsOnConstantsByPower : Prop :=
  ∀ (E : Type) [Field E] (p : ℕ) [Fact p.Prime] [CharP E p] (x : GK E)
    (W : ValuationSubring (Cl E)) (n : ℕ), Fr p x W n → ∀ c ∈ kSet (K := E) p, x c = c ^ (p ^ n)

end HE
end G
end PadicSections

end
