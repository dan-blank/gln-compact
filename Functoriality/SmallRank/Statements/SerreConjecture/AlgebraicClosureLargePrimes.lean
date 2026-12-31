import Functoriality.SmallRank.Statements.SerreFontaineMazur.OddDeterminant
open NumberField IsDedekindDomain Filter
open scoped Pointwise
noncomputable section
namespace TotallyRealModularity
abbrev PadicAlgClValuationRing (p : ℕ) [Fact p.Prime] : ValuationSubring (PadicAlgCl p) :=
  (Valued.v : Valuation (PadicAlgCl p) NNReal).valuationSubring
abbrev PadicAlgClResidueField₂ (p : ℕ) [Fact p.Prime] : Type := IsLocalRing.ResidueField (PadicAlgClValuationRing p)
variable {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime] (r : Γ F →* GL (Fin 2) (PadicAlgClResidueField₂ p))
end TotallyRealModularity
