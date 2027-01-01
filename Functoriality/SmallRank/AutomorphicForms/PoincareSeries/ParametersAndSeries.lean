import Functoriality.SmallRank.AutomorphicForms.PoincareSeries.SymplecticBasic
import Functoriality.SmallRank.AutomorphicForms.CellEstimates.Telescoping
import Functoriality.SmallRank.AutomorphicForms.CellEstimates.GaussExpansion
section
open NumberField IsDedekindDomain Matrix MeasureTheory
noncomputable section
namespace AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}

abbrev PB (F : Type) [Field F] [NumberField F] (S0 : Finset (Pl F)) (n : ℕ) (B : ℝ) : Type :=
  {p : SAdicSymplecticGroup F S0 n × ℝ // (∀ v i j, ‖(p.1.2 v).val i j‖ ≤ B) ∧ 0 < p.2}

end AdelicSymplecticBasics
end
end
