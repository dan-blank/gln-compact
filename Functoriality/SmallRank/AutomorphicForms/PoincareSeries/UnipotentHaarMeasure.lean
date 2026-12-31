import Functoriality.SmallRank.Adeles.AdelicGroups.Embeddings
import Functoriality.SmallRank.Adeles.AdelicGroups.StrongApproximation
import Functoriality.SmallRank.Adeles.AdelicGroups.HaarMeasures
import Functoriality.SmallRank.Adeles.AdelicGroups.ProductFormula
import Functoriality.SmallRank.AutomorphicForms.PoincareSeries.EulerProducts
import Functoriality.SmallRank.AutomorphicForms.PoincareSeries.AbstractUnfolding
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer.AbstractUnfolding
open AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}
variable {κ b0 : ℝ} {σ0 : Sigma0 F S0 n κ} {ψ : GlobalAddCharacter F S0} {m : SymplecticMeasureData F S0 n}
instance haarFinitenessSemilocal : SigmaFinite (haarAny (SAdicSymplecticGroup F S0 n)) := by
  have : (haarAny (SAdicSymplecticGroup F S0 n)).IsHaarMeasure := inferInstance
  have : SigmaCompactSpace (SAdicSymplecticGroup F S0 n) := inferInstance
  have : IsLocallyFiniteMeasure (haarAny (SAdicSymplecticGroup F S0 n)) := inferInstance
  infer_instance
variable {M : Mps ψ n} {P : ∀ v : Pf F S0, Submodule ℂ (GL (Fin n) (Fv F v.1) → ℂ)} {f : LocalSectionFamilies M}
  {Φ : ∀ v : Pf F S0, SchwartzBruhatSpace n v.1} {sg : ℤ} {ς : ℝ}
end SymplecticTransfer.AbstractUnfolding
end
end
