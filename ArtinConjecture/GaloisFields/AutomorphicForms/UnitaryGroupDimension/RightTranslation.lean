import ArtinConjecture.GaloisFields.AutomorphicForms.UnitaryGroupDimension.LocalDecomposition
import Functoriality.SmallRank.TraceFormula.UnitaryAscent.SphericalLine
import Functoriality.SmallRank.HeckeAlgebras.SphericalOperators.SphericalUniqueness
import Functoriality.SmallRank.TraceFormula.OrbitalIntegrals.TransferInvariance
import Functoriality.SmallRank.AutomorphicForms.UnitaryDefinitions.SpectralExpansions
set_option autoImplicit false
open scoped Classical
open NumberField
open AutomorphicComparison (Rp)
noncomputable section
namespace ArtinGaloisProofs.UnitaryFormDimension
open DefiniteUnitaryGroup UnitaryBaseChange.UnitaryDescentAscent
open UnitaryBaseChange.InertHeckeOperators (IsLocalProductDecomposition)

section glob
variable {k : CharactersWithLocalConditions.Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {N : ℕ} {C : AutomorphyLiftingStatement.AdConj k} {S : Finset (AutomorphyLiftingStatement.Pl k)} {F : Frame N B C S}

abbrev M0 (κ : Type) [Fintype κ] [DecidableEq κ] : Rp (FiniteAdelicUnitaryGroup₄ B C) := ⟨FiniteAdelicUnitaryGroup₄ B C → κ → ℂ, act UnitaryBaseChange.t1⟩

theorem irred_of {G : Type} [Group G] [TopologicalSpace G] {R : Rp G} (h : UnitaryBaseChange.IsIrreducibleSubrepresentation R ⊤) : SymplecticTransfer.Irred R.π := by
  obtain ⟨y, -, y0⟩ := (Submodule.ne_bot_iff _).1 h.1
  exact ⟨⟨⟨y, 0, y0⟩⟩, fun W hW => h.2.2 W le_top hW⟩

end glob
end ArtinGaloisProofs.UnitaryFormDimension
