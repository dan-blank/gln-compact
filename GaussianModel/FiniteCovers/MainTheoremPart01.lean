import GaussianModel.FiniteCovers.Assembly.CuspForms
import GaussianModel.FiniteCovers.Assembly.Purity.FiniteImage
import GaussianModel.FiniteCovers.Statement.Purity
import GaussianModel.FiniteCovers.Diffusion.Covers
import GaussianModel.FiniteCovers.CuspForms.Frobenius
import GaussianModel.FiniteCovers.CuspForms.InfinitesimalCharacter
import GaussianModel.FiniteCovers.CuspForms.Classical.ClassicalAdelicCorrespondence

namespace FiniteCoverTheory.Main
open Statement

theorem setting : Covers.Setting := Join.setting

theorem frobenius_exists : FrobeniusExists := Forms.frobenius_exists

theorem coversHaveVanishingQuadraticPart : NoCoverHasDiffusion := covers_have_vanishing_quadratic_part

theorem no_legs : Covers.NoLegs := Join.noLegs

theorem generation : Covers.Generation := Join.generation

end FiniteCoverTheory.Main
