import GaussianModel.FormsAsCovers.Correspondence.GeometricHypotheses
import GaussianModel.FormsAsCovers.Correspondence.OrthogonalityDichotomy
import GaussianModel.FormsAsCovers.Correspondence.CuspidalSpectrum.AdelicComparison
import GaussianModel.SteinbergForms.Automorphic.StandardLFunction.Tamagawa
import GaussianModel.Ramanujan.BaseChange.Whittaker.NormsToLattices
import GaussianModel.AllRanks.Zeta.EulerProduct.LeadingForms
import GaussianModel.Ramanujan.Automorphic.Spectrum.GL2
import GaussianModel.LanglandsGroup.Main
import GaussianModel.LanglandsGroup.TransferCountabilityGerms
import GaussianModel.Ramanujan.Main

namespace FormsAsCovers.Close
open Filter LanglandsGroupTheory FormsAsCovers.Statement
open GaussianFoundations (Lin World)
open FormsOfAllRanks.Statement (Eigenform)
open AutomorphicGLn.Statement (Place ResidueFieldSize IsImaginaryQuadratic)
variable {k : Type} [Field k] [NumberField k] {n : ℕ} {L : Lin} [World L] {Θ : GaussianFoundations.Integers.Theta L} {F : AutomorphicGLn.Statement.Forms k}

theorem IsSimple.congr {α β : Place k → Multiset ℂ} (h : IsSimple Θ α) (e : ∀ᶠ v in cofinite, α v = β v) : IsSimple Θ β :=
  fun _ _ p q k => h p q ((e.and k).mono fun _ e => e.1 ▸ e.2)

theorem isCover_of {f : Eigenform n k} (h : ∀ (L : Lin) [World L] [GaussianFoundations.Integers.Large L] (Θ : GaussianFoundations.Integers.Theta L), Equipped L →
    Represents Θ (params f) ∧ IsSimple Θ (params f)) : IsCover f := fun L _ _ Θ _ _ e a =>
  ((h L Θ e).1.absolute a).imp_right fun r Λ => exists_irreducible (r Λ) (h L Θ e).2 (by simp [params])

theorem isImaginaryQuadratic [IsCyclotomicExtension {4} ℚ k] : IsImaginaryQuadratic k :=
  ⟨IsCyclotomicExtension.Rat.finrank 4 k, IsCyclotomicExtension.Rat.isTotallyComplex (n := 4) k (by simp)⟩

instance cyclotomic : @IsCyclotomicExtension {4} ℚ (CyclotomicField 4 ℚ) _ _ DivisionRing.toRatAlgebra := by
  convert CyclotomicField.isCyclotomicExtension 4 ℚ; exact Subsingleton.elim ..

end FormsAsCovers.Close
