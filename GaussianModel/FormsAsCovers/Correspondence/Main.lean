import GaussianModel.FormsAsCovers.Correspondence.GeometricHypotheses
import GaussianModel.FormsAsCovers.Correspondence.OrthogonalityDichotomy
import GaussianModel.FormsAsCovers.Correspondence.BaseChangeDescent
import GaussianModel.AllRanks.Zeta.EulerProduct.LeadingForms
import GaussianModel.FormsAsCovers.Correspondence.CuspidalSpectrum.HeckeSatakeComparison
import GaussianModel.FormsAsCovers.Correspondence.CuspidalSpectrum.RanksOneAndTwo
import GaussianModel.LanglandsGroup.TransferCountabilityGerms
import GaussianModel.Ramanujan.Main

namespace FormsAsCovers.Close
open Filter LanglandsGroupTheory FormsAsCovers.Statement
open GaussianFoundations (Lin World)
open FormsOfAllRanks.Statement (Eigenform)
open AutomorphicGLn.Statement (Place ResidueFieldSize IsImaginaryQuadratic)
variable {k : Type} [Field k] [NumberField k] {n : ℕ} {L : Lin} [World L] {Θ : GaussianFoundations.Integers.Theta L} {F : AutomorphicGLn.Statement.Forms k}

theorem tempered_params (f : Eigenform n k) : Tempered (params f) := f.S.eventually_cofinite_notMem.mono fun v good =>
  Multiset.forall_mem_map_iff.2 fun i _ => RamanujanBound.Main.ramanujan n k v f.φ _ f.cusp (f.satake v good) i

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
