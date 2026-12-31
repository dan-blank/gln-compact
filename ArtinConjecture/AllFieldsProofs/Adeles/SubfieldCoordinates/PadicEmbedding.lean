import ArtinConjecture.AllFieldsProofs.Statements.KatzCocycleTransfer.SubfieldCoordinates
import Functoriality.SmallRank.ClassFieldTheory.CMExtension.HermitianIdeles
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open ArtinSoluble.Z.K (padicEmb Induces)
open ArtinSoluble.X.Katz.MatrixCoordinates₂ (up)
namespace ArtinAllFieldsLemmas.SubfieldPadicEmbedding

variable {k K : Type} [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K]

theorem padicEmb_spec' {p : ℕ} [Fact p.Prime] (ι : ℂ →+* ℂ_[p]) (σ : K →+* ℂ) :
    Continuous (padicEmb ι σ) ∧ ∀ x : K, padicEmb ι σ (algebraMap K _ x) = ι (σ x) := by
  obtain ⟨w, hw, -⟩ := ArtinSoluble.Z.K.Ad.existsUnique_induces ι σ
  obtain ⟨e, ec, ea, -, he⟩ := ArtinSoluble.Z.K.Ad.padicEmb_spec hw
  refine ⟨(ec.comp (RestrictedProduct.continuous_eval w)).congr fun x => (he x).symm, fun x => ?_⟩
  rw [he]
  exact ea x

end ArtinAllFieldsLemmas.SubfieldPadicEmbedding
