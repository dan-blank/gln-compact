import ArtinConjecture.SolubleLayers.SelmerGroups.LimitFields.Defs
import ArtinConjecture.SolubleLayers.SelmerGroups.Representations.MatrixRepresentation
import ArtinConjecture.SolubleLayers.SelmerGroups.LimitFields.Main
import ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra.Main
import ArtinConjecture.SolubleLayers.SelmerGroups.Representations.Defs
import ArtinConjecture.SolubleLayers.FittingIdeals.BasicData.LocalRank
import ArtinConjecture.SolubleLayers.SelmerGroups.Brauer.NormResidueSymbol
import Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.Statement
import Functoriality.SmallRank.ClassFieldTheory.ArtinMap.GlobalNorm
import Functoriality.SmallRank.ClassFieldTheory.Reciprocity.FirstInequality
set_option autoImplicit false
noncomputable section
open scoped NumberField Topology

namespace ArtinGaloisProofs.RayClassCharacter
open IsDedekindDomain WeilDeligneTheory

section Ideles
variable {k : Type} [Field k] [NumberField k]

def LocalPowerSubgroup (l : HeightOneSpectrum (𝓞 k)) (m : ℕ) : Subgroup (l.adicCompletion k)ˣ :=
  (powMonoidHom m : (l.adicCompletion k)ˣ →* (l.adicCompletion k)ˣ).range

theorem isOpen_localPowerSubgroup (l : HeightOneSpectrum (𝓞 k)) {m : ℕ} (hm : m ≠ 0) : IsOpen (LocalPowerSubgroup l m : Set (l.adicCompletion k)ˣ) := by
  refine Subgroup.isOpen_of_mem_nhds _ (g := 1) ?_
  filter_upwards [pow_nhds l hm] with x ⟨y, hy⟩
  exact ⟨y, hy.symm⟩

variable {S : Set (HeightOneSpectrum (𝓞 k))} {l : HeightOneSpectrum (𝓞 k)} {m : ℕ}

end Ideles
end ArtinGaloisProofs.RayClassCharacter
