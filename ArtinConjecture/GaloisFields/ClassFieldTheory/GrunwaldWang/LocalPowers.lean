import ArtinConjecture.GaloisFields.ClassFieldTheory.GrunwaldWang.PrimeUnderPlace
import Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.Statement
import Functoriality.SmallRank.ClassFieldTheory.ArtinMap.GlobalNorm
import Functoriality.SmallRank.ClassFieldTheory.Reciprocity.FirstInequality
set_option autoImplicit false
noncomputable section
open scoped NumberField Topology

namespace ArtinGaloisProofs.GrunwaldWangClassField
open IsDedekindDomain WeilDeligneTheory

section Ideles
variable {k : Type} [Field k] [NumberField k]

def CompletionPowers (l : HeightOneSpectrum (𝓞 k)) (m : ℕ) : Subgroup (l.adicCompletion k)ˣ :=
  (powMonoidHom m : (l.adicCompletion k)ˣ →* (l.adicCompletion k)ˣ).range

theorem pow_mem_completionPowers (l : HeightOneSpectrum (𝓞 k)) (m : ℕ) (y : (l.adicCompletion k)ˣ) : y ^ m ∈ CompletionPowers l m :=
  ⟨y, rfl⟩

theorem isOpen_completionPowers (l : HeightOneSpectrum (𝓞 k)) {m : ℕ} (hm : m ≠ 0) : IsOpen (CompletionPowers l m : Set (l.adicCompletion k)ˣ) := by
  refine Subgroup.isOpen_of_mem_nhds _ (g := 1) ?_
  filter_upwards [pow_nhds l hm] with x ⟨y, hy⟩
  exact ⟨y, hy.symm⟩

variable {S : Set (HeightOneSpectrum (𝓞 k))} {l : HeightOneSpectrum (𝓞 k)} {m : ℕ}

end Ideles
end ArtinGaloisProofs.GrunwaldWangClassField
