import ArtinConjecture.AllFieldsProofs.Operators.GammaKernel.RetractionStatement
import ArtinConjecture.AllFieldsProofs.Operators.GammaKernelRetraction.WittValuedStatement
import ArtinConjecture.AllFieldsProofs.Operators.GammaKernelRetraction.PassageStatement
import ArtinConjecture.AllFieldsProofs.Operators.GammaKernelRetraction.WittValuedRetraction
import ArtinConjecture.AllFieldsProofs.Operators.GammaKernelPassage.Passage
set_option autoImplicit false

namespace ArtinAllFieldsProofs.WittBasisExpansion

theorem nodeRetract_of (hW : NodeRetractW) (hP : NullVectorPassageStatement) : ArtinAllFieldsProofs.GammaKernelAssembly.NodeRetract := by
  intro p _ Λ A B D D' h
  obtain ⟨γ, hγ, e⟩ := hW D D' h
  exact ⟨γ, hγ, hP D D' γ hγ e⟩

theorem nodeRetract : ArtinAllFieldsProofs.GammaKernelAssembly.NodeRetract := nodeRetract_of nodeRetractW ArtinAllFieldsProofs.NullVectorPassage.nodePassage

end ArtinAllFieldsProofs.WittBasisExpansion
