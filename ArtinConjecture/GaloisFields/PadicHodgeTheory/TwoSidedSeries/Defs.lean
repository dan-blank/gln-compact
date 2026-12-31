import ArtinConjecture.GaloisFields.PadicHodgeTheory.DeRhamFamilies.Defs
set_option autoImplicit false
open ArtinSoluble.P PadicHodge Filter Topology
namespace ArtinGalois.CyclotomicKernelCohomology
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def logCyclotomicInt₂ (g : Γ p) : ℤ_[p] := if h : ‖logEps g‖ ≤ 1 then ⟨logEps g, h⟩ else 0

variable {d : ℕ}

end
end ArtinGalois.CyclotomicKernelCohomology
