import Functoriality.SmallRank.PadicGroups.CasselmanShalika.CharacterFormula
import Functoriality.SmallRank.AutomorphicForms.Definitions.SmoothRepresentationTheorems
section
open NumberField IsDedekindDomain Matrix Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalCoefficients.SymplecticLocalCoefficients
open SymplecticTransfer SymplecticTransfer.G1 SymplecticTransfer.G2 SymplecticTransfer.G4 AdelicSymplecticBasics WhittakerFunctionals SymplecticTransfer.LB LocalHarmonicAnalysis.Jac LocalHarmonicAnalysis.GelfandKazhdan LocalHarmonicAnalysis.CasselmanShalikaSymplectic
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n : ℕ} [NeZero n] {a b : SymplecticIndex₂ n} {μ ν lam : Fin n → ℤ}
  {X V : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup V] [Module ℂ V]
  {π : Representation ℂ (Sp n (Fv F v)) V} (hs : Smooth π)
abbrev IwahoriFixedVectors (π : Representation ℂ (Sp n (Fv F v)) V) := fx π (LocalHarmonicAnalysis.CasselmanShalikaSymplectic.IwahoriSubgroupSp v n)
def TT (h : a ≠ b) : Module.End ℂ (IwahoriFixedVectors π) :=
  qc v • LinearMap.codRestrict _ (ej hs I_cpt ∘ₗ π (Sw h 1) ∘ₗ (IwahoriFixedVectors π).subtype) fun _ => ej_mem_fx hs I_cpt _
end LocalCoefficients.SymplecticLocalCoefficients
end
end
