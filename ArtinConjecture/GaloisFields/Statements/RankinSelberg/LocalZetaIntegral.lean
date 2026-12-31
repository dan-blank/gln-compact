import ArtinConjecture.GaloisFields.Statements.MassFormula.MassChain
import ArtinConjecture.GaloisFields.PadicGroups.WhittakerInversion.UnipotentBoxIntegrals
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory Filter Topology
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.LocalRankinSelbergPieces
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.AutomorphicHeckeAnalysis.ConverseTheoremMasses ArtinGalois.AutomorphicHeckeAnalysis.SpectralMassPieces
  ArtinGalois.AutomorphicHeckeAnalysis.MassIdentityPieces ArtinGalois.AutomorphicHeckeAnalysis.SpectralProjectionPieces ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding ArtinGalois.AutomorphicHeckeAnalysis.Mt ArtinGalois.AutomorphicHeckeAnalysis.L9 ArtinGalois.AutomorphicHeckeAnalysis.Mz

def sL {x : LocalCorrespondence.LF} (D : LocalCorrespondence.Ms x) (L : ℕ) : x.K := (D.ϖ ^ (-(L : ℤ))).val

def dInv {x : LocalCorrespondence.LF} (D : LocalCorrespondence.Ms x) : LocalCorrespondence.Ms x where
  ψ := D.ψ⁻¹
  cont := by
    have : (fun a => D.ψ⁻¹ a) = fun a => D.ψ (-a) := funext fun a => AddChar.inv_apply D.ψ a
    show Continuous fun a => D.ψ⁻¹ a
    rw [this]; exact D.cont.comp continuous_neg
  ne := inv_ne_one.2 D.ne
  dx := D.dx
  haar := D.haar
  self := by
    have e : {b : x.K | ∀ a : x.K, ‖a‖ ≤ 1 → D.ψ⁻¹ (a * b) = 1} = {b | ∀ a : x.K, ‖a‖ ≤ 1 → D.ψ (a * b) = 1} := by
      ext b
      simp only [AddChar.inv_apply, AddChar.map_neg_eq_inv, inv_eq_one]
    rw [e]; exact D.self
  ϖ := D.ϖ
  unif := D.unif
  dk := D.dk
  haarK := D.haarK

variable {k : Fld} [NumberField k] [IsCMField k]
end ArtinGalois.AutomorphicHeckeAnalysis.LocalRankinSelbergPieces
