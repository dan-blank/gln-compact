import ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.ResidueDiscCovers.StandardCover.MixedPlaceFactors
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Covers.TowerExistence
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.MultilinearForms
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.LubinTateCovers.FieldPlace
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.LubinTateCovers.Defs
import ArtinConjecture.SolubleLayers.LinearMethod.LocalModel.FractionsCauchyFormula
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Residues.Torus
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.LubinTateCovers.ProductDisc
import ArtinConjecture.SolubleLayers.PadicPeriods.Residues.Taylor
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.LubinTateCovers.Cauchy
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.LubinTate.Conjugation
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.LubinTateCovers.LogarithmZeros
import ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Statement
noncomputable section
open Matrix NumberField Filter Topology Function
namespace ArtinSoluble.Z.K.ResidueDiscCover.StandardCover
open C.Rec (Disc M Emb Pole)
open scoped C.Rec.Symb
set_option linter.unusedSectionVars false
variable {k : Type} [Field k] [NumberField k] {p : ℕ} [Fact p.Prime] {ι : ℂ →+* ℂ_[p]} {n J : Type} [Fintype n] [Fintype J]
  {𝕂 κ : Type} [NormedField 𝕂] [NormedAlgebra (PadicAlgCl p) 𝕂] {B : P.Boundary p 𝕂} {f : ℕ} [Field κ] [Fintype κ] [CharP κ p]

open C.Zeta.Flip.LubinTateCoverComparison.Fld (Cyc pl induces τ_mem τ_eq_iff mem_cm mixed_eq pl_mem_conn_iff exists_cyc closedEmb)

namespace Mx
open P.Phase (IntAwayPrime Idx)

variable {X : CMTypeData k p} {T : FlipDat X B f} {K : Type} [NormedField K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K] (V : Cyc K f T)

theorem fits (cs u r s) : T.τ u s ∈ (T.cm cs r).Φ ↔ (u ↔ V.e s ≠ V.e r) := by
  rw [mem_cm, τ_mem, Ne, V.eq_iff, ← τ_eq_iff T u]
  refine iff_congr .rfl ⟨(· u), fun h v e => ?_⟩
  obtain rfl : u = v := Bool.eq_iff_iff.2 (by rw [← τ_mem T u s, e, τ_mem])
  exact h e

end Mx

end ArtinSoluble.Z.K.ResidueDiscCover.StandardCover
