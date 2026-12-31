import ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.ThetaClass.Coordinates
import ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.KatzMeasures.OrdinaryPlaces
import ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Statement
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.ThetaClass.ThetaConvergence
import ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Coboundary

noncomputable section
namespace ArtinSoluble.C.Zeta.Flip.ThetaClass
open NumberField IsDedekindDomain Filter Topology Matrix
open Z.K hiding Pl emb psi
variable {k F n : Type} [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F] [Fintype n] [DecidableEq n]
  {p : ℕ} [Fact p.Prime] (β : Module.Basis n k F) (X : CMTypeData k p) {d : ℕ} (Φ : Fin d → F →+* ℂ)
open Classical ComplexEmbedding

theorem dual_mul (x : F) : Algebra.leftMulMatrix β.traceDual x = (Algebra.leftMulMatrix β x)ᵀ := by
  ext i j
  simpa [Algebra.leftMulMatrix_eq_repr_mul, mul_right_comm] using (β.traceDual.traceDual_repr_apply (x * β i) j).symm

variable {X Φ} (mem : ∀ s, res k (Φ s) ∈ X.Φ) (bij : Function.Bijective (Sum.elim Φ fun s => conjugate (Φ s))) (o : Fin d ≃ n × X.Φ) {γ : F}
include mem

include bij

end ArtinSoluble.C.Zeta.Flip.ThetaClass
