import ArtinConjecture.SolubleLayers.SelmerGroups.Lines.Defs
import ArtinConjecture.SolubleLayers.SelmerGroups.Cochains.Continuity
import ArtinConjecture.SolubleLayers.SelmerGroups.LimitFields.Main
import ArtinConjecture.SolubleLayers.PadicPeriods.Criterion
import ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra
import ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.Defs
noncomputable section
namespace ArtinSoluble.D
open Lines Matrix IsLocalRing PadicHodge
variable {p : ℕ} [Fact p.Prime]

structure IsLoc (w : Place p) (loc : Γ p →ₜ* 𝔾 p) : Prop where
  emb : ∃ j : Qb →+* Qp p, ∀ s x, s (j x) = j (toAbsoluteGalois p (loc s) x)
  injective : Function.Injective loc
  range : Set.range loc = w.D



end ArtinSoluble.D
