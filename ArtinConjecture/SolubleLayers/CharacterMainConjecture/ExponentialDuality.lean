import ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.LocalDuality.Exponential
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExponentialDuality.Defs
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Unit.Main
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.SpreadingOut.Chart
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExponentialDuality.GammaFunctionalEquation
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Reciprocity.Main
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.LocalDuality.CauchyBinet
namespace ArtinSoluble.C.Loc10
open PadicHodge (Qp Γ)
open Rec
variable {p : ℕ} [Fact p.Prime] {K : IntermediateField ℚ_[p] (PadicAlgCl p)} [FiniteDimensional ℚ_[p] K]
  {𝒢 : Type} [CommGroup 𝒢] [TopologicalSpace 𝒢] [IsFiniteZpModule p 𝒢] (A : Ab K 𝒢) (z : P.Roots p) (U : Unif p K) {m m' : ℕ}
  {s : Fin m → Γ p} {s' : Fin m' → Γ p}

variable {A z U} in
theorem Crit.dual {χ k h γ} (c : Crit A z U s s' χ k h γ) : ∃ h', A.IsExps z (A.eps / χ) (1 - k) s' h' := by
  choose h' e using fun i => A.exists_isExp z (hasWts_eps_div A c.exps.wts) (s := s' i) (by simpa using c.off i)
  exact ⟨h', hasWts_eps_div A c.exps.wts, e⟩

variable (hm : 0 < m) (hm' : 0 < m') (bij : Function.Bijective (Sum.elim (Rec.emb K ∘ s) (Rec.emb K ∘ s')))
include hm hm' bij

end ArtinSoluble.C.Loc10
