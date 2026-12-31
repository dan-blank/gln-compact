import AbelianVarieties.PadicPeriodBound.JetModuleSystems.HodgeFamilies.LatticeFamilies

open Matrix Filter Topology Complex

noncomputable section
namespace MumfordTateTateForms.AH
open MumfordTateTateForms.V (UniversalCover₂)

def All (p : ∀ {m n k l : ℕ} {Δ : Fam m n k}, Δ.Tower l → Prop) : Prop :=
  ∀ (m n k l : ℕ) (Δ : Fam m n k) (T : Δ.Tower l), 0 < k → l.Prime → Δ.Crys → T.Wit → p T
end MumfordTateTateForms.AH
