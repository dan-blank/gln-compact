import AbelianVarieties.PadicPeriodBound.JetModuleSystems.ModuleSystems.FixedRepresentatives

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace JetModuleSystems
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems
open PeriodBoundJetGap (Fld)
open MumfordTateTateForms.N (Rel Up Lo Sol mx Tri)
open PP Classical
structure IxF (b : Base) : Type 1 where
  ι : ℕ → ℕ → Type
  [fin : ∀ k j, Fintype (ι k j)]
  [dec : ∀ k j, DecidableEq (ι k j)]
  [ne : ∀ k j, Nonempty (ι k j)]
  small : ∃ C : ℝ, ∀ᶠ j in (b.U : Filter ℕ), ∀ k, Real.log (card (ι k j)) ≤ C * b.H₀ j
attribute [instance] IxF.fin IxF.dec IxF.ne
variable {b : Base} {R G : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Group (G j)]
abbrev IxF.at (κ : IxF b) (k : ℕ → ℕ) : ExponentialSizeIndexSets b := { ι := fun j => κ.ι (k j) j, small := κ.small.imp fun _ h => h.mono fun _ a => a _ }

end JetModuleSystems
