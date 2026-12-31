import ArtinConjecture.SolubleLayers.TwistPolynomials.FieldOfValues
import ArtinConjecture.SolubleLayers.FittingIdeals.SliceData.PrincipalRing
import ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.Completeness
noncomputable section
namespace ArtinSoluble.G.MkValues
open IsLocalRing

structure Hull (p : ℕ) {P : Type} [CommRing P] (q : Ideal P) where
  O : Type
  [commRing : CommRing O]
  [isDomain : IsDomain O]
  [valuationRing : ValuationRing O]
  f : P →+* O
  isUnit : ∀ x, IsUnit (f x) ↔ x ∉ q
  ne_zero : (p : O) ≠ 0
  dvd_pow : ∀ x : O, x ≠ 0 → ∃ k : ℕ, x ∣ (p : O) ^ k
  splits : ∀ g : Polynomial O, g.Monic → g.Splits
attribute [instance] Hull.commRing Hull.isDomain Hull.valuationRing

section
open Polynomial
variable {O B : Type} [CommRing O] [CommRing B]

theorem splits_of_closed [IsDomain O] [IsIntegrallyClosed O] (K : Type) [Field K] [IsAlgClosed K] [Algebra O K] [IsFractionRing O K]
    (g : O[X]) (h : g.Monic) : g.Splits :=
  .of_splits_map_of_injective (IsFractionRing.injective O K) (IsAlgClosed.splits _) fun _ ha =>
    IsIntegrallyClosed.isIntegral_iff.1 ⟨g, h, (eval_map _ _).symm.trans (isRoot_of_mem_roots ha)⟩

end

open MvPowerSeries

end ArtinSoluble.G.MkValues
