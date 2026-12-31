import PadicHodgeTheory.PeriodRings.Transcendence
import PadicHodgeTheory.PeriodRings.TiltValuation
import PadicHodgeTheory.PeriodRings.WittVectorGaussValuation

open WittVector Polynomial NNReal
noncomputable section
namespace PeriodRingTheory

variable {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] [Fact (¬ IsUnit (p : R))]
  (C : Type) [NormedField C] [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C] [CharZero C]
  [Algebra R C] [IsC p R C] (ρ : Set.Ioo (0 : ℝ≥0) 1)

local notation "B" => DeRhamPeriodRingPlus₂ p R
local notation "ι" => iota p R
local notation "ιP" => algebraMap (AinfP p R) (DeRhamPeriodRingPlus₂ p R)
local notation "Λ" => WittGaussValuation.gaussValuation (p := p) (And.left (Exists.choose_spec (exists_tiltValuation p R C)))

variable {C ρ} {ϖ : PreTilt R p} (hϖ : sharp p R C ϖ = p)
include hϖ

local notation "T" => elementT ϖ
local notation "S" => (⨅ m, PolynomialPlusFiltration T m : Subring B)

end PeriodRingTheory
