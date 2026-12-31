import Mathlib
noncomputable section
namespace ProPGrothendieck.AffinoidCountableDescent
open Function Set
section
variable (C : Type) [NormedField C] [IsUltrametricDist C]
abbrev TateAlgebraOneVar : Type := PowerSeries.IsRestricted.subring (R := C) 1
abbrev TateFractionField : Type := FractionRing (TateAlgebraOneVar C)
variable (Ω : Type) [Field Ω] [Algebra (TateFractionField C) Ω]
variable {Ω}
variable (Ω) (F : Type) [Field F] [Algebra F Ω]
variable {Ω}
variable (C' : Type) [NormedField C'] [IsUltrametricDist C'] {Ω' : Type} [Field Ω'] [Algebra (TateFractionField C') Ω']
end
end ProPGrothendieck.AffinoidCountableDescent
