import AbelianVarieties.MumfordTate.TateForms.LinearAlgebra.TensorPowers.Defs

open Polynomial
noncomputable section
namespace MumfordTateTateForms.KE

section
variable {S : Type} [CommRing S] (a b : ℤ)
@[ext] structure P3 (S : Type) where
  x : S
  y : S
  u : S
end

variable (a b : ℤ) (p : ℕ) [Fact p.Prime]
class Ban (S : Type) extends NormedCommRing S, NormedAlgebra ℚ_[p] S, CompleteSpace S, IsUltrametricDist S, NormOneClass S
instance : Ban p ℂ_[p] := {}
end MumfordTateTateForms.KE
