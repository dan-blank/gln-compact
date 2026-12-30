import GaussianModel.RankTwo.Planes.Matrices.Frame
import GaussianModel.MaassForms.HardSubspace.Separating
import GaussianModel.MaassForms.RichFields.AmbientField
import GaussianModel.Foundations.Motives.Reductions.Main

noncomputable section
namespace Grand
open GaussianFoundations Maass Filter

abbrev primeDivisorsOfAllFields {τ : Scale} {L : Lin} [World L] (W : AllFields τ L) : PrimeDivisors L Nat.Primes := W.splitting.toPrimeDivisors

class Arith (L : Lin) [World L] where
  τ : Scale
  W : AllFields τ L
  Θ : Integers.Theta L
  primes_eq : Θ.primes = primeDivisorsOfAllFields W
  [large : Integers.Large L]
  [readings : Motives.HasReadings L]
  separating : HardSubspace₂.Separating (Neutral : Class L)
  dvd (n : ℕ+) : ∀ᶠ i in τ.𝒰, (n : ℕ) ∣ τ.N i

attribute [instance] Arith.large Arith.readings

variable (L : Lin) [World L] [Arith L]

abbrev matrices : AllFields (Arith.τ L) L := Arith.W
abbrev thetaCode : Integers.Theta L := Arith.Θ
abbrev intField : Galois.SubField L := (thetaCode L).field

end Grand
