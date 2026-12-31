import GaussianModel.SteinbergRankThree.Automorphic.Congruence
import GaussianModel.Foundations.Motives.Readings.Defs

namespace SteinbergRankThree.Full
open GaussianFoundations GaussianFoundations.Places
open GaussianFoundations.Ideles (Place)

variable {F : Type} [Field F] [NumberField F]

def Congruence (α : Place F → Fin 3 → ℂ) : Prop :=
  ∃ (L : Lin) (_ : World L) (_ : Sheaves L) (_ : Places L) (_ : Integers.Large L) (_ : Motives.HasReadings L) (Θ : Integers.Theta L) (div : Place F → L.Div),
    RayClassTheory.HasNumberFields Θ ∧ (∀ n ≠ 0, Nonempty (RayClassTheory.IdeleCode div n)) ∧ CongruenceIn Θ div α

end SteinbergRankThree.Full
