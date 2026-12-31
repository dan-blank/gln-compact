import AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.EllipticCurves.KedlayaFrobenius.BinomialSeries

open Polynomial Finset
noncomputable section
namespace MumfordTateTateForms.LG.Sd.I
open Ke
variable {T T' B : Type} [CommRing T] [CommRing T'] [CommRing B] [BinomialRing B] {π ϖ Q G E : T}
def Reg (π Q : T) : Prop := ∀ k, π ∣ Q * k → π ∣ k
variable {ψ : B →+* T} {h : B} {m N : ℕ}

variable {n n' : ℕ} {f f' : T[X][X]}
end MumfordTateTateForms.LG.Sd.I
