import GaussianModel.AbcAndZeta.Vojta.AuxiliaryPolynomial.Main
import ForMathlib.Compatibility02.LemmasPart03
later_mathlib

noncomputable section

open MvPolynomial WittJet JetCount Real
open ENNReal (ofReal)

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m l A B D M r : ℕ}
