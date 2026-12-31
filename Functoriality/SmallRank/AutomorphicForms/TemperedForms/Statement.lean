import Functoriality.SmallRank.Assembly.SymplecticTransfer.IntegralSumExchange
import Functoriality.SmallRank.Statements.SymplecticTransfer.ThetaEisensteinStatements
import Functoriality.SmallRank.Statements.SymplecticTransfer.PrimitiveLocalStatements
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace TemperedForms
open AdelicSymplecticBasics SymplecticTransfer
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ} {b0 κ : ℝ}
def IsTemperedDatum (φ : Datum F S0 n b0) : Prop := ∀ v i, (φ.z v i).re = 0
def SymSquareNonvanishingAtOne (ψ : GlobalAddCharacter F S0) (φ : Datum F S0 n b0) : Prop := ∀ (T : Finset (Pf F S0))
  (χ : ∀ v, (φ.fam v).Z), (∀ v ∉ T, (φ.fam v).Good (ψ.loc v) ∧ (φ.fam v).IsSat (χ v)) →
  ∃ G : ℂ → ℂ, MeromorphicAt G 1 ∧ meromorphicOrderAt G 1 ≤ 0 ∧ ∀ s : ℂ, 1 < s.re → G s =
    ∏' v : {v // v ∉ T}, (iSym ((φ.fam v.1).y (χ v.1) (φ.z v.1)) ((qv v.1.1 : ℂ) ^ (-s)))⁻¹
def InSym (ψ : GlobalAddCharacter F S0) (φ : Datum F S0 n b0) : Prop := ∀ (β : Blocks n) (ρ : ∀ i, CuspFin F S0 (β.B i))
  (z : Fin β.r → ℂ), (∀ i, (z i).re = 0) → HasLocalMapToInduced ψ φ β ρ z → SymSquareNonvanishingAtOne ψ φ
end TemperedForms
