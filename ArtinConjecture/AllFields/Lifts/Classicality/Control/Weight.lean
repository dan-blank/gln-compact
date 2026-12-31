import ArtinConjecture.AllFields.Lifts.Classicality.Control.Levels
import ArtinConjecture.AllFields.Lifts.Classicality.Control.BorelWeil
import ArtinConjecture.AllFieldsProofs.HeckeAlgebras.SchwartzHomology.AnnihilationStatement
import ArtinConjecture.AllFieldsProofs.RepresentationTheory.IntegralHighestWeight.ExtremalVectorData
import ArtinConjecture.AllFieldsProofs.RepresentationTheory.IntegralHighestWeight.RationalPolynomials
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.NumberTheory.Padics.PadicIntegers
import ArtinConjecture.AllFieldsProofs.HeckeAlgebras.SchwartzHomology.TorsionBound
import ArtinConjecture.AllFieldsProofs.HeckeAlgebras.SchwartzHomology.AnnihilationTransfer
noncomputable section
open CategoryTheory NumberField Filter Topology ArtinAllFieldsProofs.P3_11
open scoped Classical Pointwise
open AdelicSymplecticBasics (Pl Fv)
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL)
namespace ArtinAllFields.GaloisLifts.Classicality₂.ClassicalControl
open Top Top.InductionDescent₂
variable {K : CharactersWithLocalConditions.Fld} [NumberField K] {O : Type} [CommRing O] {N b p : ℕ} [Fact p.Prime] {S : Finset (Pl K)}

abbrev Wild (p : ℕ) (w : Pl K) : Prop := (p : 𝓞 K) ∈ w.asIdeal

variable (le : ∀ w, Wild p w → w ∈ S)
include le

variable {ι : O →+* ℂ} (inj : Function.Injective ι) {k : (K →+* ℂ) → Fin N → ℤ} {ext : (K →+* ℂ) → Σ w : Pl K, Fv K w →+* ℂ} (e1 : ∀ τ, Wild p (ext τ).1)
  (e3 : ∀ τ, ∀ y ∈ (ext τ).1.adicCompletionIntegers K, ∃ o, ι o = (ext τ).2 y)
include inj e1 e3

end ArtinAllFields.GaloisLifts.Classicality₂.ClassicalControl
