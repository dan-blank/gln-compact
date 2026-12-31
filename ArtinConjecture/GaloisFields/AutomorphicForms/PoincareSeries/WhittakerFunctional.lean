import ArtinConjecture.GaloisFields.AutomorphicForms.PoincareSeries.SpectralSteps
import ArtinConjecture.GaloisFields.Statements.CuspForms.RankinSelbergHypotheses
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Filter Topology Complex MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGalois.AdelicMeasuresSpectralDensities
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs
open LocalCorrespondence (lf)
variable {k : Type} [Field k] [NumberField k] {r : ℕ}
abbrev GT (T : Finset (RamanujanSelberg.Pl k)) (r : ℕ) : Type := ∀ w : T, GL (Fin r) (w.1.adicCompletion k)
instance instMeasurableSpaceGT (T : Finset (RamanujanSelberg.Pl k)) : MeasurableSpace (GT T r) := borel _
def prT (T : Finset (RamanujanSelberg.Pl k)) (g : RamanujanSelberg.G k r) : GT T r := fun w => cpt w.1 g
def Fix.ψl (Z : Fix k r) (w : RamanujanSelberg.Pl k) : AddChar (lf w).K Circle :=
  Z.ψ.compAddMonoidHom { toFun := fun y => (0, RestrictedProduct.single (fun u : RamanujanSelberg.Pl k => u.adicCompletionIntegers k) w y)
                         map_zero' := Prod.ext rfl (RestrictedProduct.single_zero _ w)
                         map_add' := fun a b => Prod.ext (add_zero 0).symm (RestrictedProduct.single_add _ w a b) }
def TrMeas : Prop := AllL fun _ _ rec => ForallEmbeddedCMFieldData fun k _ _ _ r Z => ∀ (Sg : Finset (RamanujanSelberg.Pl k)) (v : RamanujanSelberg.Pl k), v ∈ Sg →
  (∀ S x, IsDatumOfIsobaricSum Sg r S x → ∃ σ : LocalCorrespondence.Irr (lf v) r, IsobaricHasFiniteParameter rec v S (rec _ r σ) ∧ σ.Generic ∧ (∃ σ', σ.IsDual σ') ∧
    ∀ S' σ₁, IsDatumOfIsobaricSum Sg r S' x → IsobaricHasFiniteParameter rec v S' (rec _ r σ₁) → σ.Iso σ₁) ∧
  ∀ (U : Subgroup ((lf v).G r)) (s : Finset ((lf v).G r)), IsOpen (U : Set ((lf v).G r)) → IsCompact (U : Set ((lf v).G r)) →
    ∃ (n : ℕ) (m : Fin n → Dat k → s → ℂ), (∀ i y, IsBoundedMeasurable₃ fun x => m i x y) ∧ ∀ S x (σ σ' : LocalCorrespondence.Irr (lf v) r), IsDatumOfIsobaricSum Sg r S x →
      IsobaricHasFiniteParameter rec v S (rec _ r σ) → σ.IsDual σ' → Submodule.span ℂ (Set.range fun i => m i x) =
        ⨅ y ∈ {y : σ'.V | ∀ u ∈ U, σ'.π u y = y}, LinearMap.ker (Fintype.linearCombination ℂ fun g : s => σ'.π g.1 y)
def NTrMeas : Prop := ArtinGalois.CuspFormRankinSelbergHypotheses.All → Tree → TrMeas
end ArtinGalois.AdelicMeasuresSpectralDensities
