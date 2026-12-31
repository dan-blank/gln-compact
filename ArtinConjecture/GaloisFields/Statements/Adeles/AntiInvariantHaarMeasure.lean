import ArtinConjecture.GaloisFields.Statements.Orbits.IdentityOrbitFactorization
import ArtinConjecture.GaloisFields.Statements.TestFunctions.SystemExistencePieces
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField IsDedekindDomain Filter Topology Complex MeasureTheory Matrix
open NumberField.InfinitePlace.Completion
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
namespace ArtinGalois.AutomorphicHeckeAnalysis.AntiInvariantHaarMeasure
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.EllipticWhittakerLocal ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.SliceCentralCharacter
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

variable {k : Fld} [NumberField k] [IsCMField k]

instance finiteAdele_measurableSpace : MeasurableSpace (FiniteAdeleRing (𝓞 k) k) := borel _
instance finiteAdele_borelSpace : BorelSpace (FiniteAdeleRing (𝓞 k) k) := ⟨rfl⟩

def mkA (a : InfiniteAdeleRing k) (b : FiniteAdeleRing (𝓞 k) k) : RamanujanSelberg.Ad k := (a, b)

def AntiInvariantFiniteAdeles (g : GlobalChoices k) : AddSubgroup (FiniteAdeleRing (𝓞 k) k) where
  carrier := {z | g.c (mkA 0 z) = - mkA 0 z}
  add_mem' := by
    intro a b ha hb
    show g.c (mkA 0 (a + b)) = - mkA 0 (a + b)
    have e : mkA (0 : InfiniteAdeleRing k) (a + b) = mkA 0 a + mkA 0 b := Prod.ext (add_zero 0).symm rfl
    rw [e, map_add, ha, hb, neg_add]
  zero_mem' := by
    show g.c (mkA 0 0) = - mkA 0 0
    rw [show mkA (0 : InfiniteAdeleRing k) (0 : FiniteAdeleRing (𝓞 k) k) = 0 from rfl, map_zero, neg_zero]
  neg_mem' := by
    intro a ha
    show g.c (mkA 0 (-a)) = - mkA 0 (-a)
    have e : mkA (0 : InfiniteAdeleRing k) (-a) = - mkA 0 a := Prod.ext neg_zero.symm rfl
    rw [e, map_neg, ha]

abbrev SplitPlacesIn (T : Finset (places k).V) : Type := {v : T // (places k).split v.1}
abbrev InertPlacesIn (T : Finset (places k).V) : Type := {v : T // ¬ (places k).split v.1}

abbrev LocalCoordinateSpace₂ (g : GlobalChoices k) (ι : Type) (T : Finset (places k).V) : Type :=
  (∀ v : SplitPlacesIn T, ι → (g.Qs v.1.1 v.2).x.K) × (∀ v : InertPlacesIn T, ι → (g.Qi v.1.1 v.2).y.K)

end ArtinGalois.AutomorphicHeckeAnalysis.AntiInvariantHaarMeasure
