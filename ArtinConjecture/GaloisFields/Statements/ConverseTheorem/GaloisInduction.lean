import ArtinConjecture.GaloisFields.Statements.BaseChange.Steps
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGalois.InducedConverseTheorem
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.InducedDatumApproximation ArtinGalois.FieldTowers
open DworkFamily.St (Fld)
def ip {F : Type} [Field F] [NumberField F] (a a' : Dat F) : ℂ :=
  limUnder (hyperfilter ℕ : Filter ℕ) fun n => Z a a' (1 / ((n : ℂ) + 2)) / (Real.log ((n : ℝ) + 2) : ℂ)
def inductionAlongInclusion {F K : Fld} [NumberField F] [NumberField K] (h : F ≤ K) (b : Dat K) : Dat F := letI := ArtinGalois.alg h; ind F b
end ArtinGalois.InducedConverseTheorem
