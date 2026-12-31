import AnabelianGeometry.Foundations.Statements.FermatCovers.Main
import AnabelianGeometry.Foundations.Statements.FreeGroups.NonconstantTripod
import AnabelianGeometry.Foundations.Statements.MarkedExtensions.Basic
import AnabelianGeometry.Foundations.FundamentalGroups.ProLQuotient.AdmissibleSubgroups
import AnabelianGeometry.Foundations.Statements.Places.Basic
import AnabelianGeometry.Foundations.Statements.FermatCovers.WittVectorEmbedding

namespace PadicSections
namespace G
namespace FermatCoverSystems

open B HR RamifiedWittVectors AffineCurveCorrespondences Loc FunctionFieldLFunctionRoots

noncomputable section

structure HahnSeriesLocalField (p : ℕ) [Fact p.Prime] where
  κ : Type
  P : Type
  [i₁ : Field κ]
  [i₂ : CharP κ p]
  [i₃ : PerfectRing κ p]
  [i₄ : Field P]
  [i₅ : CharP P p]
  [i₆ : PerfectRing P p]
  ι : P →+* HahnSeries ℚ κ
  ok : IsCompletedPerfection p ι
  j : Ω0 p →+* Pka P
  z : P
  hz : ι z = HahnSeries.single 1 1
attribute [instance] HahnSeriesLocalField.i₁ HahnSeriesLocalField.i₂ HahnSeriesLocalField.i₃ HahnSeriesLocalField.i₄ HahnSeriesLocalField.i₅ HahnSeriesLocalField.i₆
end

end FermatCoverSystems
end G
end PadicSections
