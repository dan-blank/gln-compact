import AnabelianGeometry.Foundations.Statements.FermatCovers.Part02
import AnabelianGeometry.Foundations.Statements.FermatCovers.WittVectorEmbedding

namespace PadicSections
namespace G
namespace FermatCoverSystems

open B HR RamifiedWittVectors AffineCurveCorrespondences Loc FunctionFieldLFunctionRoots

noncomputable section

structure FermatSystemFamily (p : ℕ) [Fact p.Prime] where
  𝒪 : ValuationSubring (EllAdicAlgClosure 2)
  r₀ : 𝒪 →+* k0 p
  θ : k0 p →*₀ EllAdicAlgClosure 2
  jp : EllAdicAlgClosure 2 ≃+* Qpa p
  Y : Cv (K0 p)
  r : ℕ
  ρ : Fin r → (Y.G →* G2 2)
  h : Fin r → G0 p → Qpa p
  ν₀ : Fin r
  x : Qpa p
  δ : G0 p → Qpa p
  T : Set (Fin r)
  xs : Fin r → ℕ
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
section
variable {p : ℕ} [Fact p.Prime] (N : ℕ) (A : FermatSystemFamily p) (C : Subgroup (G0 p × G0 p))
def FermatSystemFamily.sh (ν : Fin A.r) (g : G0 p) : Qpa p := if ν = A.ν₀ then A.x * A.δ g else 0
end
end

end FermatCoverSystems
end G
end PadicSections
