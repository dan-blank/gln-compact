import Mathlib
import AnabelianGeometry.Foundations.Statements.MarkedCurves.AllGenera
import AnabelianGeometry.Foundations.RepresentationTheory.ElementarySubgroups.Main
import AnabelianGeometry.Foundations.RepresentationTheory.BrauerInduction.Descent
import AnabelianGeometry.Foundations.RepresentationTheory.BrauerInduction.Lattice
import AnabelianGeometry.Foundations.RepresentationTheory.InducedCharacters.Main
import AnabelianGeometry.Foundations.RepresentationTheory.CliffordTheory.MatrixRepresentation
import AnabelianGeometry.Foundations.FundamentalGroups.VirtualCurves.TowerArbitraryGenus

noncomputable section

namespace PadicSections
namespace G
namespace FrobeniusDatumAction

open B HR
open scoped Pointwise

structure Dat (p l n g : ℕ) {K : Type} [Field K] {E : Type} [Group E] [TopologicalSpace E]
    [IsTopologicalGroup E] (π : E →* HE.GK K) (c : Fin n → π.ker) (u : ValuationSubring (HE.Cl K)) where
  d : ℕ
  L : Type
  A : Type
  [fL : Field L]
  [fA : Field A]
  [aL : Algebra (kF (K := K) p) L]
  [aA : Algebra L A]
  S : Fin n → HPlace (kF (K := K) p) L
  hC : IsHyperbolicCurveData (kF (K := K) p) L A g S
  al : towerGaloisGroup₂ (kF (K := K) p) L A l (Set.range S) ≃ₜ* π.ker
  hM : IsInertiaMarking π.ker c l S al
  ph : twT (kF (K := K) p) L A l (Set.range S) ≃+* twT (kF (K := K) p) L A l (Set.range S)
  hF : twFrob (p ^ d) ph
  hK : KeepsS l S ph
  e : E
  hFr : HE.Fr p (π e) u d
  hR : MarkingIntertwinesConj π.ker l S ph al e
  hD : HE.DegIs p u d

attribute [instance] Dat.fL Dat.fA Dat.aL Dat.aA

variable {p l n g : ℕ} {K : Type} [Field K] {E : Type} [Group E] [TopologicalSpace E]
  [IsTopologicalGroup E] {π : E →* HE.GK K} {c : Fin n → π.ker} {u : ValuationSubring (HE.Cl K)}

end FrobeniusDatumAction
end G
end PadicSections
