import AnabelianGeometry.AbsoluteGrothendieckConjecture.DivisorClasses.Statement

namespace AbsoluteGrothendieck.CurvePicardCorrespondences
open AbsoluteGrothendieck.ResiduesAndForms.C.Res
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord formOrder₂ deg Dv IsRiemannGenus WW dm gen IsHyperelliptic₂)
open AbsoluteGrothendieck.ClassGroupPTorsion (Fb)
open AbsoluteGrothendieck.LocalLinesDensityOne (Kb AbsGaloisGroup₂ Eps Pre0 IsCyclotomicMarking Geo ClosedCyclicSubgroup₂)
open AbsoluteGrothendieck.GenusZeroProLGluing (IsEmbeddingOverBase A1)
open AbsoluteGrothendieck.PuncturedLineGroup (IsMarkedUnramifiedLineGroup)
open AbsoluteGrothendieck.AdicCharacterTraces (Chr PreservesClassesAndTraces)
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section

structure MarkedCurveSetting where
  k : Type
  [i1 : Field k]
  [i2 : NumberField k]
  ε : ℕ+ → Kb k
  m : ℕ
  z : Fin (m + 2) → k
  Ω : Type
  [i3 : Field Ω]
  [i4 : Algebra k Ω]
  [i5 : Algebra (RatFunc k) Ω]
  [i6 : IsScalarTower k (RatFunc k) Ω]
  [i7 : IsAlgClosure (RatFunc k) Ω]
  ι : Kb k →+* Ω
  E : Type
  [i8 : Group E]
  [i9 : TopologicalSpace E]
  [i10 : IsTopologicalGroup E]
  [i11 : CompactSpace E]
  [i12 : T2Space E]
  [i13 : TotallyDisconnectedSpace E]
  pr : E →* AbsGaloisGroup₂ k
  x : Fin (m + 3) → pr.ker
  π : (Ω ≃ₐ[RatFunc k] Ω) →* E
  eps : Eps ε
  inj : Function.Injective z
  ovr : IsEmbeddingOverBase k ι
  cont : Continuous pr
  onto : Function.Surjective pr
  pre : Pre0 pr.ker (fun c : Fin (m + 3) => (x c : E))
  marking₂ : IsCyclotomicMarking pr (fun c : Fin (m + 3) => (x c : E))
  line : IsMarkedUnramifiedLineGroup pr ε (fun c : Fin (m + 3) => (x c : E)) z ι π
attribute [instance] MarkedCurveSetting.i1 MarkedCurveSetting.i2 MarkedCurveSetting.i3 MarkedCurveSetting.i4 MarkedCurveSetting.i5 MarkedCurveSetting.i6 MarkedCurveSetting.i7 MarkedCurveSetting.i8 MarkedCurveSetting.i9 MarkedCurveSetting.i10 MarkedCurveSetting.i11 MarkedCurveSetting.i12 MarkedCurveSetting.i13

end
end AbsoluteGrothendieck.CurvePicardCorrespondences
