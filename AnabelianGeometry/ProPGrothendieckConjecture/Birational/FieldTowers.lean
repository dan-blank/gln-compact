import AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Statements.CyclicSubgroups

noncomputable section
namespace ProPGrothendieck.Birational₂
structure Fd where
  (L Ω : Type)
  [l : Field L] [c : CharZero L] [o : Field Ω] [a : Algebra L Ω] [k : IsAlgClosed Ω]
  F : IntermediateField L Ω
  [g : Algebra.IsAlgebraic F Ω]
  fg : F.FG
  tr : Algebra.trdeg L F ≠ 0
attribute [instance] Fd.l Fd.c Fd.o Fd.a Fd.k Fd.g
abbrev Fd.G (X : Fd) := X.Ω ≃ₐ[X.F] X.Ω
end ProPGrothendieck.Birational₂
