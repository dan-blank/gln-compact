import AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Assembly.Main
import AnabelianGeometry.ProPGrothendieckConjecture.Statement

noncomputable section
namespace ProPGrothendieck.MarkedExtensions₂
open Multiplicative ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.CuspidalExtension
structure HyperbolicMarkedExtension (p : ℕ) [Fact p.Prime] (g n : ℕ) where
  (B F E : Type)
  [b1 : Group B] [b2 : TopologicalSpace B] [b3 : Pf B] [f1 : Group F] [f2 : TopologicalSpace F] [f3 : Pf F] [e1 : Group E] [e2 : TopologicalSpace E] [e3 : Pf E]
  χ : B →* ℤ_[p]ˣ
  M : Mx χ g n F E
  hy : 2 < 2 * g + n
  ct : Continuous χ
attribute [instance] HyperbolicMarkedExtension.b1 HyperbolicMarkedExtension.b2 HyperbolicMarkedExtension.b3 HyperbolicMarkedExtension.f1 HyperbolicMarkedExtension.f2 HyperbolicMarkedExtension.f3 HyperbolicMarkedExtension.e1 HyperbolicMarkedExtension.e2 HyperbolicMarkedExtension.e3
section
variable {p : ℕ} [Fact p.Prime] {g n : ℕ} (X : HyperbolicMarkedExtension p g n)
structure Up where
  (P E : Type)
  [p1 : Group P] [p2 : TopologicalSpace P] [p3 : Pf P] [e1 : Group E] [e2 : TopologicalSpace E] [e3 : Pf E]
  A : AddedCusp X.M (MonoidHom.id X.E) P E
attribute [instance] Up.p1 Up.p2 Up.p3 Up.e1 Up.e2 Up.e3
abbrev Up.fo {X : HyperbolicMarkedExtension p g n} (U : Up X) : HyperbolicMarkedExtension p g (n + 1) :=
  { B := X.E, F := U.P, E := U.E, χ := _, M := U.A.N, hy := X.hy.trans (by omega), ct := X.ct.comp X.M.π.continuous }
variable (D : Subgroup X.E)
end
end ProPGrothendieck.MarkedExtensions₂
