import AnabelianGeometry.Foundations.Algebra.FrobeniusModels.PsiOperator
import AnabelianGeometry.Foundations.FinitenessOfRationalPoints.MainTheorem.FunctionFieldStatement

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

structure FrobeniusLevelData where
  Wk : Type
  [ring : CommRing Wk]
  [loc : IsLocalRing Wk]
  [nz : NeZero (Nat.card (IsLocalRing.ResidueField Wk))]
  pk : Wk
  κ : ℕ
  p : ℕ
  b : ℕ
  A : Type
  [ringA : CommRing A]
  [alg : Algebra Wk A]
  Dt : PsiSemilinearData.Dat A (Nat.card (IsLocalRing.ResidueField Wk))
  K : Type
  [fld : Field K]
  [algK : Algebra (IsLocalRing.ResidueField Wk) K]
  red : A →+* K
  D0 : Polynomial Wk
  act : (K ≃ₐ[IntermediateField.adjoin (IsLocalRing.ResidueField Wk) {red Dt.y}] K) →* (A ≃ₐ[Wk] A)
  t : ℕ
  h : Fin t → Aˣ
  ist : Fin t

attribute [instance] FrobeniusLevelData.ring FrobeniusLevelData.loc FrobeniusLevelData.nz FrobeniusLevelData.ringA FrobeniusLevelData.alg FrobeniusLevelData.fld FrobeniusLevelData.algK

namespace FrobeniusLevelData
variable (X : FrobeniusLevelData)

abbrev k : Type := IsLocalRing.ResidueField X.Wk
abbrev q : ℕ := Nat.card X.k
def H (i : Fin X.t) : X.A := (X.h i : X.A) ^ (X.q ^ (X.κ - 1))
end FrobeniusLevelData
end Hzk
end G
end PadicSections
