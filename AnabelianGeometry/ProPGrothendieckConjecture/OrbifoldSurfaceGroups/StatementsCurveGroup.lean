import AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Statements.FunctionFields
import AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitCompleteCurves.Statement
import AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Statements.GenericPoint
import AnabelianGeometry.ProPGrothendieckConjecture.KummerCharacters.NumberFieldStatements

noncomputable section
namespace ProPGrothendieck.OrbifoldSurfaceGroup
open Multiplicative NumberField ProPGrothendieck.CuspidalExtension AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open ProPGrothendieck.MeasureValuedCocycles (Pf ArithmeticCharacterCondition cy HasOnePlaceOver TrY)
open AbsoluteGrothendieck.LocalLinesDensityOne (Kb AbsGaloisGroup₂ Eps Gam)
open AbsoluteGrothendieck.L0 (Qb)
structure Lo (p : ℕ) [Fact p.Prime] (n : ℕ) where
  (B P E : Type)
  [i1 : Group B] [i2 : TopologicalSpace B] [i3 : Pf B] [i4 : Group P] [i5 : TopologicalSpace P] [i6 : Pf P] [i7 : Group E] [i8 : TopologicalSpace E] [i9 : Pf E]
  χ : B →* ℤ_[p]ˣ
  g : ℕ
  N : Mx χ g n P E
  dm : IsImageOfCurveGroupOver N ⊤
attribute [instance] Lo.i1 Lo.i2 Lo.i3 Lo.i4 Lo.i5 Lo.i6 Lo.i7 Lo.i8 Lo.i9
def OrbifoldExtensionLemma1 : Prop := ∀ (p : ℕ) [Fact p.Prime] (g n : ℕ) (B F E B' P E' P' E'' : Type) [Group B] [TopologicalSpace B] [Pf B] [Group F] [TopologicalSpace F] [Pf F] [Group E] [TopologicalSpace E] [Pf E]
  [Group B'] [TopologicalSpace B'] [Pf B'] [Group P] [TopologicalSpace P] [Pf P] [Group E'] [TopologicalSpace E'] [Pf E'] [Group P'] [TopologicalSpace P'] [Pf P']
  [Group E''] [TopologicalSpace E''] [Pf E''] (χ : B →* ℤ_[p]ˣ) (M : Mx χ g n F E) (r : B' →* E) (A : AddedCusp M r P E') (U : AddedCusp M (MonoidHom.id E) P' E''), 2 < 2 * g + n →
  Continuous χ → Continuous r → (∀ x, M.π (r x) = 1 → x = 1) → (∃ x, ¬ IsOfFinOrder (χ (M.π (r x)))) → IsImageOfCurveGroupOver A.N ⊤ → ∃ α, IsAddedCuspEquivariantIso A U r ⊤ α
end ProPGrothendieck.OrbifoldSurfaceGroup
