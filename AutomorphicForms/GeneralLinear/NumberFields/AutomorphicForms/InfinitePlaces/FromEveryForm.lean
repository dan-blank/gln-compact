import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.InfinitePlaces.GaloisArtinRepresentationParameters
import AutomorphicForms.GeneralLinear.NumberFields.Assembly.Frames.BaseChangeFrame
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Towers.Defs
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Towers.Statement
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Towers.Induction
import AutomorphicForms.GeneralLinear.Assembly.Theorems.RationalField
import AutomorphicForms.GeneralLinear.Assembly.Towers.DirichletMeans
import AutomorphicForms.GeneralLinear.Assembly.Towers.DegreeOnePlaces
import AutomorphicForms.GeneralLinear.Assembly.Towers.IdeleClassCharacters
import AutomorphicForms.GeneralLinear.Assembly.Towers.CuspidalSums
import AutomorphicForms.GeneralLinear.Assembly.Towers.InducedMeans
import AutomorphicForms.GeneralLinear.Assembly.Towers.DistinctTwists
import AutomorphicForms.GeneralLinear.Assembly.Towers.Averaging
import AutomorphicForms.GeneralLinear.Assembly.Towers.FundamentalUnits
import AutomorphicForms.GeneralLinear.Assembly.Towers.Family
import AutomorphicForms.GeneralLinear.Assembly.Towers.PowerSums
import AutomorphicForms.GeneralLinear.Assembly.Towers.Uniqueness
import AutomorphicForms.GeneralLinear.Assembly.Towers.GaloisConjugates
import AutomorphicForms.GeneralLinear.Assembly.Towers.Matching
import AutomorphicForms.GeneralLinear.Assembly.Towers.WeakTransfers
import AutomorphicForms.GeneralLinear.Assembly.Towers.Decomposition
import AutomorphicForms.GeneralLinear.Assembly.Towers.Adjoint
import AutomorphicForms.GeneralLinear.Assembly.Towers.AbelMeans
import AutomorphicForms.GeneralLinear.Assembly.Towers.SplitPlaces
import AutomorphicForms.GeneralLinear.Assembly.Towers.RationalRepresentations
import AutomorphicForms.GeneralLinear.Assembly.Towers.RootProducts
import AutomorphicForms.GeneralLinear.Assembly.Towers.Eigenforms
import AutomorphicForms.GeneralLinear.Assembly.Towers.GaussianField
import AutomorphicForms.GeneralLinear.Assembly.Towers.Conclusion
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Towers.LiftStatement
import AutomorphicForms.GeneralLinear.Assembly.Lifts.Automorphy
import AutomorphicForms.GeneralLinear.Assembly.Theorems.InfinitePlacesArtin
import GaussianModel.FiniteCovers.MainTheoremPart03
import GaussianModel.FiniteCovers.CuspForms.Main

open NumberField Filter RamanujanSelberg Matrix

noncomputable section
namespace GeneralLinearForms.Link
open LanglandsGroupStatements
namespace I
open R

variable {L : GaussianFoundations.Lin} [GaussianFoundations.World L] [GaussianFoundations.Integers.Large L] {Θ : GaussianFoundations.Integers.Theta L} {Z : GaussianFoundations.Flow} {N : GaussianFoundations.Integers.Cover Θ Z}
  {ι : QuaternionForms.WeilReal →ₜ* Z.carrier}

theorem exists_family (hE : LanglandsGroupTheory.Equipped L) (hA : LanglandsGroupTheory.IsAbsolute N) (hι : FiniteCoverTheory.IsInfinite N ι) {K : Type} [i : Field K] [j : NumberField K]
    (Λ : LanglandsGroupTheory.Labels N K) : ∃ M : ∀ (E : Type) [Field E] [NumberField E], LanglandsGroupTheory.Labels N E, M K = Λ := by
  classical
  let M : ∀ t : (E : Type) ×' (_ : Field E) ×' NumberField E, @LanglandsGroupTheory.Labels _ _ _ _ N t.1 t.2.1 t.2.2 :=
    Function.update (fun t => (@FiniteCoverTheory.Main.setting.labels _ _ _ _ _ _ _ hE hA hι t.1 t.2.1 t.2.2).1.some) ⟨K, i, j⟩ Λ
  exact ⟨fun E a b => M ⟨E, a, b⟩, Function.update_self ..⟩

end I

end GeneralLinearForms.Link
