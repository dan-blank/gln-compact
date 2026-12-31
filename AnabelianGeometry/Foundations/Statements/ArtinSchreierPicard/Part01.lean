import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.SectionDatum.PointAndCusp
import AnabelianGeometry.Foundations.Statements.SenTheory.Extensions
import AnabelianGeometry.Foundations.Statements.ProLReconstruction.ProSigmaTower
import AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusUniqueness.LimitAlongPlaces
import AnabelianGeometry.Foundations.Curves.TowerPoints.ArithmeticAtTwo
import AnabelianGeometry.Foundations.FundamentalGroups.UnramifiedTowers.PlacesOffS
noncomputable section
open Classical Matrix Filter
namespace PadicSections.G.ProLSectionsOverRationals
open PadicSections.G.SectionDatumSenTheory PadicSections.G.HR
abbrev Qb := SectionDatumSenTheory.Qb
abbrev AbsoluteGaloisGroupRat₃ := HE.GK ℚ
section D
variable {l : ℕ} [Fact l.Prime] {E : PruferCharEmbedding l} (ι : Qb →+* ℂ_[l]) {e : PruferGroup l → Qb}
abbrev ProLSectionHom (l : ℕ) (W : Subgroup AbsoluteGaloisGroupRat₃) := W →* Fin0.TripodPairGroup ℚ l
def pi (a : Fin0.TripodPairGroup ℚ l) : TripodTowerAut l := a.1.2
def sg (s : ProLSectionHom l ⊤) (g : AbsoluteGaloisGroupRat₃) : TripodTowerAut l := pi (s ⟨g, trivial⟩)
def rs (σ : Au l) : AbsoluteGaloisGroupRat₃ := epsilon fun g : AbsoluteGaloisGroupRat₃ => ∀ c, ι (g c) = σ (ι c)
def IsOddPrimeMatrixDatum (X : F4 E e) (U : TripodTowerAut l → NodeMatrixFamily l 3) : Prop := l ≠ 2 ∧ (∀ y, ι (e y) = E.1 y) ∧ IsRelativeHomologyAction E e X U
def IsDegreeOneFrobeniusOff (S : Set (ValuationSubring ℚ)) (p : ℕ) (g : AbsoluteGaloisGroupRat₃) (u : ValuationSubring Qb) : Prop :=
  p.Prime ∧ u ≠ ⊤ ∧ HE.below u ∉ S ∧ HE.Fr p g u 1
def IsUnramifiedWithFrobeniusPoints (S : Set (ValuationSubring ℚ)) (s : ProLSectionHom l ⊤) : Prop := S.Finite ∧ Fin0.ContainsPlacesOverPrime l S ∧ Fin0.IsSectionInertiaCommuting l ⊤ S s ∧
  ∀ p g u, IsDegreeOneFrobeniusOff S p g u → ∃ V x, TwoAdicTowerPoints.LiesOverResiduePoint l u V x ∧ Fin0.PreservesValuationSubring (s ⟨g, trivial⟩) V
def ActsOnConstantsAs (π : TripodTowerAut l) (g : AbsoluteGaloisGroupRat₃) : Prop := FixesLineCoordinate l a3 π ∧ ∀ c, π (cM l a3 c) = cM l a3 (g c)
end D
def H1 : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) (ι : Qb →+* ℂ_[l]) (e : PruferGroup l → Qb) (X : F4 E e) (U : TripodTowerAut l → NodeMatrixFamily l 3), IsOddPrimeMatrixDatum ι X U → ∀ S s, IsUnramifiedWithFrobeniusPoints S s → H0 fun σ => U (sg s (rs ι σ))
end PadicSections.G.ProLSectionsOverRationals
