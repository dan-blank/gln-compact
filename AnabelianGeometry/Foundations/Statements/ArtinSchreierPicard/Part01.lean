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
def FixesPrimePowerRootsOfUnity (l : ℕ) (g : AbsoluteGaloisGroupRat₃) : Prop := ∀ (m : ℕ) (z : Qb), z ^ l ^ m = 1 → g z = z
def ActsOnConstantsAs (π : TripodTowerAut l) (g : AbsoluteGaloisGroupRat₃) : Prop := FixesLineCoordinate l a3 π ∧ ∀ c, π (cM l a3 c) = cM l a3 (g c)
def Og (E : PruferCharEmbedding l) (e : PruferGroup l → Qb) (π : TripodTowerAut l) (σ : Au l) : Prop :=
  Iso σ ∧ ∃ g, ActsOnConstantsAs π g ∧ ∀ y y', g (e y) = e y' → σ (E.1 y) = E.1 y'
def IsPrimePowerRootOfCoordinate (x : MarkedLineTower l a3) : Prop := ∃ j, x ^ l ^ j = tM l a3
def R2 (w : MarkedLineTower l a3) : Prop := ∃ m, IsPrimePowerRootOfCoordinate (1 - w ^ l ^ m)
def FixesKummerTower (π : TripodTowerAut l) : Prop := (∃ g, ActsOnConstantsAs π g ∧ FixesPrimePowerRootsOfUnity l g) ∧ ∀ x, IsPrimePowerRootOfCoordinate x → π x = x
def pl (x : PruferNode l 2) : PruferNode l 3 := ![x 0, -x 1, x 1]
def mb (j : ℕ) (y : PruferGroup l) : PruferNode l 2 := ![y, l ^ j • y]
def HoldsInfinitelyOftenAtLevels (P : PruferNode l 2 → Prop) : Prop := {j : ℕ | {y : PruferGroup l | P (mb j y)}.Infinite}.Infinite
structure Lc (E : PruferCharEmbedding l) (U : TripodTowerAut l → NodeMatrixFamily l 3) (s : ProLSectionHom l ⊤) (P : Pc ι) (s₀ : Au l → TripodTowerAut l) (Y : NodeMatrixFamily l 3) : Prop where
  pos : tM l a3 ∈ P.W ∧ SenCyclotomicExtensions.pv P (tM l a3) ≠ 1
  sec : ∀ k, Sec ι k s₀
  kp : ∀ σ, Iso σ → Kq P P (s₀ σ) σ ∧ (∃ c ∈ Fpp l, ∀ z, s₀ σ z = c (sg s (rs ι σ) z)) ∧
    ∀ x, Y x * U (sg s (rs ι σ)) x = U (s₀ σ) x * (Y x).map σ
  one : (∀ i j, IsIwasawaFunction₂ E fun x => Y x i j) ∧ ∀ x, (Y x).det = 1 ∧ (Wall x → Y x = 1)
def HasCommonEigenvector (U : TripodTowerAut l → NodeMatrixFamily l 3) (s : ProLSectionHom l ⊤) (x : PruferNode l 3) (P : AbsoluteGaloisGroupRat₃ → Prop) : Prop :=
  ∃ v ≠ 0, ∀ g, P g → ∃ c : ℂ_[l], U (sg s g) x *ᵥ v = c • v
def NoOpenCommonEigenvector (U : TripodTowerAut l → NodeMatrixFamily l 3) (s : ProLSectionHom l ⊤) (x : PruferNode l 3) : Prop := ∀ W : Subgroup AbsoluteGaloisGroupRat₃, IsOpen (W : Set AbsoluteGaloisGroupRat₃) → ¬ HasCommonEigenvector U s x (· ∈ W)
def Kw {ι : Qb →+* ℂ_[l]} (P : Pc ι) (π : TripodTowerAut l) : Prop := ∀ z, π z ∈ P.W ↔ z ∈ P.W
def IsProperNonvanishing {ι : Qb →+* ℂ_[l]} (P : Pc ι) : Prop := P.W ≠ ⊤ ∧ SenCyclotomicExtensions.pv P (tM l a3) ≠ 0
structure PlaneMatrixData (X : F4 E e) (U : TripodTowerAut l → NodeMatrixFamily l 3) (ρ : PruferNode l 2 → MarkedLineTower l a3) (V : TripodTowerAut l → NodeMatrixFamily l 2) : Prop where
  roots₂ : Rts (q3 l) ρ
  eq : ∀ π σ, Og E e π σ → (∀ i j, IsIwasawaFunction₂ E fun x => V π x i j) ∧
    (∀ x, (of ![![1, 0], X.d (X.γ 1) (pl x)])ᵀ * V π x = U π (pl x) * (of ![![1, 0], X.d (X.γ 1) (pl x)])ᵀ.map σ) ∧
    (∀ π' σ', Og E e π' σ' → ∀ x, V (π * π') x = V π x * (V π' x).map σ) ∧
    ∀ κ y, IsKummerCharacter₄ e ρ π κ → ∃ b ≠ (0 : ℂ_[l]), V π ![y, 0] = b • !![E.1 (κ ![y, 0]), 0; 0, 1] ∧ (σ = 1 → b = 1)
def IsCongruentToOneMatrix (E : PruferCharEmbedding l) (A N : NodeMatrixFamily l 2) : Prop := (∀ i j, IsIwasawaFunction₂ E fun x => N x i j) ∧ ∀ x, A x = 1 + S E (x 1) • N x
end D
def H1 : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) (ι : Qb →+* ℂ_[l]) (e : PruferGroup l → Qb) (X : F4 E e) (U : TripodTowerAut l → NodeMatrixFamily l 3), IsOddPrimeMatrixDatum ι X U → ∀ S s, IsUnramifiedWithFrobeniusPoints S s → H0 fun σ => U (sg s (rs ι σ))
def OddPrimeMatrixDatumProposition : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) (ι : Qb →+* ℂ_[l]) (e : PruferGroup l → Qb) (X : F4 E e) (U : TripodTowerAut l → NodeMatrixFamily l 3), IsOddPrimeMatrixDatum ι X U → ∀ S s P s₀ Y, IsUnramifiedWithFrobeniusPoints S s → Lc ι E U s P s₀ Y →
  ∀ᶠ j in atTop, ∀ᶠ y in cofinite, NoOpenCommonEigenvector U s (pl (mb j y)) → IsProperNonvanishing P ∧ ∃ W : Subgroup AbsoluteGaloisGroupRat₃, IsOpen (W : Set AbsoluteGaloisGroupRat₃) ∧
    ∀ g ∈ W, ∀ π, ActsOnConstantsAs π g → Kw P π → Y (pl (mb j y)) * U (sg s g) (pl (mb j y)) = U π (pl (mb j y)) * Y (pl (mb j y))
def T1 : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) (ι : Qb →+* ℂ_[l]) (e : PruferGroup l → Qb) (X : F4 E e) (U : TripodTowerAut l → NodeMatrixFamily l 3), IsOddPrimeMatrixDatum ι X U → ∀ S s ρ V, IsUnramifiedWithFrobeniusPoints S s → PlaneMatrixData X U ρ V → HoldsInfinitelyOftenAtLevels (fun x => HasCommonEigenvector U s (pl x) (FixesPrimePowerRootsOfUnity l)) →
  (∃ a : ℕ → MarkedLineTower l a3, a 0 = tM l a3 ∧ ∀ i, a (i + 1) ^ l = a i ∧ ∀ g, sg s g (a i) = a i) ∧ ∃ (c c' : ℚ_[l]) (η : PruferGroup l →+ PruferGroup l),
    ∀ g N y, FixesPrimePowerRootsOfUnity l g → IsCongruentToOneMatrix E (V (sg s g)) N → N ![y, 0] 0 0 - N ![y, 0] 1 1 =
      algebraMap _ _ c * E.1 (η y) * N ![y, 0] 1 0 + algebraMap _ _ c' / E.1 (η y) * N ![y, 0] 0 1
end PadicSections.G.ProLSectionsOverRationals
