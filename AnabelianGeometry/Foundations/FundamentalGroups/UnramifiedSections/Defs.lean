import Mathlib
import AnabelianGeometry.Foundations.Statements.ArtinSchreierPicard.IndexTwoSplitting
noncomputable section
open Classical Matrix Filter
namespace PadicSections.G.UnramifiedSectionData
open PadicSections.B PadicSections.G.SectionDatumSenTheory PadicSections.G.HR
open PadicSections.G.ProLSectionsOverRationals (AbsoluteGaloisGroupRat₃ IsOddPrimeMatrixDatum ActsOnConstantsAs Kw IsProperNonvanishing IsPrimePowerRootOfCoordinate rs sg IsUnramifiedWithFrobeniusPoints OddPrimeMatrixDatumProposition)
open PadicSections.G.ArtinSchreierPicard (M2 PicardTorsionBasis PicardTorsionPairMatrix GenericFamilyMember IsNormalizedRankTwoRep ActsOnRootsOfUnityBySign FixesBaseScalesFibre IsCompatibleWithReduction OnK Fx rc Gd IsPotentiallyModular IsTwistedFamilyMember ModularLocalMapConsequence nd LadicAlgClosure₂ jl hh)
section D
variable {l : ℕ} [Fact l.Prime] {ι : SectionDatumSenTheory.Qb →+* ℂ_[l]}
structure Sk (U : TripodTowerAut l → NodeMatrixFamily l 3) (W₀ : Subgroup AbsoluteGaloisGroupRat₃) (S : Set (ValuationSubring ℚ)) (s : AbsoluteGaloisGroupRat₃ → TripodTowerAut l) : Prop where
  bs : TwoAdicTraceWeights.IsOpenContainingConjugations W₀ ∧ S.Finite ∧ Fin0.ContainsPlacesOverPrime l S
  sc : (∀ g ∈ W₀, ActsOnConstantsAs (s g) g ∧ ∀ h ∈ W₀, s (g * h) = s g * s h) ∧ ∀ z, IsOpen {g | g ∈ W₀ ∧ s g z = z}
  un : ∀ g ∈ W₀, ∀ u, HE.InertAt g u → UnramifiedTowerFamily.Off S u → U (s g) = 1
  pt : ∀ (p f : ℕ), ∀ g ∈ W₀, ∀ u, p.Prime → UnramifiedTowerFamily.Off S u → HE.Fr p g u f → ∃ (a : Fin0.TripodPairGroup ℚ l) (V : ValuationSubring (Fin0.TM ℚ l)) (x : SectionDatumSenTheory.Qb), ∃ i ∈ W₀,
    HE.InertAt i u ∧ s g = ProLSectionsOverRationals.pi a * s i ∧ TwoAdicTowerPoints.LiesOverResiduePoint l u V x ∧ Fin0.PreservesValuationSubring a V
structure LocalPositionData (E : PruferCharEmbedding l) (U : TripodTowerAut l → NodeMatrixFamily l 3) (W₀ : Subgroup AbsoluteGaloisGroupRat₃) (s : AbsoluteGaloisGroupRat₃ → TripodTowerAut l) (k : FinitePadicSubfield l) (P : Pc ι) (s₀ : Au l → TripodTowerAut l) (Y : NodeMatrixFamily l 3) : Prop where
  pos : tM l a3 ∈ P.W ∧ SenCyclotomicExtensions.pv P (tM l a3) ≠ 1 ∧ Sec ι k s₀ ∧ ∃ σ, IsIsometryFixingField k σ ∧ chi σ = -1
  kp : ∀ σ, IsIsometryFixingField k σ → rs ι σ ∈ W₀ ∧ Kq P P (s₀ σ) σ ∧ (∀ x, IsPrimePowerRootOfCoordinate x → s₀ σ x = s (rs ι σ) x) ∧ ∀ x, Y x * U (s (rs ι σ)) x = U (s₀ σ) x * (Y x).map σ
  one : (∀ i j, IsIwasawaFunction₂ E fun x => Y x i j) ∧ ∀ x, (Y x).det = 1
def NoStableLineOnOpenSubgroups (U : TripodTowerAut l → NodeMatrixFamily l 3) (s : AbsoluteGaloisGroupRat₃ → TripodTowerAut l) (x : PruferNode l 3) : Prop := ∀ W : Subgroup AbsoluteGaloisGroupRat₃, IsOpen (W : Set AbsoluteGaloisGroupRat₃) →
  ∀ v : Fin 2 → ℂ_[l], v ≠ 0 → ∃ g ∈ W, ∀ c : ℂ_[l], U (s g) x *ᵥ v ≠ c • v
structure UnramifiedSectionMatrixData (k : FinitePadicSubfield l) (P : Pc ι) (O : ValuationSubring RatFuncAlgebraicClosure₄) (r : O →+* LadicAlgClosure₂ l) (x : O) (i : SectionDatumSenTheory.Qb →+* LadicAlgClosure₂ l) : Prop where
  rd : ArtinSchreierPicard.IsReductionOfClosedFields O r ∧ x.1 = xO ∧ jl l (r x) ∈ k.1 ∧ r x ≠ 1 ∧ (jl l).comp i = ι
  liesOverUnramified : (∀ z : MarkedLineTower l a3, (z : RatFuncAlgebraicClosure₄) ∈ O ↔ z ∈ P.W) ∧ ∀ (z : P.W) (c : O), c.1 = (z.1 : RatFuncAlgebraicClosure₄) → jl l (r c) = P.f z
structure AuxiliaryMatrixData (U : TripodTowerAut l → NodeMatrixFamily l 3) (s : AbsoluteGaloisGroupRat₃ → TripodTowerAut l) (Y : M2 l) (O : ValuationSubring RatFuncAlgebraicClosure₄) (r : O →+* LadicAlgClosure₂ l) (x : O) (i : SectionDatumSenTheory.Qb →+* LadicAlgClosure₂ l) (j m : ℕ) (y : PruferGroup l)
    {F' : Type} [Field F'] [Algebra (LadicAlgClosure₂ l) F'] (z w : F') (T : PicardTorsionBasis l (LadicAlgClosure₂ l) F') (A : PicardTorsionPairMatrix T) : Prop where
  cv : ArtinSchreierPicard.Cv l j m (r x) z w ∧ addOrderOf y = l ^ m ∧ A ≠ 0 ∧ Y.det = 1 ∧ U (s 1) = 1 ∧
    ∃ (ζ : ConstantPreservingAut₃ (LadicAlgClosure₂ l) F') (ξ : LadicAlgClosure₂ l) (θ : ℂ_[l]), FixesBaseScalesFibre z w ζ 1 ξ ∧ IsPrimitiveRoot ξ (l ^ m) ∧ θ ≠ 1 ∧ T.m ζ * A = θ • A
  pt : ∀ π (h : AbsoluteGaloisGroupRat₃) g g' t, ActsOnConstantsAs π h → ActsOnRootsOfUnityBySign (l ^ m) h 1 → ArtinSchreierPicard.ExtendsTowerAut g π → IsCompatibleWithReduction O r g g' → FixesBaseScalesFibre z w t g' 1 → T.m t * (A * Yᵀ) * (U π (nd j y))ᵀ = A * Yᵀ
  gl : ∃ (J : Finset F') (W : Subgroup AbsoluteGaloisGroupRat₃), IsOpen (W : Set AbsoluteGaloisGroupRat₃) ∧ ∀ h ∈ W, ActsOnConstantsAs (s h) h ∧
    ∀ g' t, ArtinSchreierPicard.IsAutOverGaloisElement i g' h → OnK t g' → Fx J t → T.m t * A * (U (s h) (nd j y))ᵀ = A
end D
def R4 : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) (ι : SectionDatumSenTheory.Qb →+* ℂ_[l]) (e : PruferGroup l → SectionDatumSenTheory.Qb) (X : F4 E e) (U : TripodTowerAut l → NodeMatrixFamily l 3), IsOddPrimeMatrixDatum ι X U →
  ∀ (j m : ℕ) (y : PruferGroup l) (F : Type) [Field F] [Algebra RatFuncAlgebraicClosure₄ F] (G : GenericFamilyMember X j m y F) (W₀ : Subgroup AbsoluteGaloisGroupRat₃) (S : Set (ValuationSubring ℚ)) (s : AbsoluteGaloisGroupRat₃ → TripodTowerAut l)
    (ϱ : MarkedLineTower l a3) (R : TripodTowerAut l → M2 l) (c : MarkedLineTower l a3 → ℂ_[l]), Sk U W₀ S s → IsNormalizedRankTwoRep G U ϱ R c →
  PrimeExponentGaloisCohomology.M2 l → ∀ (b : ℕ) (θ : ℂ_[l]), NoStableLineOnOpenSubgroups U s (nd j y) → IsPrimitiveRoot θ (l ^ m) → ∃ (W : Subgroup AbsoluteGaloisGroupRat₃) (r : W →* GL (Fin 2) (LadicAlgClosure₂ l)),
    (∀ g ∈ W₀, ∀ ε, ActsOnRootsOfUnityBySign (l ^ m) g ε → g ∈ W ∧ rc r g = ((ε : ℤ) ^ b) • R (s g)) ∧ Gd W S r θ ∧ Gd W S r (θ + θ⁻¹) ∧ IsPotentiallyModular W r
def E1 : Prop := ModularLocalMapConsequence → ∀ (l : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) (ι : SectionDatumSenTheory.Qb →+* ℂ_[l]) (e : PruferGroup l → SectionDatumSenTheory.Qb) (X : F4 E e) (U : TripodTowerAut l → NodeMatrixFamily l 3), IsOddPrimeMatrixDatum ι X U →
  PrimeExponentGaloisCohomology.M2 l → ∀ W₀ S s k (P : Pc ι) s₀ Y O r x i, Sk U W₀ S s → LocalPositionData E U W₀ s k P s₀ Y → UnramifiedSectionMatrixData k P O r x i → ∀ᶠ j in atTop, ∀ᶠ m in atTop, ∀ y, addOrderOf y = l ^ m →
    NoStableLineOnOpenSubgroups U s (nd j y) → ∃ (F' : Type) (_ : Field F') (_ : Algebra (LadicAlgClosure₂ l) F') (z w : F') (T : PicardTorsionBasis l (LadicAlgClosure₂ l) F') (A : PicardTorsionPairMatrix T), AuxiliaryMatrixData U s (Y (nd j y)) O r x i j m y z w T A
end PadicSections.G.UnramifiedSectionData
