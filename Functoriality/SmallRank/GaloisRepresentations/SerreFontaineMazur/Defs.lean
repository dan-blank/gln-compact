import Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.GoodModelTransport
import Functoriality.SmallRank.EllipticCurves.TateModule.TorsionFields
import Functoriality.SmallRank.GaloisRepresentations.HilbertBaseChange.UltrametricIntegers
import Functoriality.SmallRank.GaloisRepresentations.Patching.DefiniteUnitaryForms
import Functoriality.SmallRank.EllipticCurves.TateModule.WeierstrassScheme
import Functoriality.SmallRank.GaloisRepresentations.PolarisedDeformations.Statement
import Functoriality.SmallRank.GaloisRepresentations.LiftingRings.FontaineLaffailleStatements
import Functoriality.SmallRank.PadicHodgeTheory.CrystallineLiftingRings.Statement
import Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.AnalyticCurves
import Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.TameRelation
import Functoriality.SmallRank.Algebra.PatchingAlgebra.Defs
import Functoriality.SmallRank.GaloisRepresentations.TameLiftingRings.LocalGaloisGroupStructure
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)
open PolarisedDeformation (Sph UnramifiedWithFrobeniusCharpoly)
open EllipticTateModule (IsOpenKernelHom ez um IsEllipticCurveOver GoodAt TorIso Cen E₁ IsValuationRingOf SplC)
noncomputable section
namespace TotallyRealModularity
variable {l : ℕ} [Fact l.Prime]
def eb (l : ℕ) [Fact l.Prime] (g : G) : ZMod l := (um l (ez l g) : (ZMod l)ˣ)
structure IsBigResidualCyclotomicDet (F : Fld) (r : Rep 2 (ZMod l)) : Prop where
  fz : IsOpenKernelHom (Gal F) r
  det : ∀ g ∈ Gal F, (r g).val.det = eb l g
  full : ∀ s : GL (Fin 2) (ZMod l), s.val.det = 1 → ∃ g ∈ Gal F, r g = s
def DualRed (H : Subgroup G) (R : Rep 2 (Ol l)) (r : Rep 2 (ZMod l)) : Prop := ∃ (i : ZMod l →+* kl l) (X : GL (Fin 2) (kl l)),
  ∀ g ∈ H, (red R g).val = X.val * (((r g)⁻¹.val)ᵀ).map i * X⁻¹.val
def IsOrdinaryDistinguished (F : Fld) (P : Ideal Zb) (r : Rep 2 (ZMod l)) : Prop := ∃ X : GL (Fin 2) (ZMod l),
  (∀ g ∈ loc F P, (X * r g * X⁻¹).val 1 0 = 0) ∧ (∀ g ∈ Ine P ⊓ Gal F, (X * r g * X⁻¹).val 1 1 = 1) ∧
  ∃ g ∈ loc F P, (X * r g * X⁻¹).val 1 1 ^ 2 ≠ 1
def Peu (F : Fld) (P : Ideal Zb) (r : Rep 2 (ZMod l)) : Prop := ∃ (X : GL (Fin 2) (ZMod l)) (ζ y : Qb),
  IsPrimitiveRoot ζ l ∧ (∀ g ∈ loc F P, g (y ^ l) = y ^ l) ∧ (∀ O, IsValuationRingOf O P → (y ^ l - 1) / l ∈ O) ∧
  ∀ g ∈ loc F P, ∃ κ : ℕ, g y = ζ ^ κ * y ∧ (X * r g * X⁻¹).val = !![eb l g, (κ : ZMod l); 0, 1]
def UnramifiedLiftingStep : Prop := ∃ C : ℕ, ∀ (l : ℕ) [Fact l.Prime] (K E₀ : Fld) [NumberField K] (ι : Ql l ≃+* ℂ) (U : Set (Ideal Zb))
  (π' : Cusp K (Fin 2)) (R : Rep 2 (Ol l)), IsAdmissibleBasePair K E₀ → C < l → UnramIn l K → SplC l E₀ → IsAuxiliaryLevelSet l K E₀ U → ModularityLiftingTarget K E₀ U R →
  Lev U π' → HeckeCongruentAlmostEverywhere ι π' (red R) → ∃ π : Cusp K (Fin 2), Lev U π ∧
    ∀ P hP, P ∉ U → (l : Zb) ∉ P → Dec P ≤ Gal E₀ → UnramifiedWithFrobeniusCharpoly ι K P R (hp2 π P hP)
def CurveA : Prop := ∃ C : ℕ, ∀ (l : ℕ) [Fact l.Prime], C < l → ∃ N : Fld, FiniteDimensional ℚ N ∧ UnramIn l N ∧
  ∀ (F : Fld) (r : Rep 2 (ZMod l)) (S : Finset (Ideal Zb)), TR F → UnramIn l F → IsOpenKernelHom (Gal F) r →
  (∀ g ∈ Gal F, (r g).val.det = eb l g) →
  (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → loc F P ≤ Gal N ∧ Peu F P r) →
  (∀ P ∈ S, P.IsMaximal ∧ (l : Zb) ∉ P ∧ (2 : Zb) ∉ P ∧ TorIso F (loc F P) E₁ r ∧ Cen (loc F P) r) →
  ∃ (F' : Fld) (A : WeierstrassCurve Qb), GalOver F F' ∧ TR F' ∧ IsEllipticCurveOver F' A ∧ TorIso F' (Gal F') A r ∧
    (∀ P ∈ S, ∀ g ∈ Gal F, loc F (g • P) ≤ Gal F' ∧ ∃ a, GoodAt F' A (g • P) a) ∧
    ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → loc F P ≤ Gal F' ∧ ∃ a, GoodAt F' A P a
def ShapeO : Prop := ∀ (l : ℕ) [Fact l.Prime] (F : Fld) (P : Ideal Zb) (r : Rep 2 (ZMod l)), l ≠ 2 → FiniteDimensional ℚ F →
  P.IsMaximal → (l : Zb) ∈ P → Dec P ≤ Gal F → IsOpenKernelHom (loc F P) r → (∀ g ∈ loc F P, (r g).val.det = eb l g) → IsOrdinaryDistinguished F P r →
  ∃ N : Fld, FiniteDimensional ℚ N ∧ UnramIn l N ∧ ∀ K : Fld, F ≤ K → FiniteDimensional ℚ K → Ine P ≤ Gal K →
    loc K P ≤ Gal N → Peu K P r
structure CrystallineLiftDatum (F : Fld) (R : Rep 2 (Ol l)) (r : Rep 2 (ZMod l)) : Prop where
  rep : IsRep (Gal F) R
  fin : ∃ B : Finset ℕ, ∀ P : Ideal Zb, P.IsMaximal → Off B P → Unram F P R
  det : ∀ g ∈ Gal F, eps l g * (gen R g).val.det = 1
  box : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → TameTaylorWilesSystems.Box 2 1 F P R
  res : IsBigResidualCyclotomicDet F r
  dual : DualRed (Gal F) R r
def IsPotentiallyPeuRamifiee (F : Fld) (r : Rep 2 (ZMod l)) : Prop := ∃ N : Fld, FiniteDimensional ℚ N ∧ UnramIn l N ∧
  ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → ∀ K : Fld, F ≤ K → FiniteDimensional ℚ K → Ine P ≤ Gal K →
    loc K P ≤ Gal N → Peu K P r
def IsModularWeightTwo {F : Fld} [NumberField F] (ι : Ql l ≃+* ℂ) (R : Rep 2 (Ol l)) : Prop := ∃ π : Cusp F (Fin 2), W2 π ∧
  ∃ B : Finset ℕ, ∀ P hP, Off B P → Sph π P ∧ UnramifiedWithFrobeniusCharpoly ι F P R (hp2 π P hP)
def FontaineMazurRankTwo₂ : Prop := ∃ C : ℕ, ∀ (l : ℕ) [Fact l.Prime] (F : Fld) [NumberField F] (ι : Ql l ≃+* ℂ) (R : Rep 2 (Ol l))
  (r : Rep 2 (ZMod l)), TR F → C < l → UnramIn l F → CrystallineLiftDatum F R r → IsPotentiallyPeuRamifiee F r → IsModularWeightTwo (F := F) ι R
def OrdBox : Prop := ∃ C : ℕ, ∀ (l : ℕ) [Fact l.Prime] (F : Fld) (P : Ideal Zb) (R : Rep 2 (Ol l)), C < l →
  FiniteDimensional ℚ F → P.IsMaximal → (l : Zb) ∈ P → Dec P ≤ Gal F → IsRep (loc F P) R →
  (∀ g ∈ loc F P, eps l g * (gen R g).val.det = 1) →
  (∃ X : GL (Fin 2) (Ql l), (∀ g ∈ loc F P, (X * gen R g * X⁻¹).val 1 0 = 0) ∧
    (∀ g ∈ Ine P ⊓ Gal F, (X * gen R g * X⁻¹).val 0 0 = 1) ∧
    ∃ g ∈ loc F P, ¬ ‖(X * gen R g * X⁻¹).val 0 0 ^ 2 - 1‖ < 1) → TameTaylorWilesSystems.Box 2 1 F P R
end TotallyRealModularity
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial Filter
open AutomorphicRepresentationsGL (Cusp Hecke)
open PolarisedDeformation (pt Sph HasIwahoriFixedVector UnramifiedWithFrobeniusCharpoly Big)
open EllipticTateModule (IsOpenKernelHom ez um IsEllipticCurveOver GoodAt TorIso Cen E₁ SplC IsComplexConjugation₄ tf)
open AutomorphicTensorProduct (Isob CF cf WBC IsWeakAutomorphicInduction twI)
noncomputable section
namespace TotallyRealModularity
variable {l : ℕ} [Fact l.Prime]
structure PotentialModularityDatum (ι : Ql l ≃+* ℂ) (F K E₀ : Fld) [NumberField K] (U : Set (Ideal Zb)) (r : Rep 2 (ZMod l))
    (π : Cusp K (Fin 2)) : Prop where
  gal : GalOver F K
  bs : IsAdmissibleBasePair K E₀
  unr : UnramIn l K
  spl : SplC l E₀
  lv : IsAuxiliaryLevelSet l K E₀ U
  lev : Lev U π
  cg : ∀ R : Rep 2 (Ol l), DualRed (Gal K) R r → HeckeCongruentAlmostEverywhere ι π (red R)
  triv : ∀ P ∈ U, ∀ g ∈ loc K P, r g = 1
  out : ∀ P : Ideal Zb, P.IsMaximal → P ∉ U → (l : Zb) ∉ P → Unram K P r
def ResidualPotentialModularityTotallyReal : Prop := ∃ C : ℕ, ∀ (l : ℕ) [Fact l.Prime] (F N₀ X : Fld) (ι : Ql l ≃+* ℂ) (r : Rep 2 (ZMod l)) (B₀ : Finset ℕ),
  TR F → C < l → UnramIn l F → IsBigResidualCyclotomicDet F r → IsPotentiallyPeuRamifiee F r → l ∉ B₀ → FiniteDimensional ℚ N₀ → FiniteDimensional ℚ X →
  GalOver F X → ∃ (K E₀ : Fld) (_ : NumberField K) (U : Set (Ideal Zb)) (π : Cusp K (Fin 2)), PotentialModularityDatum ι F K E₀ U r π ∧
    (∀ P : Ideal Zb, P.IsMaximal → ¬ Off B₀ P → P ∈ U) ∧ (∀ P ∈ U, loc K P ≤ Gal N₀) ∧
    ∃ B : Fld, SolStep F B ∧ TR B ∧ B ≤ K ∧ B ≤ X ∧ LinearlyDisjointFromGalois B (K ⊔ E₀) X
def IwahoriLevelBaseChange : Prop := ∀ (k : Fld) [NumberField k] [IsTotallyReal k] (π₀ : Cusp k (Fin 2)), W2 π₀ → ∃ N : Fld,
  FiniteDimensional ℚ N ∧ ∀ (K : Fld) [NumberField K] [IsTotallyReal K] (h : k ≤ K), ∃ π : Cusp K (Fin 2), W2 π ∧
    WBC h {cf π₀ two_pos} {cf π two_pos} ∧ ∀ P : Ideal Zb, P.IsMaximal → (Sph π₀ P → Sph π P) ∧
      (Ine P ⊓ Gal K ≤ Gal N → HasIwahoriFixedVector π P)
def UnramifiedExtensionKeepsSLTwo : Prop := ∀ (l : ℕ) [Fact l.Prime] (F L : Fld) (r : Rep 2 (ZMod l)), 5 ≤ l → FiniteDimensional ℚ L → GalOver F L →
  UnramIn l L → IsBigResidualCyclotomicDet F r → IsBigResidualCyclotomicDet L r ∧ (∀ s : GL (Fin 2) (ZMod l), s.val.det = 1 → ∃ g ∈ Gal L ⊓ Gal (cyc l), r g = s) ∧
    ∃ g ∈ Gal L, eb l g = -1 ∧ (r g).val.trace = 0
def AdequacyOfBigResidualImage : Prop := ∃ C : ℕ, ∀ (l : ℕ) [Fact l.Prime] (L : Fld) (R : Rep 2 (Ol l)) (r : Rep 2 (ZMod l)), C < l →
  IsBigResidualCyclotomicDet L r → DualRed (Gal L) R r → Big L (red R) ∧ Irr (Gal L) (red R)
def SplitAbsorbingFieldTower : Prop := ∀ (l : ℕ) (F F' N₀ : Fld) (S U : Set (Ideal Zb)) (B : Finset ℕ), l.Prime → l ≠ 2 → TR F' →
  GalOver F F' → UnramIn l F' → FiniteDimensional ℚ N₀ → Disjoint S U →
  (∀ P ∈ S ∪ U, P.IsMaximal ∧ (l : Zb) ∉ P ∧ ¬ Off B P) → (∀ P ∈ S, ∀ g ∈ Gal F, g • P ∈ S) →
  (∀ P ∈ U, ∀ g ∈ Gal F, g • P ∈ U) → (∀ P ∈ S, Dec P ≤ Gal F') →
  ∃ K E₀ : Fld, GalOver F K ∧ F' ≤ K ∧ IsAdmissibleBasePair K E₀ ∧ UnramIn l K ∧ SplC l E₀ ∧ (∀ P ∈ S, Dec P ≤ Gal (K ⊔ E₀)) ∧
    ∀ P ∈ U, loc K P ≤ Gal N₀ ⊓ Gal E₀
def IntersectionSolubleTotallyReal₂ : Prop := ∀ (l : ℕ) [Fact l.Prime] (F F₁ T L X : Fld) (r : Rep 2 (ZMod l)), 5 ≤ l → TR F → SolStep F F₁ →
  SolStep F T → FiniteDimensional ℚ L → FiniteDimensional ℚ X → GalOver F L → GalOver F X → IsBigResidualCyclotomicDet F r → IsBigResidualCyclotomicDet L r →
  (∀ g ∈ Gal F₁ ⊓ Gal T, r g = 1 → ∃ h ∈ Gal L, h⁻¹ * g ∈ Gal X) → (∀ c, IsComplexConjugation₄ c → ∃ h ∈ Gal L, h⁻¹ * c ∈ Gal X) →
  ∃ B : Fld, SolStep F B ∧ TR B ∧ B ≤ L ∧ B ≤ X ∧ LinearlyDisjointFromGalois B L X
def CMCurveTorsionFieldSoluble : Prop := ∀ (l : ℕ) [Fact l.Prime] (F : Fld), l ≠ 2 → TR F → SolStep F (tf F E₁ l) ∧
  ∀ (r : Rep 2 (ZMod l)) (P : Ideal Zb) (φ c : G), IsOpenKernelHom (Gal F) r → (∀ g ∈ Gal F, (r g).val.det = eb l g) → P.IsMaximal →
    (l : Zb) ∉ P → (2 : Zb) ∉ P → Unram F P r → IsFrob F P φ → (c = 1 ∨ IsComplexConjugation₄ c) → c⁻¹ * φ ∈ Gal (tf F E₁ l) → r φ = r c →
    TorIso F (loc F P) E₁ r ∧ Cen (loc F P) r
def AtS {K : Fld} [NumberField K] (ι : Ql l ≃+* ℂ) (E₀ : Fld) (π : Cusp K (Fin 2)) (R : Rep 2 (Ol l)) : Prop :=
  ∃ B : Finset ℕ, ∀ P hP, Off B P → Dec P ≤ Gal E₀ → Sph π P ∧ UnramifiedWithFrobeniusCharpoly ι K P R (hp2 π P hP)
def PotentialModularityOfLift₂ : Prop := ∃ C : ℕ, ∀ (l : ℕ) [Fact l.Prime] (F X : Fld) (ι : Ql l ≃+* ℂ) (R : Rep 2 (Ol l)) (r : Rep 2 (ZMod l)),
  TR F → C < l → UnramIn l F → CrystallineLiftDatum F R r → IsPotentiallyPeuRamifiee F r → FiniteDimensional ℚ X → GalOver F X →
  ∃ (K E₀ : Fld) (_ : NumberField K) (π : Cusp K (Fin 2)), GalOver F K ∧ TR K ∧ ImaginaryQuadratic E₀ ∧ UnramIn l (K ⊔ E₀) ∧ W2 π ∧
    AtS ι E₀ π R ∧ ∃ B : Fld, SolStep F B ∧ TR B ∧ B ≤ K ∧ B ≤ X ∧ LinearlyDisjointFromGalois B (K ⊔ E₀) X
def PotentialModularityImplication : Prop := ResidualPotentialModularityTotallyReal → UnramifiedLiftingStep → RankTwoModularityLifting.AutomaticUnipotence → UnramifiedExtensionKeepsSLTwo → AdequacyOfBigResidualImage → PotentialModularityOfLift₂
def DisjointFieldsGaloisDescent : Prop := ∀ (l : ℕ) [Fact l.Prime] (B K₁ K₂ E E' : Fld) [NumberField B] [NumberField K₁] [NumberField K₂]
  (ι : Ql l ≃+* ℂ) (R : Rep 2 (Ol l)) (π₁ : Cusp K₁ (Fin 2)) (π₂ : Cusp K₂ (Fin 2)), TR B → TR K₁ → TR K₂ → ImaginaryQuadratic E → ImaginaryQuadratic E' →
  GalOver B K₁ → GalOver B K₂ → LinearlyDisjointFromGalois B (K₂ ⊔ E') (K₁ ⊔ E) → IsRep (Gal B) R →
  (∃ S : Finset ℕ, ∀ P : Ideal Zb, P.IsMaximal → Off S P → Unram B P R) →
  (∀ g ∈ Gal B, eps l g * (gen R g).val.det = 1) → Irr (Gal (K₁ ⊔ E ⊔ (K₂ ⊔ E'))) (red R) →
  W2 π₁ → W2 π₂ → AtS ι E π₁ R → AtS ι E' π₂ R → IsModularWeightTwo (F := B) ι R
def AuxiliaryImplication : Prop := HilbertGaloisRepresentation.WeightTwoHilbertGaloisRepExists → TotallyRealFunctoriality.WeakInductionRealOrCM → BcX → CuspCM → Pair → Mem → ExactnessAtSplitPlacesAndInfinity → CentralCharacterFromSatake → DisjointFieldsGaloisDescent
def CyclicDescentTotallyReal : Prop := ∀ (k K : Fld) [NumberField k] [IsTotallyReal k] [NumberField K] [IsTotallyReal K] (g : GalOver k K)
  (π : Cusp K (Fin 2)) (t : Ideal Zb → ℂ), (k.relfinrank K).Prime → QuaternionJacquetLanglands.IsWeightTwo π → (∀ x ∈ Gal k, ∀ P, t (x • P) = t P) →
  AlmostAllDegreeOnePlaces K (fun P hP => (sI {cf π two_pos} P hP).sum = t P) →
  ∃ ρ : Cusp k (Fin 2), QuaternionJacquetLanglands.IsWeightTwo ρ ∧ WBC g.1 {cf ρ two_pos} {cf π two_pos}
def CycDOf : Prop := TotallyRealAndCMFunctoriality.FunctorialityTheorems → TotallyRealFunctoriality.WeakInductionRealOrCM → TotallyRealFunctoriality.WeakBaseChangeRealOrCM → CyclicBaseChange.Adj → CyclicBaseChange.BcF → TrEq → BaseChangeInductionTraces → CyclicDescentTotallyReal
def SolubleDescentTotallyReal : Prop := ∀ (l : ℕ) [Fact l.Prime] (F B : Fld) [NumberField F] [NumberField B] (ι : Ql l ≃+* ℂ) (R : Rep 2 (Ol l)),
  TR F → TR B → SolStep F B → IsRep (Gal F) R → (∃ S : Finset ℕ, ∀ P : Ideal Zb, P.IsMaximal → Off S P → Unram F P R) →
  (∀ g ∈ Gal F, eps l g * (gen R g).val.det = 1) → Irr (Gal B) (red R) → IsModularWeightTwo (F := B) ι R → IsModularWeightTwo (F := F) ι R
def SolDOf : Prop := HilbertGaloisRepresentation.WeightTwoHilbertGaloisRepExists → CyclicDescentTotallyReal → CentralCharacterFromSatake → SolubleDescentTotallyReal
def ResidualPotModularityImplication : Prop := CurveA → ModularityTotallyRealSubfields → IwahoriLevelBaseChange → UnramifiedExtensionKeepsSLTwo → SplitAbsorbingFieldTower → IntersectionSolubleTotallyReal₂ → CMCurveTorsionFieldSoluble → ChebotarevDegreeOne₂ → GoodModelsExist → ResidualPotentialModularityTotallyReal
def FontaineMazurUnramifiedImplication : Prop := PotentialModularityOfLift₂ → DisjointFieldsGaloisDescent → SolubleDescentTotallyReal → UnramifiedExtensionKeepsSLTwo → AdequacyOfBigResidualImage → FontaineMazurRankTwo₂
end TotallyRealModularity
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Module
open PolarisedDeformation (integralCyclotomicChar One AreUniversalLocalLifts Cls Pt V van IsGeometricallyIrreducibleSet quotientKrullDim lam loI IsCop Ad Lim Big)
open AutomorphicRepresentationsGL (Cusp)
open EllipticTateModule (IsOpenKernelHom SplC)
noncomputable section
namespace TotallyRealModularity.KhareWintenbergerLifts
variable {l : ℕ} [Fact l.Prime]
def Det (E : Cf l) (H : Subgroup G) {A : Type} [CommRing A] [Algebra (OE E) A] (r : Rep 2 A) : Prop :=
  ∀ g ∈ H, algebraMap _ A (integralCyclotomicChar E g) * (r g).val.det = 1
def dI {E : Cf l} (H : Subgroup G) (R : CompleteNoetherianLocalAlgebra E) (ρ : Rep 2 R.R) : Ideal R.R :=
  Ideal.span {x | ∃ g ∈ H, x = algebraMap _ R.R (integralCyclotomicChar E g) * (ρ g).val.det - 1}
structure ResidualDeformationData (F : Fld) (T : Finset (Ideal Zb)) (E : Cf l) (ρb : Rep 2 (kl l)) : Prop where
  two : l ≠ 2
  tr : TR F
  fd : FiniteDimensional ℚ_[l] E
  reps : PolarisedDeformation.GreenbergWilesCohomology.Reps F T
  ne : T.Nonempty
  ell : ∀ P : Ideal Zb, P.IsMaximal → PolarisedDeformation.GreenbergWilesCohomology.Out F T P → (l : Zb) ∉ P
  ovr : Over E (Gal F) ρb
  det : ∀ g ∈ Gal F, rs E (integralCyclotomicChar E g) * (ρb g).val.det = 1
  unr : ∀ P : Ideal Zb, P.IsMaximal → PolarisedDeformation.GreenbergWilesCohomology.Out F T P → Unram F P ρb
  irr : Irr (Gal F ⊓ Gal (cyc l)) ρb
variable {E : Cf l}
structure FixedDeterminantLift (F : Fld) (T : Finset (Ideal Zb)) (ρb : Rep 2 (kl l)) (A : CompleteNoetherianLocalAlgebra E) (r : Rep 2 A.R) : Prop where
  lift : IsLift E (Gal F) ρb (maximalIdeal A.R) r
  det : Det E (Gal F) r
  unr : ∀ P : Ideal Zb, P.IsMaximal → PolarisedDeformation.GreenbergWilesCohomology.Out F T P → Unram F P r
def IsFr (F : Fld) (T : Finset (Ideal Zb)) (ρb : Rep 2 (kl l)) (C : CompleteNoetherianLocalAlgebra E) (r : Rep 2 C.R) (γ : T → GL (Fin 2) C.R) : Prop :=
  FixedDeterminantLift F T ρb C r ∧ (∀ P, One C (γ P)) ∧ ∀ (A : CompleteNoetherianLocalAlgebra E) (σ : Rep 2 A.R) (γ' : T → GL (Fin 2) A.R), FixedDeterminantLift F T ρb A σ →
    (∀ P, One A (γ' P)) → ∃! f : C.R →ₐ[OE E] A.R, (∀ g ∈ Gal F, push (f : C.R →+* A.R) r g = σ g) ∧
      ∀ P, Matrix.GeneralLinearGroup.map (f : C.R →+* A.R) (γ P) = γ' P
abbrev M0 (k : Type) [Field k] : Type := LinearMap.ker (Matrix.traceLinearMap (Fin 2) k k)
def IsAd {F : Fld} {ρb : Rep 2 (kl l)} (D : Ad E F F ρb) (a : G → M0 D.k ≃ₗ[D.k] M0 D.k) : Prop :=
  ∀ g ∈ Gal F, ∀ X : M0 D.k, (a g X).1 = (D.ρ g).val * X.1 * (D.ρ g)⁻¹.val
def dl (i : ZMod l →+* kl l) (r : Rep 2 (ZMod l)) : Rep 2 (kl l) := fun g => Matrix.GeneralLinearGroup.map i
  ⟨((r g)⁻¹.val)ᵀ, (r g).valᵀ, by rw [← Matrix.transpose_mul]; simp, by rw [← Matrix.transpose_mul]; simp⟩
def Uni (K : Fld) (P : Ideal Zb) (σ : Rep 2 (Ol l)) : Prop := ∀ g ∈ Ine P ⊓ Gal K, ((σ g).val - 1) ^ 2 = 0
namespace T
set_option linter.unusedVariables false
set_option linter.dupNamespace false
def All (p : ∀ (l : ℕ) [Fact l.Prime] (E : Cf l), Fld → Finset (Ideal Zb) → Rep 2 (kl l) → Prop) : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) F T ρb, ResidualDeformationData F T E ρb → p l E F T ρb
def Glob : Prop := All fun _ _ E F T ρb => ∃ (C : CompleteNoetherianLocalAlgebra E) (r : _) (γ : _), IsFr F T ρb C r γ
def TraceZeroAdjointExists : Prop := All fun l _ E F T ρb => ∃ (D : Ad E F F ρb) (a a' : G → M0 D.k ≃ₗ[D.k] M0 D.k) (B : _), IsAd D a ∧
  PolarisedDeformation.GreenbergWilesCohomology.Setup l F D.k _ _ a a' B T ∧ (∀ c ∈ Gal F, PolarisedDeformation.GreenbergWilesCohomology.Conj c → PolarisedDeformation.GreenbergWilesCohomology.rk a c ≤ 1) ∧ PolarisedDeformation.GreenbergWilesCohomology.H0 F a' ⊆ {0} ∧
  finrank D.k (M0 D.k) = 3
def Pres : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (ι : Type) [Finite ι] (Rv : ι → CompleteNoetherianLocalAlgebra E) (C : CompleteNoetherianLocalAlgebra E)
  (f : ∀ v, (Rv v).R →ₐ[OE E] C.R), FiniteDimensional ℚ_[l] E → ∃ (g : ℕ) (R : CompleteNoetherianLocalAlgebra E) (f' : ∀ v, (Rv v).R →ₐ[OE E] R.R)
    (x : Fin g → R.R) (π : R.R →ₐ[OE E] C.R), IsCop Rv g R f' x ∧ Function.Surjective π ∧ (∀ v, π.comp (f' v) = f v) ∧
    RingHom.ker π ≤ maximalIdeal R.R ^ 2 ⊔ lam R ⊔ loI f' (fun _ => maximalIdeal _) ∧
    maximalIdeal C.R = loI f (fun _ => maximalIdeal _) ⊔ Ideal.span (Set.range fun i => π (x i)) ⊔ lam C
def Cnt : Prop := All fun _ _ E F T ρb => ∀ (D : Ad E F F ρb) a (Rv : T → CompleteNoetherianLocalAlgebra E) ρv (C : CompleteNoetherianLocalAlgebra E) r γ f (g : ℕ) (x : Fin g → C.R),
  IsAd D a → AreUniversalLocalLifts F ρb Rv ρv → IsFr F T ρb C r γ → Cls F ρv r γ f →
  maximalIdeal C.R = loI f (fun _ => maximalIdeal _) ⊔ Ideal.span (Set.range x) ⊔ lam C →
  finrank D.k (Submodule.span D.k (PolarisedDeformation.GreenbergWilesCohomology.FramedCocycles F a T ∅ fun _ => 0)) + T.card ≤ g
def RelationCountBound : Prop := All fun l _ E F T ρb => ∀ (D : Ad E F F ρb) a a' B (Rv : T → CompleteNoetherianLocalAlgebra E) ρv (C : CompleteNoetherianLocalAlgebra E) r γ f (g : ℕ) (R : CompleteNoetherianLocalAlgebra E)
  (f' : ∀ P, (Rv P).R →ₐ[OE E] R.R) (x : Fin g → R.R) (π : R.R →ₐ[OE E] C.R), IsAd D a →
  PolarisedDeformation.GreenbergWilesCohomology.Setup l F D.k (M0 D.k) (M0 D.k) a a' B T → (∀ c ∈ Gal F, PolarisedDeformation.GreenbergWilesCohomology.Conj c → PolarisedDeformation.GreenbergWilesCohomology.rk a c ≤ 1) → PolarisedDeformation.GreenbergWilesCohomology.H0 F a' ⊆ {0} →
  finrank D.k (M0 D.k) = 3 → AreUniversalLocalLifts F ρb Rv ρv → IsFr F T ρb C r γ → Cls F ρv r γ f → IsCop Rv g R f' x →
  Function.Surjective π → (∀ P, π.comp (f' P) = f P) →
  RingHom.ker π ≤ maximalIdeal R.R ^ 2 ⊔ lam R ⊔ loI f' (fun _ => maximalIdeal _) →
  ∃ (n : ℕ) (b : Fin n → R.R), RingHom.ker π = loI f' (fun P => dI (loc F P.1) (Rv P) (ρv P)) ⊔ Ideal.span (Set.range b) ∧
    n + 3 ≤ finrank D.k (Submodule.span D.k (PolarisedDeformation.GreenbergWilesCohomology.FramedCocycles F a T ∅ fun _ => 0)) + finrank ℚ F
def KhareWintenbergerFixedDet₂ : Prop := All fun l _ E F T ρb => ∀ (Rv : T → CompleteNoetherianLocalAlgebra E) (ρv : ∀ P, Rep 2 (Rv P).R) (Z : ∀ P, Set (Pt (Rv P))) (e : T → ℕ),
  AreUniversalLocalLifts F ρb Rv ρv → (∀ P, IsGeometricallyIrreducibleSet _ (Z P) ∧ (e P + 1 : ℕ) ≤ quotientKrullDim _ (van _ (Z P)) ∧ dI (loc F P.1) (Rv P) (ρv P) ≤ van _ (Z P)) →
  3 * T.card + finrank ℚ F ≤ ∑ P, e P →
  (∀ (A : CompleteNoetherianLocalAlgebra E) (r : Rep 2 A.R) (γ : T → GL (Fin 2) A.R) f, IsDomain A.R → (l : A.R) = 0 → FixedDeterminantLift F T ρb A r →
    (∀ P, One A (γ P)) → Cls F ρv r γ f → (∀ P, van _ (Z P) ≤ RingHom.ker (f P)) →
    ∀ g ∈ Gal F, IsIntegral (OE E) (r g).val.trace) →
  ∃ σ ∈ Lifts (Gal F) ρb, (∀ g ∈ Gal F, eps l g * (gen σ g).val.det = 1) ∧
    (∀ P : Ideal Zb, P.IsMaximal → PolarisedDeformation.GreenbergWilesCohomology.Out F T P → Unram F P σ) ∧ ∀ P : T, ∃ (γ : GL (Fin 2) (Ol l)) (y : Pt (Rv P)),
      y ∈ V _ (van _ (Z P)) ∧ IsPt (loc F P.1) (ρv P) (y : (Rv P).R →+* Ql l) (cj γ σ)
def KhareWintenbergerImplication : Prop := Glob → TraceZeroAdjointExists → Pres → Cnt → RelationCountBound → KhareWintenbergerFixedDet₂
def Retr : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (F : Fld) (P : Ideal Zb) (ρb : Rep 2 (kl l)) (R : CompleteNoetherianLocalAlgebra E) (ρ : Rep 2 R.R)
  (Z : Set (Pt R)) (e : ℕ), l ≠ 2 → FiniteDimensional ℚ F → P.IsMaximal → FiniteDimensional ℚ_[l] E →
  IsUniv E (loc F P) ρb R ρ → (∀ g ∈ loc F P, rs E (integralCyclotomicChar E g) * (ρb g).val.det = 1) → IsGeometricallyIrreducibleSet R Z → (e + 2 : ℕ) ≤ quotientKrullDim R (van R Z) →
  dI (Ine P ⊓ Gal F) R ρ ≤ van R Z → ∃ Z₀ : Set (Pt R), IsGeometricallyIrreducibleSet R Z₀ ∧ (e + 1 : ℕ) ≤ quotientKrullDim R (van R Z₀) ∧
    dI (loc F P) R ρ ≤ van R Z₀ ∧ ∀ y₀ ∈ Z₀, ∃ y ∈ Z, ∃ ψ : G → (Ol l)ˣ, IsRep (loc F P) (PolarisedDeformation.c1 ψ) ∧
      (∀ g ∈ Ine P ⊓ Gal F, ψ g = 1) ∧ ∀ g ∈ loc F P, (ρ g).val.map y₀ = ((ψ g : Ol l) : Ql l) • (ρ g).val.map y
def Fam {l : ℕ} [Fact l.Prime] {E : Cf l} (F : Fld) (P : Ideal Zb) (s : Rep 2 (ZMod l)) (R : CompleteNoetherianLocalAlgebra E) (ρ : Rep 2 R.R) : Prop :=
  ∃ Z : Set (Pt R), IsGeometricallyIrreducibleSet R Z ∧ (4 : ℕ) ≤ quotientKrullDim R (van R Z) ∧ dI (loc F P) R ρ ≤ van R Z ∧
    ∀ y ∈ Z, ∀ g ∈ Ine P ⊓ Gal F, s g = 1 → ((ρ g).val.map y - 1) ^ 2 = 0
def Loc (p : ∀ (l : ℕ) [Fact l.Prime], Fld → Ideal Zb → Rep 2 (ZMod l) → Prop) : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (F : Fld) (P : Ideal Zb) (i : ZMod l →+* kl l) (s : Rep 2 (ZMod l)) (R : CompleteNoetherianLocalAlgebra E)
    (ρ : Rep 2 R.R), 5 ≤ l → TameTaylorWilesSystems.Away l F P → FiniteDimensional ℚ_[l] E → IsOpenKernelHom (loc F P) s →
    (∀ g ∈ loc F P, eb l g * (s g).val.det = 1) → IsUniv E (loc F P) (push i s) R ρ → p l F P s → Fam F P s R ρ
def LocalCrystallineLift : Prop := ∃ C : ℕ, ∀ (l : ℕ) [Fact l.Prime] (F : Fld) (P : Ideal Zb) (i : ZMod l →+* kl l) (r : Rep 2 (ZMod l)),
  C < l → FiniteDimensional ℚ F → P.IsMaximal → (l : Zb) ∈ P → Dec P ≤ Gal F → IsOpenKernelHom (loc F P) r →
  (∀ g ∈ loc F P, (r g).val.det = eb l g) → IsOrdinaryDistinguished F P r →
  (∃ σ ∈ Lifts (loc F P) (dl i r), PadicHodge.D.cris 2 l F P σ ∧ PadicHodge.D.dR 2 l F P σ (PolarisedDeformation.eta l 2)) ∧
  ∀ σ ∈ Lifts (loc F P) (dl i r), TameTaylorWilesSystems.Box 2 1 F P σ → ∀ g ∈ Ine P, eps l g * (gen σ g).val.det = 1
end T
end TotallyRealModularity.KhareWintenbergerLifts
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.B TameTaylorWilesSystems.TameRingComponents IsLocalRing
open EllipticTateModule (IsOpenKernelHom)
noncomputable section
namespace TotallyRealModularity.Kb
section
variable {A B : Type} [CommRing A] [CommRing B]
def Up (a d : Aˣ) (b : A) : GL (Fin 2) A :=
  ⟨!![a, b; 0, d], !![(a⁻¹ : Aˣ), -((a⁻¹ : Aˣ) * b * (d⁻¹ : Aˣ)); 0, (d⁻¹ : Aˣ)],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, ← mul_assoc],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, mul_assoc]⟩
@[simp] lemma Up_val (a d : Aˣ) (b : A) : (Up a d b).val = !![(a : A), b; 0, (d : A)] := rfl
lemma Up_mul (a d a' d' : Aˣ) (b b' : A) :
    Up a d b * Up a' d' b' = Up (a * a') (d * d') (a * b' + b * d') := Units.ext (by simp)
lemma Up_one : Up (1 : Aˣ) 1 0 = 1 := Units.ext (by simp [Matrix.one_fin_two])
lemma U_pow (x : A) (n : ℕ) : Up 1 1 x ^ n = Up 1 1 (n * x) := by
  induction n with
  | zero => simp [Up_one]
  | succ n ih => rw [pow_succ, ih, Up_mul]; congr 1 <;> simp; ring
lemma U_div (x y : A) : Up 1 1 x * (Up 1 1 y)⁻¹ = Up 1 1 (x - y) := by
  rw [mul_inv_eq_iff_eq_mul, Up_mul]; simp
lemma upperTriangular_conj_scalarUnipotent {g : GL (Fin 2) A} (h : g.val 1 0 = 0) {d : Aˣ} {x y : A} (e : g.val 0 0 * x = y * g.val 1 1) :
    g * Up d d x * g⁻¹ = Up d d y := by
  rw [mul_inv_eq_iff_eq_mul]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, h, e] <;> ring
lemma conj_unipotent_val_of_det_eq_one {h : GL (Fin 2) A} (d : h.val.det = 1) (k : A) : (h * Up 1 1 k * h⁻¹).val =
    !![1 - k * h.val 0 0 * h.val 1 0, k * h.val 0 0 ^ 2; -(k * h.val 1 0 ^ 2), 1 + k * h.val 0 0 * h.val 1 0] := by
  rw [Units.val_mul, Units.mul_inv_eq_iff_eq_mul]
  rw [Matrix.det_fin_two] at d
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · ring
  · linear_combination (-k * h.val 0 0) * d
  · ring
  · linear_combination (-k * h.val 1 0) * d
end
variable {l : ℕ} [Fact l.Prime]

lemma eq_zero_of_unipotent_pow_eq_one {p j : ℕ} (c : l.Coprime p) {x : ZMod l} (h : Up 1 1 x ^ p ^ j = 1) : x = 0 := by
  rw [U_pow] at h
  have := congrArg (fun u => u.val 0 1) h
  have p0 : (p : ZMod l) ≠ 0 := fun e =>
    (Fact.out : l.Prime).coprime_iff_not_dvd.1 c ((ZMod.natCast_eq_zero_iff _ _).1 e)
  simpa [p0] using this
lemma nz (hl : 5 ≤ l) {n : ℕ} (a : 0 < n) (b : n < 5) : (n : ZMod l) ≠ 0 := fun e =>
  absurd (Nat.le_of_dvd a ((ZMod.natCast_eq_zero_iff _ _).1 e)) (by omega)

lemma grp (hl : 5 ≤ l) {p : ℕ} (c : l.Coprime p) (H : Subgroup (GL (Fin 2) (ZMod l)))
    (det : ∀ h ∈ H, h.val.det = 1) (com : ∀ g ∈ H, ∀ h ∈ H, ∃ j, (g * h * g⁻¹ * h⁻¹) ^ p ^ j = 1)
    {b : ZMod l} (b0 : b ≠ 0) (hb : Up 1 1 b ∈ H) : ∀ h ∈ H, h.val 1 0 = 0 ∧ h.val 0 0 ^ 2 = 1 := by
  have all : ∀ x, Up 1 1 x ∈ H := fun x => by
    simpa [U_pow, b0] using pow_mem hb (x / b).val
  have A : ∀ h ∈ H, h.val 1 0 = 0 → h.val 0 0 ^ 2 = 1 := fun h m z => by
    obtain ⟨j, hj⟩ := com h m _ (all 1)
    have d := det h m
    rw [Matrix.det_fin_two, z] at d
    rw [upperTriangular_conj_scalarUnipotent z (y := h.val 0 0 ^ 2) (by linear_combination (-h.val 0 0) * d), U_div] at hj
    exact sub_eq_zero.1 (eq_zero_of_unipotent_pow_eq_one c hj)
  refine fun h m => (and_iff_left_of_imp (A h m)).2 (by_contra fun z => ?_)
  have t : (2 : ZMod l) ≠ 0 := by exact_mod_cast nz hl (n := 2) (by omega) (by omega)
  have cj := fun k => mul_mem (mul_mem m (all k)) (inv_mem m)
  have := A _ (mul_mem (mul_mem (cj (-2⁻¹)) (all (-(h.val 1 0 ^ 2)⁻¹))) (cj 1))
  rw [Units.val_mul, Units.val_mul, conj_unipotent_val_of_det_eq_one (det h m), conj_unipotent_val_of_det_eq_one (det h m)] at this
  simp only [Up_val, Matrix.mul_fin_two] at this
  have := this (by simp; field_simp; ring)
  refine nz hl (n := 3) (by omega) (by omega) ?_
  have e : ∀ x : ZMod l, x ^ 2 = 1 → x = 2 → ((3 : ℕ) : ZMod l) = 0 := by
    rintro _ e rfl; push_cast; linear_combination e
  exact e _ this (by simp; field_simp; ring)

variable {F : Fld} {P : Ideal Zb} {s : Rep 2 (ZMod l)} {φ : G}
lemma smooth_of_openKernel {Q : Type} [Monoid Q] {f : G → Q} {H : Subgroup G} (h : IsOpenKernelHom H f) : Sm H f :=
  h.2.imp fun _ h => ⟨h.1, fun g a b => h.2 g ⟨a, b⟩⟩

end TotallyRealModularity.Kb
end
end
section
open scoped Matrix Pointwise Classical TensorProduct
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing NumberField
open PolarisedDeformation (integralCyclotomicChar V van IsGeometricallyIrreducibleSet quotientKrullDim Pt)
noncomputable section
namespace TotallyRealModularity.OrdinaryLocalFamily
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

def padicIntInclusion₂ (E : Cf l) : ℤ_[l] →+* OE E := ((algebraMap ℚ_[l] (Ql l)).comp PadicInt.Coe.ringHom).codRestrict _
  fun z => mem_coefficientRing_iff.2 ⟨E.algebraMap_mem _, by
    change ‖algebraMap ℚ_[l] (Ql l) z‖ ≤ 1
    rw [norm_algebraMap']; exact PadicInt.norm_le_one _⟩
end TotallyRealModularity.OrdinaryLocalFamily
end
end
