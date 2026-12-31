import ArtinConjecture.GaloisFields.Statements.CohomologyComparison.PadicComplexComparison
set_option autoImplicit false
open CategoryTheory Matrix NumberField
open scoped Classical
noncomputable section
namespace ArtinGalois.Fam
open DworkFamily.St (Ql)
open ArtinGalois.CohomologicalHeckeSystems
section gen
variable {B : Base} (D : Datum B) {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
def InducedCohomologyEnd (U : Subgroup (FiniteAdelicGL₁₁ D)) (σ : Representation R (GL (Fin D.N) D.K) M)
    (φ : Rep.of (DiagonalInvariantFunctionsRep D U σ) ⟶ Rep.of (DiagonalInvariantFunctionsRep D U σ)) (i : ℕ) : HcV D U σ i →ₗ[R] HcV D U σ i :=
  ((groupCohomology.functor R (GL (Fin D.N) D.K) i).map φ).hom
def IsHeckeOperatorOverRing (U : Subgroup (FiniteAdelicGL₁₁ D)) (σ : Representation R (GL (Fin D.N) D.K) M) (t : FiniteAdelicGL₁₁ D)
    (φ : Rep.of (DiagonalInvariantFunctionsRep D U σ) ⟶ Rep.of (DiagonalInvariantFunctionsRep D U σ)) : Prop :=
  ∀ (f : LevelInvariantFunctions₂ D (R := R) (M := M) U) (g : FiniteAdelicGL₁₁ D), ((φ.hom f : LevelInvariantFunctions₂ D (R := R) (M := M) U) : FiniteAdelicGL₁₁ D → M) g =
    ∑ᶠ h ∈ MulAction.orbit U (t : FiniteAdelicGL₁₁ D ⧸ U), (f : FiniteAdelicGL₁₁ D → M) (g * Quotient.out h)
def IsRightTranslationOverRing (U : Subgroup (FiniteAdelicGL₁₁ D)) (σ : Representation R (GL (Fin D.N) D.K) M) (u : FiniteAdelicGL₁₁ D)
    (ψ : Rep.of (DiagonalInvariantFunctionsRep D U σ) ⟶ Rep.of (DiagonalInvariantFunctionsRep D U σ)) : Prop :=
  ∀ (F : LevelInvariantFunctions₂ D (R := R) (M := M) U) (g : FiniteAdelicGL₁₁ D),
    ((ψ.hom F : LevelInvariantFunctions₂ D (R := R) (M := M) U) : FiniteAdelicGL₁₁ D → M) g = (F : FiniteAdelicGL₁₁ D → M) (g * u)
def TranslationEigenspaceOverRing (U0 U : Subgroup (FiniteAdelicGL₁₁ D)) (σ : Representation R (GL (Fin D.N) D.K) M) (ε : FiniteAdelicGL₁₁ D → R) (i : ℕ) :
    Submodule R (HcV D U0 σ i) :=
  ⨅ (u : FiniteAdelicGL₁₁ D) (_ : u ∈ U) (ψ : Rep.of (DiagonalInvariantFunctionsRep D U0 σ) ⟶ Rep.of (DiagonalInvariantFunctionsRep D U0 σ)) (_ : IsRightTranslationOverRing D U0 σ u ψ),
    LinearMap.ker (InducedCohomologyEnd D U0 σ ψ i - ε u • (1 : HcV D U0 σ i →ₗ[R] HcV D U0 σ i))
end gen

def CmpHyp {B : Base} {D : Datum B} {c : Coef B} (n : ℕ) (χ : Arith D) (f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p)
    (φ : RamanujanSelberg.G D.K D.N → ℂ) : Prop :=
  D.Neat ∧ D.LevelSupportedAwayFromP ∧ IsOfFinOrder χ.μ ∧ (∀ τ, χ.m τ = 0) ∧ χ.Lev n ∧ RamanujanSelberg.IsCuspForm φ ∧ ArtinGalois.Aut.Sph φ ∧ EvF n χ φ f
def IsAdmissibleComparisonLevel {B : Base} {D : Datum B} {c : Coef B} (W0 : BasicWeightData D) {n : ℕ} (f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p) (cc : ℕ)
    (U' : Subgroup (FiniteAdelicGL₁₁ D)) (Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))) : Prop :=
  IsProd D U' Uw ∧ (∀ w, (Uw w : Set (GL (Fin D.N) (w.adicCompletion D.K))) = UpLoc f cc w) ∧ U' ≤ LevelSubgroup D n cc ∧
    (∀ u ∈ LevelSubgroup D n cc, ∀ x ∈ U', u * x * u⁻¹ ∈ U') ∧
    TwIsAct (DescendedBasicLattice c W0) (Ql B.p) (fun u : LevelSubgroup D n cc => pPart D u.1) (fun u => invNebentypusAtPoint f u.1)
def IsPadicCoefficientModule {B : Base} {D : Datum B} (W0 : BasicWeightData D) {Mp : Type} [AddCommGroup Mp] [Module (Ql B.p) Mp]
    (σp : Representation (Ql B.p) (GL (Fin D.N) D.K) Mp) (k : Mp ≃ₗ[Ql B.p] WeylModuleTensorSpan (WFb W0)) : Prop :=
  ∀ γ v, ((k (σp γ v) : WeylModuleTensorSpan (WFb W0)) : AmbientWeightTensorSpace (WFb W0)) = weylModuleRationalRepresentation D (WFb W0) γ ((k v : WeylModuleTensorSpan (WFb W0)) : AmbientWeightTensorSpace (WFb W0))
def latticeBaseChangeMap {B : Base} {D : Datum B} {c : Coef B} (W0 : BasicWeightData D) : LatticeScalarExtension W0 (c := c) →ₗ[Ql B.p] AmbientWeightTensorSpace (WFb W0) :=
  LinearMap.liftBaseChange (Ql B.p) ((DescendedBasicLattice c W0).subtype)
def IsPhi {B : Base} {D : Datum B} {c : Coef B} (W0 : BasicWeightData D) {n : ℕ} (f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p) (cc : ℕ)
    (U' : Subgroup (FiniteAdelicGL₁₁ D)) {Mp : Type} [AddCommGroup Mp] [Module (Ql B.p) Mp]
    (σp : Representation (Ql B.p) (GL (Fin D.N) D.K) Mp) (k : Mp ≃ₗ[Ql B.p] WeylModuleTensorSpan (WFb W0))
    (Φ : FuR D (LevelSubgroup D n cc) (twistedLevelRepAtPoint₂ W0 f cc) ⟶ Rep.of (DiagonalInvariantFunctionsRep D U' σp)) : Prop :=
  ∀ (x : Fu D (LevelSubgroup D n cc) (twistedLevelRepAtPoint₂ W0 f cc)) (g : FiniteAdelicGL₁₁ D),
    ((k (((Φ.hom x : LevelInvariantFunctions₂ D (R := Ql B.p) (M := Mp) U') : FiniteAdelicGL₁₁ D → Mp) g) : WeylModuleTensorSpan (WFb W0)) : AmbientWeightTensorSpace (WFb W0)) =
      WeylModulePadicRepresentation (WFb W0) (pPart D g) (latticeBaseChangeMap W0 ((x : FiniteAdelicGL₁₁ D → LatticeScalarExtension W0 (c := c)) g))

def CoefficientModuleStable : Prop := ∀ (B : Base) (D : Datum B) (lam : RegularWeightTuple D) (W : LowestWeightDataChoice D lam) (γ : GL (Fin D.N) D.K),
  ∀ x ∈ WeylModuleTensorSpan W, weylModuleRationalRepresentation D W γ x ∈ WeylModuleTensorSpan W
end ArtinGalois.Fam
