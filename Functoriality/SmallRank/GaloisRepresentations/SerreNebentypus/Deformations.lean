import Functoriality.SmallRank.GaloisRepresentations.SerreFontaineMazur.EqualTracesConjugate
import Functoriality.SmallRank.GaloisRepresentations.SerreFontaineMazur.Defs
import Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffailleRankTwo.FlatRepresentations
import Functoriality.SmallRank.GaloisRepresentations.GlobalLifts.Adequacy
import Mathlib.RingTheory.WittVector.Compare
import Mathlib.RingTheory.WittVector.Teichmuller
import Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffailleRankTwo.OrdinaryRepresentations
import Functoriality.SmallRank.Statements.SerreFontaineMazur.OddDeterminant
import Functoriality.SmallRank.GaloisRepresentations.GlobalLifts.CoprimeOrderLifting
import Functoriality.SmallRank.GaloisRepresentations.GlobalLifts.AdjointModule
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Module
open PolarisedDeformation (integralCyclotomicChar One AreUniversalLocalLifts Cls Pt V van IsGeometricallyIrreducibleSet quotientKrullDim lam loI IsCop Ad Lim Big)
open EllipticTateModule (IsOpenKernelHom SplC)
open TotallyRealModularity.KhareWintenbergerLifts (M0 IsAd dl Uni)
noncomputable section
namespace TotallyRealModularity.SerreNebentypus
variable {l : ℕ} [Fact l.Prime]
def zE (E : Cf l) (z : ℤ_[l]) : OE E := ⟨algebraMap ℚ_[l] (Ql l) z, mem_coefficientRing_iff.2 ⟨E.algebraMap_mem _, by
  rw [norm_algebraMap']; exact PadicInt.norm_le_one _⟩⟩
def eO (w : G → ℤ_[l]ˣ) (E : Cf l) (g : G) : OE E := integralCyclotomicChar E g * zE E (w g)
def eQ (w : G → ℤ_[l]ˣ) (g : G) : Ql l := eps l g * algebraMap ℚ_[l] (Ql l) ((w g : ℤ_[l]) : ℚ_[l])
def eZ (w : G → ℤ_[l]ˣ) (g : G) : ZMod l := eb l g * PadicInt.toZMod (w g : ℤ_[l])
structure IsTeichmullerCharacter (H : Subgroup G) (w : G → ℤ_[l]ˣ) : Prop where
  fz : IsOpenKernelHom H w
  ord : ∀ g ∈ H, w g ^ (l - 1) = 1
def Det (w : G → ℤ_[l]ˣ) (E : Cf l) (H : Subgroup G) {A : Type} [CommRing A] [Algebra (OE E) A] (r : Rep 2 A) : Prop :=
  ∀ g ∈ H, algebraMap _ A (eO w E g) * (r g).val.det = 1
def dI (w : G → ℤ_[l]ˣ) {E : Cf l} (H : Subgroup G) (R : CompleteNoetherianLocalAlgebra E) (ρ : Rep 2 R.R) : Ideal R.R :=
  Ideal.span {x | ∃ g ∈ H, x = algebraMap _ R.R (eO w E g) * (ρ g).val.det - 1}
structure NebentypusResidualData (w : G → ℤ_[l]ˣ) (F : Fld) (T : Finset (Ideal Zb)) (E : Cf l) (ρb : Rep 2 (kl l)) : Prop where
  two : l ≠ 2
  tch : IsTeichmullerCharacter (Gal F) w
  even : ∀ c ∈ Gal F, PolarisedDeformation.GreenbergWilesCohomology.Conj c → w c = 1
  tr : TR F
  fd : FiniteDimensional ℚ_[l] E
  reps : PolarisedDeformation.GreenbergWilesCohomology.Reps F T
  ne : T.Nonempty
  ell : ∀ P : Ideal Zb, P.IsMaximal → PolarisedDeformation.GreenbergWilesCohomology.Out F T P → (l : Zb) ∉ P
  ovr : Over E (Gal F) ρb
  det : ∀ g ∈ Gal F, rs E (eO w E g) * (ρb g).val.det = 1
  unr : ∀ P : Ideal Zb, P.IsMaximal → PolarisedDeformation.GreenbergWilesCohomology.Out F T P → Unram F P ρb
  irr : Irr (Gal F ⊓ Gal (cyc l)) ρb
variable {E : Cf l}
structure IsNebentypusGlobalLift (w : G → ℤ_[l]ˣ) (F : Fld) (T : Finset (Ideal Zb)) (ρb : Rep 2 (kl l)) (A : CompleteNoetherianLocalAlgebra E) (r : Rep 2 A.R) : Prop where
  lift : IsLift E (Gal F) ρb (maximalIdeal A.R) r
  det : Det w E (Gal F) r
  unr : ∀ P : Ideal Zb, P.IsMaximal → PolarisedDeformation.GreenbergWilesCohomology.Out F T P → Unram F P r
def IsFr (w : G → ℤ_[l]ˣ) (F : Fld) (T : Finset (Ideal Zb)) (ρb : Rep 2 (kl l)) (C : CompleteNoetherianLocalAlgebra E) (r : Rep 2 C.R)
    (γ : T → GL (Fin 2) C.R) : Prop :=
  IsNebentypusGlobalLift w F T ρb C r ∧ (∀ P, One C (γ P)) ∧ ∀ (A : CompleteNoetherianLocalAlgebra E) (σ : Rep 2 A.R) (γ' : T → GL (Fin 2) A.R), IsNebentypusGlobalLift w F T ρb A σ →
    (∀ P, One A (γ' P)) → ∃! f : C.R →ₐ[OE E] A.R, (∀ g ∈ Gal F, push (f : C.R →+* A.R) r g = σ g) ∧
      ∀ P, Matrix.GeneralLinearGroup.map (f : C.R →+* A.R) (γ P) = γ' P
structure Res (w : G → ℤ_[l]ˣ) (F : Fld) (r : Rep 2 (ZMod l)) : Prop where
  fz : IsOpenKernelHom (Gal F) r
  det : ∀ g ∈ Gal F, (r g).val.det = eZ w g
  full : ∀ s : GL (Fin 2) (ZMod l), s.val.det = 1 → ∃ g ∈ Gal F, r g = s
structure IsEvenUnramifiedNebentypus (w : G → ℤ_[l]ˣ) (F : Fld) : Prop where
  tch : IsTeichmullerCharacter (Gal F) w
  even : ∀ c ∈ Gal F, PolarisedDeformation.GreenbergWilesCohomology.Conj c → w c = 1
  unr : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → ∀ g ∈ Ine P ⊓ Gal F, w g = 1
namespace T
set_option linter.unusedVariables false
def All (p : ∀ (l : ℕ) [Fact l.Prime] (w : G → ℤ_[l]ˣ) (E : Cf l), Fld → Finset (Ideal Zb) → Rep 2 (kl l) → Prop) : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (w : G → ℤ_[l]ˣ) (E : Cf l) F T ρb, NebentypusResidualData w F T E ρb → p l w E F T ρb
def Glob : Prop := All fun _ _ w E F T ρb => ∃ (C : CompleteNoetherianLocalAlgebra E) (r : _) (γ : _), IsFr w F T ρb C r γ
def NebentypusTraceZeroAdjoint : Prop := All fun l _ w E F T ρb => ∃ (D : Ad E F F ρb) (a a' : G → M0 D.k ≃ₗ[D.k] M0 D.k) (B : _), IsAd D a ∧
  PolarisedDeformation.GreenbergWilesCohomology.Setup l F D.k _ _ a a' B T ∧ (∀ c ∈ Gal F, PolarisedDeformation.GreenbergWilesCohomology.Conj c → PolarisedDeformation.GreenbergWilesCohomology.rk a c ≤ 1) ∧ PolarisedDeformation.GreenbergWilesCohomology.H0 F a' ⊆ {0} ∧
  finrank D.k (M0 D.k) = 3
def Cnt : Prop := All fun _ _ w E F T ρb => ∀ (D : Ad E F F ρb) a (Rv : T → CompleteNoetherianLocalAlgebra E) ρv (C : CompleteNoetherianLocalAlgebra E) r γ f (g : ℕ) (x : Fin g → C.R),
  IsAd D a → AreUniversalLocalLifts F ρb Rv ρv → IsFr w F T ρb C r γ → Cls F ρv r γ f →
  maximalIdeal C.R = loI f (fun _ => maximalIdeal _) ⊔ Ideal.span (Set.range x) ⊔ lam C →
  finrank D.k (Submodule.span D.k (PolarisedDeformation.GreenbergWilesCohomology.FramedCocycles F a T ∅ fun _ => 0)) + T.card ≤ g
def NebentypusRelationBound : Prop := All fun l _ w E F T ρb => ∀ (D : Ad E F F ρb) a a' B (Rv : T → CompleteNoetherianLocalAlgebra E) ρv (C : CompleteNoetherianLocalAlgebra E) r γ f (g : ℕ) (R : CompleteNoetherianLocalAlgebra E)
  (f' : ∀ P, (Rv P).R →ₐ[OE E] R.R) (x : Fin g → R.R) (π : R.R →ₐ[OE E] C.R), IsAd D a →
  PolarisedDeformation.GreenbergWilesCohomology.Setup l F D.k (M0 D.k) (M0 D.k) a a' B T → (∀ c ∈ Gal F, PolarisedDeformation.GreenbergWilesCohomology.Conj c → PolarisedDeformation.GreenbergWilesCohomology.rk a c ≤ 1) → PolarisedDeformation.GreenbergWilesCohomology.H0 F a' ⊆ {0} →
  finrank D.k (M0 D.k) = 3 → AreUniversalLocalLifts F ρb Rv ρv → IsFr w F T ρb C r γ → Cls F ρv r γ f → IsCop Rv g R f' x →
  Function.Surjective π → (∀ P, π.comp (f' P) = f P) →
  RingHom.ker π ≤ maximalIdeal R.R ^ 2 ⊔ lam R ⊔ loI f' (fun _ => maximalIdeal _) →
  ∃ (n : ℕ) (b : Fin n → R.R), RingHom.ker π = loI f' (fun P => dI w (loc F P.1) (Rv P) (ρv P)) ⊔ Ideal.span (Set.range b) ∧
    n + 3 ≤ finrank D.k (Submodule.span D.k (PolarisedDeformation.GreenbergWilesCohomology.FramedCocycles F a T ∅ fun _ => 0)) + finrank ℚ F
def NebentypusRelationBoundReduction : Prop := PolarisedDeformation.GreenbergWilesCohomology.LiftingObstructions → NebentypusRelationBound
def KhareWintenbergerNebentypus : Prop := All fun l _ w E F T ρb => ∀ (Rv : T → CompleteNoetherianLocalAlgebra E) (ρv : ∀ P, Rep 2 (Rv P).R) (Z : ∀ P, Set (Pt (Rv P))) (e : T → ℕ),
  AreUniversalLocalLifts F ρb Rv ρv → (∀ P, IsGeometricallyIrreducibleSet _ (Z P) ∧ (e P + 1 : ℕ) ≤ quotientKrullDim _ (van _ (Z P)) ∧ dI w (loc F P.1) (Rv P) (ρv P) ≤ van _ (Z P)) →
  3 * T.card + finrank ℚ F ≤ ∑ P, e P →
  (∀ (A : CompleteNoetherianLocalAlgebra E) (r : Rep 2 A.R) (γ : T → GL (Fin 2) A.R) f, IsDomain A.R → (l : A.R) = 0 → IsNebentypusGlobalLift w F T ρb A r →
    (∀ P, One A (γ P)) → Cls F ρv r γ f → (∀ P, van _ (Z P) ≤ RingHom.ker (f P)) →
    ∀ g ∈ Gal F, IsIntegral (OE E) (r g).val.trace) →
  ∃ σ ∈ Lifts (Gal F) ρb, (∀ g ∈ Gal F, eQ w g * (gen σ g).val.det = 1) ∧
    (∀ P : Ideal Zb, P.IsMaximal → PolarisedDeformation.GreenbergWilesCohomology.Out F T P → Unram F P σ) ∧ ∀ P : T, ∃ (γ : GL (Fin 2) (Ol l)) (y : Pt (Rv P)),
      y ∈ V _ (van _ (Z P)) ∧ IsPt (loc F P.1) (ρv P) (y : (Rv P).R →+* Ql l) (cj γ σ)
def KhareWintenbergerNebentypusReduction : Prop := Glob → NebentypusTraceZeroAdjoint → KhareWintenbergerLifts.T.Pres → Cnt → NebentypusRelationBound → KhareWintenbergerNebentypus
def Retr : Prop := ∀ (l : ℕ) [Fact l.Prime] (w : G → ℤ_[l]ˣ) (E : Cf l) (F : Fld) (P : Ideal Zb) (ρb : Rep 2 (kl l)) (R : CompleteNoetherianLocalAlgebra E) (ρ : Rep 2 R.R)
  (Z : Set (Pt R)) (e : ℕ), l ≠ 2 → IsTeichmullerCharacter (loc F P) w → FiniteDimensional ℚ F → P.IsMaximal → FiniteDimensional ℚ_[l] E →
  IsUniv E (loc F P) ρb R ρ → (∀ g ∈ loc F P, rs E (eO w E g) * (ρb g).val.det = 1) → IsGeometricallyIrreducibleSet R Z → (e + 2 : ℕ) ≤ quotientKrullDim R (van R Z) →
  dI w (Ine P ⊓ Gal F) R ρ ≤ van R Z → ∃ Z₀ : Set (Pt R), IsGeometricallyIrreducibleSet R Z₀ ∧ (e + 1 : ℕ) ≤ quotientKrullDim R (van R Z₀) ∧
    dI w (loc F P) R ρ ≤ van R Z₀ ∧ ∀ y₀ ∈ Z₀, ∃ y ∈ Z, ∃ ψ : G → (Ol l)ˣ, IsRep (loc F P) (PolarisedDeformation.c1 ψ) ∧
      (∀ g ∈ Ine P ⊓ Gal F, ψ g = 1) ∧ ∀ g ∈ loc F P, (ρ g).val.map y₀ = ((ψ g : Ol l) : Ql l) • (ρ g).val.map y
def Fam {l : ℕ} [Fact l.Prime] (w : G → ℤ_[l]ˣ) {E : Cf l} (F : Fld) (P : Ideal Zb) (s : Rep 2 (ZMod l)) (R : CompleteNoetherianLocalAlgebra E) (ρ : Rep 2 R.R) : Prop :=
  ∃ Z : Set (Pt R), IsGeometricallyIrreducibleSet R Z ∧ (4 : ℕ) ≤ quotientKrullDim R (van R Z) ∧ dI w (loc F P) R ρ ≤ van R Z ∧
    ∀ y ∈ Z, ∀ g ∈ Ine P ⊓ Gal F, s g = 1 → ((ρ g).val.map y - 1) ^ 2 = 0
def Loc (p : ∀ (l : ℕ) [Fact l.Prime], Fld → Ideal Zb → Rep 2 (ZMod l) → Prop) : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (w : G → ℤ_[l]ˣ) (E : Cf l) (F : Fld) (P : Ideal Zb) (i : ZMod l →+* kl l) (s : Rep 2 (ZMod l)) (R : CompleteNoetherianLocalAlgebra E)
    (ρ : Rep 2 R.R), 5 ≤ l → IsTeichmullerCharacter (loc F P) w → TameTaylorWilesSystems.Away l F P → FiniteDimensional ℚ_[l] E → IsOpenKernelHom (loc F P) s →
    (∀ g ∈ loc F P, eZ w g * (s g).val.det = 1) → IsUniv E (loc F P) (push i s) R ρ → p l F P s → Fam w F P s R ρ
def NebentypusPrimeToLInertiaFamily : Prop := Loc fun l _ F P s => ∃ e : ℕ, ¬ l ∣ e ∧ ∀ g ∈ Ine P ⊓ Gal F, s g ^ e = 1
def LocAOf : Prop := TameTaylorWilesSystems.T.KhareWintenbergerFiniteInertiaFamily → KhareWintenbergerLifts.T.MinEx → Retr → NebentypusPrimeToLInertiaFamily
def StSh {l : ℕ} [Fact l.Prime] (F : Fld) (P : Ideal Zb) (s : Rep 2 (ZMod l)) : Prop := ∃ X : GL (Fin 2) (ZMod l),
  (∀ g ∈ loc F P, (X * s g * X⁻¹).val 1 0 = 0 ∧ eb l g * (X * s g * X⁻¹).val 1 1 = (X * s g * X⁻¹).val 0 0) ∧
  ∃ g ∈ Ine P ⊓ Gal F, (X * s g * X⁻¹).val 0 0 = 1 ∧ (X * s g * X⁻¹).val 0 1 ≠ 0
def NebentypusSteinbergFamily : Prop := Loc fun _ _ F P s => StSh F P s
def LocBOf : Prop := KhareWintenbergerLifts.T.SteinbergLocalFamily → NebentypusSteinbergFamily
def NebentypusInertiaDichotomy : Prop := ∀ (l : ℕ) [Fact l.Prime] (F : Fld) (P : Ideal Zb) (s : Rep 2 (ZMod l)), 5 ≤ l → TameTaylorWilesSystems.Away l F P →
  IsOpenKernelHom (loc F P) s → (∃ e : ℕ, ¬ l ∣ e ∧ ∀ g ∈ Ine P ⊓ Gal F, s g ^ e = 1) ∨ StSh F P s
def LocalCrystallineLift : Prop := ∃ C : ℕ, ∀ (l : ℕ) [Fact l.Prime] (F : Fld) (P : Ideal Zb) (i : ZMod l →+* kl l) (r : Rep 2 (ZMod l)),
  C < l → FiniteDimensional ℚ F → P.IsMaximal → (l : Zb) ∈ P → Dec P ≤ Gal F → IsOpenKernelHom (loc F P) r →
  (∀ g ∈ Ine P, (r g).val.det = eb l g) → IsFlatOnInertia P r →
  (∃ σ ∈ Lifts (loc F P) (dl i r), PadicHodge.D.cris 2 l F P σ ∧ PadicHodge.D.dR 2 l F P σ (PolarisedDeformation.eta l 2)) ∧
  ∀ σ ∈ Lifts (loc F P) (dl i r), TameTaylorWilesSystems.Box 2 1 F P σ → ∀ g ∈ Ine P, eps l g * (gen σ g).val.det = 1
def CrystallineReductionFlat : Prop := ∃ C : ℕ, ∀ (l : ℕ) [Fact l.Prime] (F : Fld) (P : Ideal Zb) (R : Rep 2 (Ol l)) (r : Rep 2 (ZMod l)),
  C < l → FiniteDimensional ℚ F → P.IsMaximal → (l : Zb) ∈ P → Dec P ≤ Gal F → IsRep (loc F P) R → IsOpenKernelHom (loc F P) r →
  (∀ g ∈ Ine P, (r g).val.det = eb l g) → DualRed (loc F P) R r → TameTaylorWilesSystems.Box 2 1 F P R → IsFlatOnInertia P r
def FlatOf : Prop := (∀ (p : ℕ) [Fact p.Prime], FontaineLaffaille.H1u p ∧ FontaineLaffaille.NonsplitCrystallineExtension p ∧ FontaineLaffaille.TriangularUnitClassStatement p ∧ FontaineLaffaille.AntidiagonalLevelTwoStatement p ∧ FontaineLaffaille.U2 p) → LocalCrystallineLift ∧ CrystallineReductionFlat
def NebentypusResidualPrimeFamily : Prop := ∃ C : ℕ, ∀ (l : ℕ) [Fact l.Prime] (w : G → ℤ_[l]ˣ) (E : Cf l) (F : Fld) (P : Ideal Zb)
  (i : ZMod l →+* kl l) (r : Rep 2 (ZMod l)) (R : CompleteNoetherianLocalAlgebra E) (ρ : Rep 2 R.R), C < l → FiniteDimensional ℚ F → P.IsMaximal →
  (l : Zb) ∈ P → Dec P ≤ Gal F → FiniteDimensional ℚ_[l] E → LocalLiftingRing.Large E F P → IsTeichmullerCharacter (loc F P) w → (∀ g ∈ Ine P, w g = 1) →
  IsOpenKernelHom (loc F P) r → (∀ g ∈ loc F P, (r g).val.det = eZ w g) → IsFlatOnInertia P r → LocalLiftingRing.IsUniv E (loc F P) (dl i r) R ρ →
  ∃ Z : Set (Pt R), IsGeometricallyIrreducibleSet R Z ∧ (5 : ℕ) ≤ quotientKrullDim R (van R Z) ∧ dI w (loc F P) R ρ ≤ van R Z ∧
    ∀ y ∈ V R (van R Z), ∀ σ, IsPt (loc F P) ρ (y : R.R →+* Ql l) σ → TameTaylorWilesSystems.Box 2 1 F P σ
def LocLOf : Prop := TameTaylorWilesSystems.T.FontaineLaffailleIrreducible → PerfectRingCohomology.T.BoxCrystallineQuotientExists → PerfectRingCohomology.T.BoxEta → PerfectRingCohomology.T.DimEq → Retr → LocalCrystallineLift → NebentypusResidualPrimeFamily
def NebentypusFieldStatement : Prop := ∀ (l : ℕ) [Fact l.Prime] (w : G → ℤ_[l]ˣ) (F : Fld) (r : Rep 2 (ZMod l)), 5 ≤ l → TR F → UnramIn l F →
  IsEvenUnramifiedNebentypus w F → Res w F r → ∃ F₀ : Fld, SolStep F F₀ ∧ TR F₀ ∧ UnramIn l F₀ ∧ (∀ g ∈ Gal F₀, w g = 1) ∧ IsBigResidualCyclotomicDet F₀ r
def Lift : Prop := ∃ C : ℕ, ∀ (l : ℕ) [Fact l.Prime] (w : G → ℤ_[l]ˣ) (F : Fld) (r : Rep 2 (ZMod l)), TR F → C < l →
  SplC l F → IsEvenUnramifiedNebentypus w F → Res w F r → (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → IsFlatOnInertia P r) →
  ∃ R : Rep 2 (Ol l), IsRep (Gal F) R ∧ (∃ B : Finset ℕ, ∀ P : Ideal Zb, P.IsMaximal → Off B P → Unram F P R) ∧
    (∀ g ∈ Gal F, eQ w g * (gen R g).val.det = 1) ∧
    (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → TameTaylorWilesSystems.Box 2 1 F P R) ∧ DualRed (Gal F) R r
def LiftOf : Prop := NebentypusFieldStatement → ShapeF → ResidualPotentialModularityFlat → UnramifiedExtensionKeepsSLTwo → AdequacyOfBigResidualImage → KhareWintenbergerNebentypus → NebentypusPrimeToLInertiaFamily → NebentypusSteinbergFamily → NebentypusInertiaDichotomy → NebentypusResidualPrimeFamily → KhareWintenbergerLifts.T.FinitenessInCharacteristicL → Lift
end T
end TotallyRealModularity.SerreNebentypus
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A LocalLiftingRing.B TameTaylorWilesSystems.TameRingComponents IsLocalRing Matrix.GeneralLinearGroup TotallyRealModularity.Kb
open EllipticTateModule (IsOpenKernelHom)
noncomputable section
namespace TotallyRealModularity.NebentypusAwayFromL
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

lemma ringHom_padicInt_zmod_eq_toZMod (f : ℤ_[l] →+* ZMod l) (z : ℤ_[l]) : f z = PadicInt.toZMod z := by
  obtain ⟨w, hw⟩ : (l : ℤ_[l]) ∣ z - z.zmodRepr := by
    rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p]; exact z.sub_zmodRepr_mem
  rw [sub_eq_iff_eq_add.1 hw]; simp

def om (l : ℕ) [Fact l.Prime] : (ZMod l)ˣ →* ℤ_[l]ˣ :=
  Units.map (((WittVector.equiv l : _ ≃+* ℤ_[l]) : _ →+* ℤ_[l]).toMonoidHom.comp (WittVector.teichmuller l))

lemma toZMod_teichmullerCharacter (x : (ZMod l)ˣ) : PadicInt.toZMod (om l x : ℤ_[l]) = x := by
  rw [← ringHom_padicInt_zmod_eq_toZMod (WittVector.constantCoeff.comp (WittVector.equiv l).symm.toRingHom)]
  simp [om, WittVector.constantCoeff, WittVector.teichmuller_coeff_zero]

lemma units_map_toZMod_teichmullerCharacter (x : (ZMod l)ˣ) : Units.map (PadicInt.toZMod (p := l)).toMonoidHom (om l x) = x :=
  Units.ext (toZMod_teichmullerCharacter x)

lemma teichmullerCharacter_pow_sub_one (x : (ZMod l)ˣ) : om l x ^ (l - 1) = 1 := by
  rw [← map_pow, ZMod.units_pow_card_sub_one_eq_one, map_one]

lemma one_of {u : ℤ_[l]} {n : ℕ} (h : ¬ l ∣ n) (hn : u ^ n = 1) (e : PadicInt.toZMod u = 1) : u = 1 := by
  have g := geom_sum_mul u n
  rw [hn, sub_self, mul_eq_zero] at g
  rcases g with g | g
  · have := congrArg (PadicInt.toZMod (p := l)) g
    simp [map_sum, e] at this
    exact absurd ((ZMod.natCast_eq_zero_iff _ _).1 this) h
  · exact sub_eq_zero.1 g

lemma teich_eq {c w : ℤ_[l]ˣ} (hc : c ^ (l - 1) = 1) (hw : w ^ (l - 1) = 1)
    (e : PadicInt.toZMod (c : ℤ_[l]) = PadicInt.toZMod (w : ℤ_[l])) : c = w := by
  have hl := (Fact.out : l.Prime)
  have n : ¬ l ∣ l - 1 := fun h => by
    have := Nat.le_of_dvd (by have := hl.two_le; omega) h
    have := hl.pos
    omega
  have : c * w⁻¹ = 1 := Units.ext (one_of n (by
    rw [← Units.val_pow_eq_pow_val, mul_pow, hc, inv_pow, hw]; simp) (by
    have a : PadicInt.toZMod (w : ℤ_[l]) * PadicInt.toZMod ((w⁻¹ : ℤ_[l]ˣ) : ℤ_[l]) = 1 := by
      rw [← map_mul, Units.mul_inv, map_one]
    rw [Units.val_mul, map_mul, e, a]))
  exact mul_inv_eq_one.1 this

section
variable {A B : Type} [CommRing A] [CommRing B]
def sc : Aˣ →* GL (Fin 2) A where
  toFun a := Up a a 0
  map_one' := Up_one
  map_mul' a b := by rw [Up_mul]; simp
lemma sc_comm (a : Aˣ) (x : GL (Fin 2) A) : sc a * x = x * sc a := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [sc, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
lemma sc_val (a : Aˣ) (x : GL (Fin 2) A) (i j) : (sc a * x).val i j = a * x.val i j := by
  fin_cases i <;> fin_cases j <;> simp [sc, Matrix.mul_apply, Fin.sum_univ_two]
lemma sc_det (a : Aˣ) (x : GL (Fin 2) A) : (sc a * x).val.det = a ^ 2 * x.val.det := by
  rw [Units.val_mul, Matrix.det_mul]; simp [sc, Matrix.det_fin_two]; ring
lemma sc_map (f : A →+* B) (a : Aˣ) : map f (sc a) = sc (Units.map f.toMonoidHom a) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [sc]
lemma conj_scalar_mul₂ (X : GL (Fin 2) A) (a : Aˣ) (y : GL (Fin 2) A) : X * (sc a * y) * X⁻¹ = sc a * (X * y * X⁻¹) := by
  rw [← mul_assoc X, ← sc_comm]; simp only [mul_assoc]
end

section
variable {H : Subgroup G} {Q : Type} [CommRing Q]
lemma hom_tw {d : G → Qˣ} {s : Rep 2 Q} (hd : IsHom H d) (hs : IsHom H s) : IsHom H fun g => sc (d g) * s g :=
  fun x hx y hy => by
    dsimp only
    rw [hd x hx y hy, hs x hx y hy, map_mul]
    simp only [mul_assoc]; rw [← mul_assoc (sc (d y)), sc_comm (d y)]; simp only [mul_assoc]
lemma fz_tw {d : G → Qˣ} {s : Rep 2 Q} (hd : IsOpenKernelHom H d) (hs : IsOpenKernelHom H s) : IsOpenKernelHom H fun g => sc (d g) * s g := by
  obtain ⟨N, fN, hN⟩ := hd.2
  obtain ⟨M, fM, hM⟩ := hs.2
  refine ⟨hom_tw hd.1 hs.1, N ⊔ M, fd_sup fN fM, fun g hg => ?_⟩
  have := mem_Gal_sup.1 hg.2
  dsimp only
  rw [hN g ⟨hg.1, this.1⟩, hM g ⟨hg.1, this.2⟩, map_one, one_mul]
lemma openKernel_conj {s : Rep 2 Q} (X : GL (Fin 2) Q) (hs : IsOpenKernelHom H s) : IsOpenKernelHom H (cj X s) :=
  ⟨fun x hx y hy => by simp [cj, hs.1 x hx y hy, mul_assoc],
    hs.2.imp fun _ h => ⟨h.1, fun g hg => by simp [cj, h.2 g hg]⟩⟩
end

def sA (A : CompleteNoetherianLocalAlgebra E) : ℤ_[l]ˣ →* GL (Fin 2) A.R := sc.comp (Units.map (jA A).toMonoidHom)
lemma sA_comm (A : CompleteNoetherianLocalAlgebra E) (u : ℤ_[l]ˣ) (x : GL (Fin 2) A.R) : sA A u * x = x * sA A u := sc_comm _ _
lemma sA_push {R A : CompleteNoetherianLocalAlgebra E} (f : R.R →ₐ[OE E] A.R) (u : ℤ_[l]ˣ) :
    map (f : R.R →+* A.R) (sA R u) = sA A u := by
  simp only [sA, MonoidHom.comp_apply, sc_map]
  congr 1
  exact Units.ext (f.commutes _)
lemma map_residue_scalar_eq (A : CompleteNoetherianLocalAlgebra E) (i : ZMod l →+* kl l) (u : ℤ_[l]ˣ) :
    map (rr A) (sA A u) = map i (sc (Units.map (PadicInt.toZMod (p := l)).toMonoidHom u)) := by
  simp only [sA, MonoidHom.comp_apply, sc_map]
  congr 1
  exact Units.ext (residue_padicIntMap A i _)

def tw (A : CompleteNoetherianLocalAlgebra E) (c : G → ℤ_[l]ˣ) (r : Rep 2 A.R) : Rep 2 A.R := fun g => sA A (c g) * r g

variable {H : Subgroup G} {c : G → ℤ_[l]ˣ} {ρb ρb' : Rep 2 (kl l)}

lemma tw_lift {A : CompleteNoetherianLocalAlgebra E} {r : Rep 2 A.R} (h : IsLift E H ρb (maximalIdeal A.R) r) (hc : IsHom H c) (sm : Sm H c)
    (e : ∀ g ∈ H, map (rr A) (sA A (c g)) * ρb g = ρb' g) : IsLift E H ρb' (maximalIdeal A.R) (tw A c r) := by
  obtain ⟨a, b, d⟩ := lift_iff.1 h
  refine lift_iff.2 ⟨fun x hx y hy => ?_, continuous_iff_smooth_mod_pow.2 fun n => ?_, fun g hg => ?_⟩
  · simp only [tw]
    rw [hc x hx y hy, a x hx y hy, map_mul]
    simp only [mul_assoc]; rw [← mul_assoc (sA A (c y)), sA_comm A (c y)]; simp only [mul_assoc]
  · obtain ⟨N, fN, hN⟩ := continuous_iff_smooth_mod_pow.1 b n
    obtain ⟨M, fM, hM⟩ := sm
    refine ⟨N ⊔ M, fd_sup fN fM, fun g hg hm => ?_⟩
    have := mem_Gal_sup.1 hm
    have e1 := hN g hg this.1
    simp only [push] at e1
    simp only [push, tw, map_mul, e1, hM g hg this.2, map_one, mul_one]
  · rw [tw, map_mul, d g hg, e g hg]

lemma univ_tw {R : CompleteNoetherianLocalAlgebra E} {ρ : Rep 2 R.R} (U : IsUniv E H ρb R ρ) (hc : IsHom H c) (sm : Sm H c)
    (e : ∀ (A : CompleteNoetherianLocalAlgebra E), ∀ g ∈ H, map (rr A) (sA A (c g)) * ρb g = ρb' g) : IsUniv E H ρb' R (tw R c ρ) := by
  refine ⟨tw_lift U.1 hc sm (e R), fun A σ hσ => ?_⟩
  have l2 : IsLift E H ρb (maximalIdeal A.R) (tw A (fun g => (c g)⁻¹) σ) := by
    refine tw_lift hσ (fun x hx y hy => by rw [hc x hx y hy]; simp [mul_comm]) ?_ fun g hg => ?_
    · obtain ⟨M, fM, hM⟩ := sm
      exact ⟨M, fM, fun g a b => by simp [hM g a b]⟩
    · rw [← e A g hg, map_inv, map_inv, inv_mul_cancel_left]
  obtain ⟨f, hf, u⟩ := U.2 A _ l2
  refine ⟨f, fun g hg => ?_, fun f' hf' => u f' fun g hg => ?_⟩
  · have := hf g hg
    simp only [tw, push, map_inv] at this
    simp only [tw, push, map_mul, sA_push, this, mul_inv_cancel_left]
  · have := hf' g hg
    simp only [tw, push, map_mul, sA_push] at this
    simp only [tw, push, map_inv, ← this, inv_mul_cancel_left]
end TotallyRealModularity.NebentypusAwayFromL
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A LocalLiftingRing.B TameTaylorWilesSystems.TameRingComponents IsLocalRing Matrix.GeneralLinearGroup TotallyRealModularity.Kb
open EllipticTateModule (IsOpenKernelHom)
noncomputable section
namespace TotallyRealModularity.NebentypusAwayFromL
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

lemma algebraMap_zE_eq_jA (A : CompleteNoetherianLocalAlgebra E) (z : ℤ_[l]) : algebraMap _ A.R (SerreNebentypus.zE E z) = jA A z := rfl

lemma diag_mul_ne_zero_of_upper_triangular (g : GL (Fin 2) (ZMod l)) (h : g.val 1 0 = 0) : g.val 0 0 * g.val 1 1 ≠ 0 := by
  have := ((Matrix.isUnit_iff_isUnit_det _).1 g.isUnit).ne_zero
  rwa [Matrix.det_fin_two, h, mul_zero, sub_zero] at this

theorem locBOf : SerreNebentypus.T.LocBOf := by
  intro hB l _ w E F P i s R ρ hl tch K fd hs d U ⟨X, e, g₀, m₀, n₁, n₂⟩
  classical
  have hs' := openKernel_conj X hs
  obtain ⟨h, N, fN, hN⟩ := id hs'
  have tri : ∀ g ∈ loc F P, (cj X s g).val 1 0 = 0 := fun g hg => (e g hg).1
  have n0 : ∀ g ∈ loc F P, (cj X s g).val 0 0 ≠ 0 := fun g hg => left_ne_zero_of_mul (diag_mul_ne_zero_of_upper_triangular _ (tri g hg))
  have m0 : IsHom (loc F P) fun g => (cj X s g).val 0 0 := fun x hx y hy => by
    simp [h x hx y hy, Matrix.mul_apply, Fin.sum_univ_two, tri y hy]
  let δ : G → (ZMod l)ˣ := fun g => if z : g ∈ loc F P then (Units.mk0 _ (n0 g z))⁻¹ else 1
  have δv : ∀ g ∈ loc F P, (δ g : ZMod l) * (cj X s g).val 0 0 = 1 := fun g hg => by
    simp [δ, hg, n0 g hg]
  have δ1 : ∀ g ∈ loc F P, cj X s g = 1 → δ g = 1 := fun g hg z => Units.ext (by
    simpa [z] using δv g hg)
  have hδ : IsOpenKernelHom (loc F P) δ := ⟨fun x hx y hy => Units.ext (by
      have a := δv x hx
      have b := δv y hy
      have c := δv _ (mul_mem hx hy)
      have m := m0 x hx y hy
      dsimp only at m
      rw [m] at c
      rw [Units.val_mul]
      have n := mul_ne_zero (n0 x hx) (n0 y hy)
      refine mul_right_cancel₀ n ?_
      linear_combination c - (δ y : ZMod l) * (cj X s y).val 0 0 * a - b),
    N, fN, fun g hg => δ1 g hg.1 (hN g hg)⟩
  let c : G → ℤ_[l]ˣ := fun g => om l (δ g)
  have hc : IsHom (loc F P) c := fun x hx y hy => by simp only [c]; rw [hδ.1 x hx y hy, map_mul]
  have smc : Sm (loc F P) c := ⟨N, fN, fun g a b => by simp only [c]; rw [δ1 g a (hN g ⟨a, b⟩), map_one]⟩
  let s₁ : Rep 2 (ZMod l) := fun g => sc (δ g) * s g
  have hs₁ : IsOpenKernelHom (loc F P) s₁ := fz_tw hδ hs
  have cs : ∀ g, cj X s₁ g = sc (δ g) * cj X s g := fun g => conj_scalar_mul₂ X _ _
  have dt : ∀ g, (s g).val.det = (cj X s g).val.det := fun g => (Matrix.det_units_conj X _).symm
  have dtt : ∀ g ∈ loc F P, (s g).val.det = (cj X s g).val 0 0 * (cj X s g).val 1 1 := fun g hg => by
    rw [dt, Matrix.det_fin_two, tri g hg, mul_zero, sub_zero]
  have d₁ : ∀ g ∈ loc F P, eb l g * (s₁ g).val.det = 1 := fun g hg => by
    simp only [s₁]
    rw [sc_det, dtt g hg]
    have a := δv g hg
    have b := (e g hg).2
    change eb l g * (cj X s g).val 1 1 = (cj X s g).val 0 0 at b
    linear_combination (δ g : ZMod l) ^ 2 * (cj X s g).val 0 0 * b + ((δ g : ZMod l) * (cj X s g).val 0 0 + 1) * a
  have st : KhareWintenbergerLifts.T.StSh F P s₁ := ⟨X, fun _ => 1, ⟨fun _ _ _ _ => by simp, F, K.1, fun _ _ => rfl⟩, fun g hg => by
      have a : X * s₁ g * X⁻¹ = sc (δ g) * cj X s g := cs g
      rw [a, sc_val, sc_val]
      exact ⟨by rw [tri g hg, mul_zero], by simpa using δv g hg⟩, g₀, m₀, by
      have a : X * s₁ g₀ * X⁻¹ = sc (δ g₀) * cj X s g₀ := cs g₀
      rw [a, sc_val]
      exact mul_ne_zero (δ g₀).ne_zero n₂⟩
  have U₁ : IsUniv E (loc F P) (push i s₁) R (tw R c ρ) := univ_tw U hc smc fun A g hg => by
    simp only [map_residue_scalar_eq A i, c, units_map_toZMod_teichmullerCharacter, push, s₁, map_mul]
  obtain ⟨Z, gz, kz, dz, pz⟩ := hB l E F P i s₁ R (tw R c ρ) hl K fd hs₁ d₁ U₁ st
  have cw : ∀ g ∈ loc F P, c g ^ 2 = w g := fun g hg => by
    refine teich_eq (by simp only [c]; rw [← pow_mul, mul_comm, pow_mul, teichmullerCharacter_pow_sub_one, one_pow]) (tch.ord g hg) ?_
    have hd := d g hg
    rw [SerreNebentypus.eZ, dtt g hg] at hd
    have a := δv g hg
    have b := (e g hg).2
    change eb l g * (cj X s g).val 1 1 = (cj X s g).val 0 0 at b
    simp only [c, Units.val_pow_eq_pow_val, map_pow, toZMod_teichmullerCharacter]
    linear_combination (-(δ g : ZMod l) ^ 2) * hd + (δ g : ZMod l) ^ 2 * PadicInt.toZMod (w g : ℤ_[l]) * (cj X s g).val 0 0 * b +
      PadicInt.toZMod (w g : ℤ_[l]) * ((δ g : ZMod l) * (cj X s g).val 0 0 + 1) * a
  refine ⟨Z, gz, kz, le_trans (Ideal.span_le.2 ?_) dz, ?_⟩
  · rintro _ ⟨g, hg, rfl⟩
    refine Ideal.subset_span ⟨g, hg, ?_⟩
    have e1 : jA R (w g : ℤ_[l]) = ((Units.map (jA R).toMonoidHom (c g) : R.Rˣ) : R.R) ^ 2 := by
      rw [← cw g hg]; simp
    have e2 : (tw R c ρ g).val.det = ((Units.map (jA R).toMonoidHom (c g) : R.Rˣ) : R.R) ^ 2 * (ρ g).val.det :=
      sc_det _ _
    rw [e2, SerreNebentypus.eO, map_mul, algebraMap_zE_eq_jA, e1]; ring
  · rintro y hy g hg h1
    have b := δ1 g (ile hg) (by simp [cj, h1])
    have c1 : c g = 1 := by simp only [c]; rw [b, map_one]
    have e1 : s₁ g = 1 := by simp [s₁, b, h1]
    have e2 : tw R c ρ g = ρ g := by simp [tw, c1]
    have := pz y hy g hg e1
    rwa [e2] at this
end TotallyRealModularity.NebentypusAwayFromL
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField Complex
open NumberField.InfinitePlace.Completion
open AutomorphicRepresentationsGL (Cusp)
open PolarisedDeformation (Sph UnramifiedWithFrobeniusCharpoly)
open EllipticTateModule (IsOpenKernelHom SplC)
noncomputable section
namespace TotallyRealModularity.SerreNebentypus
def IsCasimirZeroCentralInvariant {F : Type} [Field F] [NumberField F] (φ : GT.G F → ℂ) : Prop := GT.IsCusp φ ∧
  ∀ (w : InfinitePlace F) (hw : w.IsReal), GT.SmoothAt (GT.jInf w (ringEquivRealOfIsReal hw)) φ ∧
    (∀ g, GT.casimir (GT.lie (GT.jInf w (ringEquivRealOfIsReal hw))) φ g = 0) ∧
    ∀ (t : ℝˣ) g, φ (g * GT.jInf w (ringEquivRealOfIsReal hw) (GT.diag t t)) = φ g
def IsModularWeightTwoPrimeToL {l : ℕ} [Fact l.Prime] (F : Fld) [NumberField F] (ι : Ql l ≃+* ℂ) (R : Rep 2 (Ol l)) : Prop :=
  ∃ π : Cusp F (Fin 2), QuaternionJacquetLanglands.IsWeightTwo π ∧ (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Sph π P) ∧
    ∃ B : Finset ℕ, ∀ P hP, Off B P → Sph π P ∧ UnramifiedWithFrobeniusCharpoly ι F P R (hp2 π P hP)
namespace T
def WeightTwoCasimirZeroFormExists : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (π : Cusp F (Fin 2)), QuaternionJacquetLanglands.IsWeightTwo π →
  ∃ φ : GT.G F → ℂ, IsCasimirZeroCentralInvariant φ ∧ IsOpen {k | ∀ g, φ (g * TotallyRealEllipticStatement.jAf k) = φ g} ∧
    ∀ v, (π.loc v).Sph → TotallyRealEllipticStatement.UnramifiedAt φ v ∧ TotallyRealEllipticStatement.HeckeEigen φ v ((√(q v) : ℝ) * (RamanujanSelberg.satR π v).sum)
def CasimirZeroToWeightTwo : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (φ : GT.G F → ℂ), IsCasimirZeroCentralInvariant φ →
  ∃ ψ, IsCasimirZeroCentralInvariant ψ ∧ Keep φ ψ ∧ ∀ w hw, IsLowestWeightTwoAt ψ w hw
def ToWeightTwoOfLowering : Prop := GT.Main → Low → CasimirZeroToWeightTwo
def NebentypusFormOfModel : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (k : Fld) [NumberField k] (σ : k ≃+* F)
  (π : Cusp k (Fin 2)), QuaternionJacquetLanglands.IsWeightTwo π → ∃ φ : GT.G F → ℂ, IsWeightTwoCuspFormWithCharacter φ ∧ ∀ (v : Pl F) (u : Pl k),
    (∀ x, x ∈ u.asIdeal ↔ RingOfIntegers.mapRingHom (σ : k →+* F) x ∈ v.asIdeal) → (π.loc u).Sph →
    IsSphericalHeckeEigenvector φ v ((√(q u) : ℝ) * (RamanujanSelberg.satR π u).sum)
def FormTOf : Prop := RamanujanSelberg.Tr → WeightTwoIffInfinitesimalCharacter → WeightTwoCasimirZeroFormExists → CasimirZeroToWeightTwo → NebentypusFormOfModel
def Desc : Prop := ∃ C : ℕ, ∀ (l : ℕ) [Fact l.Prime] (F F₀ : Fld) [NumberField F] (ι : Ql l ≃+* ℂ) (R : Rep 2 (Ol l))
  (r : Rep 2 (ZMod l)), TR F → C < l → SolStep F F₀ → TR F₀ → UnramIn l F₀ → IsRep (Gal F) R →
  (∃ B : Finset ℕ, ∀ P : Ideal Zb, P.IsMaximal → Off B P → Unram F P R) →
  (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → TameTaylorWilesSystems.Box 2 1 F P R ∧ IsFlatOnInertia P r) → DualRed (Gal F) R r → IsBigResidualCyclotomicDet F₀ r →
  (∀ g ∈ Gal F₀, eps l g * (gen R g).val.det = 1) → IsModularWeightTwoPrimeToL F ι R
def DescOf : Prop := FontaineMazurFlatLevelPrimeToL → ShapeF → AdequacyOfBigResidualImage → HilbertGaloisRepresentation.WeightTwoHilbertGaloisRepExists → CyclicDescentTotallyReal → TotallyRealAndCMFunctoriality.FunctorialityTheorems → CyclicBaseChange.Adj → TrEq → BaseChangeInductionTraces → TotallyRealFunctoriality.WeakBaseChangeRealOrCM → Desc
end T
end TotallyRealModularity.SerreNebentypus
end
end
section

open scoped Matrix Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing TotallyRealModularity.SerreNebentypus
open PolarisedDeformation (integralCyclotomicChar One loI lam IsCop)
open TotallyRealModularity.InverseCyclotomicDetLifts (det_push)

namespace TotallyRealModularity.NebentypusGlobalDeformations
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {F : Fld} {T : Finset (Ideal Zb)} {ρb : Rep 2 (kl l)}
  {w : G → ℤ_[l]ˣ}

theorem fixedDetGlobalLift_push {B A : CompleteNoetherianLocalAlgebra E} {s : Rep 2 B.R} (h : IsNebentypusGlobalLift w F T ρb B s) (f : B.R →ₐ[OE E] A.R) :
    IsNebentypusGlobalLift w F T ρb A (push (f : B.R →+* A.R) s) := by
  refine ⟨lift_push h.lift f fun _ hx => map_max f hx, fun g hg => ?_, fun P hP hO g hg => ?_⟩
  · have := congrArg f (h.det g hg)
    rw [map_mul, AlgHom.commutes, map_one] at this
    rw [det_push]
    exact this
  · change Matrix.GeneralLinearGroup.map _ (s g) = 1
    rw [h.unr P hP hO g hg, map_one]

def IsUniversalNebentypusLift (w : G → ℤ_[l]ˣ) (F : Fld) (T : Finset (Ideal Zb)) (ρb : Rep 2 (kl l)) (R : CompleteNoetherianLocalAlgebra E) (ρ : Rep 2 R.R) : Prop :=
  IsNebentypusGlobalLift w F T ρb R ρ ∧ ∀ (A : CompleteNoetherianLocalAlgebra E) (σ : Rep 2 A.R), IsNebentypusGlobalLift w F T ρb A σ →
    ∃! f : R.R →ₐ[OE E] A.R, ∀ g ∈ Gal F, push (f : R.R →+* A.R) ρ g = σ g

theorem frame (fd : FiniteDimensional ℚ_[l] E) {R : CompleteNoetherianLocalAlgebra E} {ρ : Rep 2 R.R} (h : IsUniversalNebentypusLift w F T ρb R ρ) :
    ∃ (C : CompleteNoetherianLocalAlgebra E) (r : Rep 2 C.R) (γ : T → GL (Fin 2) C.R), IsFr w F T ρb C r γ := by
  classical
  let e := Fintype.equivFin (T × Fin 2 × Fin 2)
  obtain ⟨⟨C, f, x, hc⟩, -⟩ := PolarisedDeformation.C.cop l E Unit (fun _ => R) (Fintype.card (T × Fin 2 × Fin 2)) fd
  let j := f ()
  have hx0 : ∀ k, rr C (x k) = 0 := fun k => RingHom.mem_ker.1 (by rw [ker_residueMap]; exact hc.mem k)
  have hm : ∀ (P : T) i i', rr C ((1 + Matrix.of fun i i' => x (e (P, i, i')) :
      Matrix (Fin 2) (Fin 2) C.R) i i') = (1 : GL (Fin 2) (kl l)).val i i' := fun P i i' => by
    by_cases hi : i = i' <;> simp [Matrix.add_apply, hi, hx0]
  choose γ hγ using fun P : T => GL_lift C (1 + Matrix.of fun i i' => x (e (P, i, i'))) 1 (hm P)
  refine ⟨C, push (j : R.R →+* C.R) ρ, γ, fixedDetGlobalLift_push h.1 j, fun P i i' => ?_, fun A σ γ' hσ hγ' => ?_⟩
  · rw [hγ P]; simpa using hc.mem _
  · obtain ⟨f₀, hf₀, hu⟩ := h.2 A σ hσ
    obtain ⟨φ, ⟨h1, h2⟩, h3⟩ := hc.up A (fun _ => f₀)
      (fun k => ((γ' (e.symm k).1).val - 1) (e.symm k).2.1 (e.symm k).2.2) fun k => hγ' _ _ _
    have hφj : φ.comp j = f₀ := h1 ()
    refine ⟨φ, ⟨fun g hg => ?_, fun P => ?_⟩, fun ψ ⟨k1, k2⟩ => h3 ψ ⟨fun _ => ?_, fun k => ?_⟩⟩
    · rw [InverseCyclotomicDetLifts.push_push, ← hf₀ g hg, ← hφj]; rfl
    · refine Units.ext (Matrix.ext fun i i' => ?_)
      have := h2 (e (P, i, i'))
      simp only [Equiv.symm_apply_apply] at this
      change φ ((γ P).val i i') = _
      rw [hγ P, Matrix.add_apply, map_add, Matrix.of_apply, this, Matrix.sub_apply]
      by_cases hi : i = i' <;> simp [Matrix.one_apply, hi]
    · refine hu _ fun g hg => ?_
      rw [← k1 g hg, InverseCyclotomicDetLifts.push_push]; rfl
    · have := congrArg (fun u : GL (Fin 2) A.R => u.val (e.symm k).2.1 (e.symm k).2.2) (k2 (e.symm k).1)
      change ψ ((γ (e.symm k).1).val _ _) = _ at this
      rw [hγ, Matrix.add_apply, map_add, Matrix.of_apply] at this
      simp only [Prod.mk.eta, Equiv.apply_symm_apply] at this
      rw [Matrix.sub_apply, ← this]
      by_cases hi : (e.symm k).2.1 = (e.symm k).2.2 <;> simp [Matrix.one_apply, hi]

theorem univ (h : NebentypusResidualData w F T E ρb) : ∃ (R : CompleteNoetherianLocalAlgebra E) (ρ : Rep 2 R.R), IsUniversalNebentypusLift w F T ρb R ρ := by
  obtain ⟨B, hB⟩ := PolarisedDeformation.df2.exists_finset_off_imp_out_and_not_same F T h.reps.1 (Fin.elim0 : Fin 0 → Ideal Zb) (fun i => i.elim0)
  let Z : Set G := {g | ∃ P : Ideal Zb, P.IsMaximal ∧ PolarisedDeformation.GreenbergWilesCohomology.Out F T P ∧ g ∈ Ine P ⊓ Gal F}
  obtain ⟨R₀, ρ₀, hU⟩ := PolarisedDeformation.df2.univExZ h.fd (Gal F) Z (fun g ⟨_, _, _, hg⟩ => hg.2) ρb h.ovr
    (fun g ⟨P, hP, hO, hg⟩ => h.unr P hP hO g hg) (fun N' fN' => by
      obtain ⟨Γ, h1, h2⟩ := PolarisedDeformation.df2.mazur_condition_of_trivial_on_inertia (Fact.out : l.Prime) F h.tr.1 B N' fN'
      exact ⟨Γ, h1, fun Q' _ f hf hs hz hp => h2 Q' f hf hs
        (fun P hP hB' g hg => hz g ⟨P, hP, (hB P hB').1, hg⟩) hp⟩)
  have hred : ∀ g ∈ Gal F, (rr R₀).mapMatrix (ρ₀ g).val = (ρb g).val := fun g hg =>
    congrArg Units.val ((red_iff R₀ _ _).1 (hU.1.1.red g hg))
  have hJ : dI w (Gal F) R₀ ρ₀ ≤ maximalIdeal R₀.R := by
    refine Ideal.span_le.2 ?_
    rintro _ ⟨g, hg, rfl⟩
    rw [SetLike.mem_coe, ← ker_residueMap, RingHom.mem_ker, map_sub, map_mul, residueMap_algebraMap₃, RingHom.map_det,
      hred g hg, map_one, h.det g hg, sub_self]
  let R := quotientCompleteLocal R₀ _ hJ
  let π : R₀.R →ₐ[OE E] R.R := Ideal.Quotient.mkₐ (OE E) _
  refine ⟨R, push (π : R₀.R →+* R.R) ρ₀, ⟨lift_push hU.1.1 π fun _ hr => map_max π hr,
    fun g hg => ?_, fun P hP hO g hg => ?_⟩, fun A σ hσ => ?_⟩
  · have : π (algebraMap _ R₀.R (eO w E g) * (ρ₀ g).val.det - 1) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨g, hg, rfl⟩)
    rw [map_sub, map_mul, AlgHom.commutes, map_one, sub_eq_zero] at this
    rw [det_push]
    exact this
  · change Matrix.GeneralLinearGroup.map _ (ρ₀ g) = 1
    rw [hU.1.2 g ⟨P, hP, hO, hg⟩, map_one]
  · obtain ⟨f₀, hf₀, hu⟩ := hU.2 A σ hσ.lift fun g ⟨P, hP, hO, hg⟩ => hσ.unr P hP hO g hg
    have hk : dI w (Gal F) R₀ ρ₀ ≤ RingHom.ker f₀ := by
      refine Ideal.span_le.2 ?_
      rintro _ ⟨g, hg, rfl⟩
      rw [SetLike.mem_coe, RingHom.mem_ker, map_sub, map_mul, AlgHom.commutes, map_one, sub_eq_zero]
      have := hσ.det g hg
      rw [← hf₀ g hg, det_push] at this
      exact this
    refine ⟨Ideal.Quotient.liftₐ _ f₀ hk, fun g hg => ?_, fun f' hf' => ?_⟩
    · rw [InverseCyclotomicDetLifts.push_push, ← hf₀ g hg]; rfl
    · refine Ideal.Quotient.algHom_ext _ (hu (f'.comp π) fun g hg => ?_)
      rw [← hf' g hg, InverseCyclotomicDetLifts.push_push, AlgHom.comp_toRingHom]

end TotallyRealModularity.NebentypusGlobalDeformations
end
section

open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Module TotallyRealModularity.SerreNebentypus TotallyRealModularity.TraceZeroAdjoint
open PolarisedDeformation (integralCyclotomicChar Ad)
open TotallyRealModularity.KhareWintenbergerLifts (M0 IsAd)

noncomputable section
namespace TotallyRealModularity.NebentypusGlobalDeformations
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {F : Fld} {T : Finset (Ideal Zb)} {ρb : Rep 2 (kl l)}
  {w : G → ℤ_[l]ˣ}

lemma twistedCyclotomic_eq_cyclotomic_of_eq_one {g : G} (hw : w g = 1) : eO w E g = integralCyclotomicChar E g := by
  apply Subtype.ext
  simp [eO, zE, hw]

variable (D : Ad E F F ρb) (h : NebentypusResidualData w F T E ρb)
include h

lemma rho_hom : IsHom (Gal F) D.ρ := IsHom.of_push D.ι.injective h.ovr.1 D.ρ_eq
lemma two_ne : (2 : D.k) ≠ 0 := fun h2 => by
  obtain ⟨m, hm⟩ := ((Fact.out : l.Prime).eq_two_or_odd').resolve_left h.two
  have hl : (l : D.k) = 0 := D.ι.injective (by rw [map_natCast, map_zero, CharP.cast_eq_zero])
  have e := congrArg (Nat.cast : ℕ → D.k) hm
  rw [hl] at e
  push_cast at e
  rw [h2, zero_mul, zero_add] at e
  exact one_ne_zero e.symm
lemma e_det {g : G} (hg : g ∈ Gal F) : algebraMap (OE E) D.k (eO w E g) * (D.ρ g).val.det = 1 :=
  D.ι.injective (by
    have := h.det g hg
    rw [← D.ρ_eq g hg] at this
    rw [map_mul, map_one, PolarisedDeformation.df4.ι_alg, RingHom.map_det]
    exact this)

theorem setup : PolarisedDeformation.GreenbergWilesCohomology.Setup l F D.k (M0 D.k) (M0 D.k) (aD D) (aD' D) (TraceForm₂ D.k) T where
  prime := Fact.out
  tr := h.tr
  fin := PolarisedDeformation.df4.fin_k h.fd
  char := D.ι.injective (by rw [map_natCast, map_zero, CharP.cast_eq_zero])
  fd := inferInstance
  fd' := inferInstance
  hom g hg x hx := by
    show cn (D.ρ (g * x)) = cn (D.ρ g) * cn (D.ρ x)
    rw [rho_hom D h g hg x hx, conjAction_mul₂]
  hom' g hg x hx := by
    have e1 : aD D (g * x) = aD D g * aD D x := by
      show cn (D.ρ (g * x)) = cn (D.ρ g) * cn (D.ρ x)
      rw [rho_hom D h g hg x hx, conjAction_mul₂]
    ext1 X
    show aD' D (g * x) X = aD' D g (aD' D x X)
    simp only [aD'_apply, map_smul, smul_smul, e1, PolarisedDeformation.df3.e_mul]
    rw [mul_comm (D.e x)]
    rfl
  sm := by
    obtain ⟨N, hN, hN1⟩ := h.ovr.2.1
    refine ⟨N, hN, fun g hg hgN => ?_⟩
    show cn (D.ρ g) = 1
    rw [PolarisedDeformation.df4.ρ_one D hg (hN1 g hg hgN), conjAction_one₂]
  left m hm := nd (two_ne D h) hm
  right m' hm := nd (two_ne D h) fun Y => by
    rw [traceForm_apply₃, Matrix.trace_mul_comm, ← traceForm_apply₃]; exact hm Y
  tw g hg n hn m m' := by
    rw [aD'_apply, map_smul, PolarisedDeformation.df3.e_cyc D hn, smul_eq_mul]
    congr 1
    rw [traceForm_apply₃, traceForm_apply₃]
    show ((D.ρ g).val * m.1 * (D.ρ g)⁻¹.val * ((D.ρ g).val * m'.1 * (D.ρ g)⁻¹.val)).trace = _
    rw [show (D.ρ g).val * m.1 * (D.ρ g)⁻¹.val * ((D.ρ g).val * m'.1 * (D.ρ g)⁻¹.val) =
      (D.ρ g).val * (m.1 * m'.1) * (D.ρ g)⁻¹.val by simp [Matrix.mul_assoc], trace_conj_GL2]
  reps := h.reps
  ne := h.ne
  ell := h.ell
  unr P hP hO g hg := by
    show cn (D.ρ g) = 1
    rw [PolarisedDeformation.df4.ρ_one D hg.2 (h.unr P hP hO g hg), conjAction_one₂]

lemma rk_le {c : G} (hc : c ∈ Gal F) (cc : PolarisedDeformation.GreenbergWilesCohomology.Conj c) : PolarisedDeformation.GreenbergWilesCohomology.rk (aD D) c ≤ 1 := by
  have hsq : D.ρ c * D.ρ c = 1 := by
    rw [← rho_hom D h c hc c hc, PolarisedDeformation.df3.conj_sq cc]
    simpa using (rho_hom D h).one
  have hM : (D.ρ c).val * (D.ρ c).val = 1 := congrArg Units.val hsq
  have hd : (D.ρ c).val.det = -1 := by
    have := e_det D h hc
    rw [twistedCyclotomic_eq_cyclotomic_of_eq_one (h.even c hc cc), ← PolarisedDeformation.df4.e_eq D c, e_conj D cc] at this
    linear_combination -this
  have hinv : (D.ρ c)⁻¹ = D.ρ c := inv_eq_of_mul_eq_one_left hsq
  let m : M0 D.k := ⟨(D.ρ c).val, mem_ker_traceLinearMap.2 (m_tr hM hd)⟩
  have hle : LinearMap.range ((LinearMap.id : M0 D.k →ₗ[D.k] M0 D.k) + (aD D c : M0 D.k →ₗ[D.k] M0 D.k)) ≤
      Submodule.span D.k {m} := by
    rintro _ ⟨X, rfl⟩
    rw [Submodule.mem_span_singleton]
    refine ⟨(X.1 * (D.ρ c).val).trace, Subtype.ext ?_⟩
    show (X.1 * (D.ρ c).val).trace • (D.ρ c).val = X.1 + (D.ρ c).val * X.1 * (D.ρ c)⁻¹.val
    rw [hinv]
    exact (rng_key hM hd (mem_ker_traceLinearMap.1 X.2)).symm
  exact (Submodule.finrank_mono hle).trans ((finrank_span_le_card ({m} : Set (M0 D.k))).trans (by simp))

lemma h0 : PolarisedDeformation.GreenbergWilesCohomology.H0 F (aD' D) ⊆ {0} := by
  intro m hm
  have hcomm : ∀ g ∈ Gal F ⊓ Gal (cyc l), (D.ρ g).val * m.1 = m.1 * (D.ρ g).val := fun g hg => by
    have e1 : D.e g = 1 := by
      simpa using PolarisedDeformation.df3.e_cyc D (g := g) (n := 1) (fun z hz => by
        rw [pow_one]; exact mem_Gal.1 hg.2 z (IntermediateField.subset_adjoin _ _ hz))
    have e2 := hm g hg.1
    rw [aD'_apply, e1, one_smul] at e2
    have e3 : (D.ρ g).val * m.1 * (D.ρ g)⁻¹.val = m.1 := congrArg Subtype.val e2
    conv_rhs => rw [← e3]
    rw [Matrix.mul_assoc _ _ (D.ρ g).val, Units.inv_mul, Matrix.mul_one]
  have hsp := PolarisedDeformation.df3.span_desc (by norm_num) D.ι (H := Gal F ⊓ Gal (cyc l)) (ρb := ρb) (fun g => (D.ρ g).val)
    (fun x hx y hy => h.ovr.1 x hx.1 y hy.1) h.irr (fun g hg => by rw [← D.ρ_eq g hg.1]; rfl)
  have hall : ∀ Y : Matrix (Fin 2) (Fin 2) D.k, Y * m.1 = m.1 * Y := fun Y => by
    have hY : Y ∈ Submodule.span D.k ((fun g => (D.ρ g).val) '' (Gal F ⊓ Gal (cyc l) : Subgroup G)) := hsp ▸ Submodule.mem_top
    induction hY using Submodule.span_induction with
    | mem x hx => obtain ⟨g, hg, rfl⟩ := hx; exact hcomm g hg
    | zero => simp
    | add x y _ _ hx hy => rw [Matrix.add_mul, Matrix.mul_add, hx, hy]
    | smul a x _ hx => rw [Matrix.smul_mul, Matrix.mul_smul, hx]
  obtain ⟨c, hc⟩ := Matrix.mem_range_scalar_of_commute_single (M := m.1) fun i j _ => hall _
  have ht := mem_ker_traceLinearMap.1 m.2
  rw [← hc] at ht
  simp at ht
  have hc0 : c = 0 := ht.resolve_left (two_ne D h)
  exact Subtype.ext (by rw [← hc, hc0]; simp)

end TotallyRealModularity.NebentypusGlobalDeformations
namespace TotallyRealModularity
theorem NebentypusGlobalDeformations.traceZeroAdjoint_holds₂ : SerreNebentypus.T.NebentypusTraceZeroAdjoint := fun _ _ w E F T ρb h => by
  obtain ⟨D⟩ := TraceZeroAdjoint.ad_ne h.fd h.ovr
  exact ⟨D, TraceZeroAdjoint.aD D, TraceZeroAdjoint.aD' D, TraceZeroAdjoint.TraceForm₂ D.k, fun g _ X => rfl, NebentypusGlobalDeformations.setup D h, fun c hc cc => NebentypusGlobalDeformations.rk_le D h hc cc,
    NebentypusGlobalDeformations.h0 D h, TraceZeroAdjoint.fr3⟩
end TotallyRealModularity
end
end
section

open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A Module IsLocalRing TrivSqZeroExt PolarisedDeformation.df4 TotallyRealModularity.SerreNebentypus TotallyRealModularity.TraceZeroAdjoint
open PolarisedDeformation (integralCyclotomicChar Ad One Cls AreUniversalLocalLifts loI lam)
open TotallyRealModularity.KhareWintenbergerLifts (M0 IsAd)

noncomputable section
namespace TotallyRealModularity.NebentypusGlobalDeformations
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {F : Fld} {T : Finset (Ideal Zb)} {ρb : Rep 2 (kl l)}
  {D : Ad E F F ρb} [Finite D.k] {w : G → ℤ_[l]ˣ}

lemma ρ0_hom (h : NebentypusResidualData w F T E ρb) : IsHom (Gal F) (ρ0 D) := fun x hx y hy => by
  simp only [ρ0, push]; rw [rho_hom D h x hx y hy, map_mul]
lemma traceZeroAdjointRep_smooth (h : NebentypusResidualData w F T E ρb) {H : Subgroup G} (hH : H ≤ Gal F) : Sm H (ρ0 D) :=
  smooth_of_smooth_pair h.ovr.2.1 h.ovr.2.1 fun g hg h1 _ => by
    simp only [ρ0, push]; rw [ρ_one D (hH hg) (h1 (hH hg)), map_one]
lemma ρ0_lift (h : NebentypusResidualData w F T E ρb) {H : Subgroup G} (hH : H ≤ Gal F) :
    IsLift E H ρb (maximalIdeal (DualNumberObject D).R) (ρ0 D) :=
  lift_of D hH (fun x hx y hy => ρ0_hom h x (hH hx) y (hH hy)) (traceZeroAdjointRep_smooth h hH) fun _ _ => gm_rho_gm_il D _

lemma snd_eq_zero_of_isUniv_trivial_lift (h : NebentypusResidualData w F T E ρb) {A : CompleteNoetherianLocalAlgebra E} {ρv : Rep 2 A.R} {H : Subgroup G} (hH : H ≤ Gal F)
    (hU : IsUniv E H ρb A ρv) (u : A.R →ₐ[OE E] (DualNumberObject D).R)
    (hu : ∀ g ∈ H, push (u : A.R →+* (DualNumberObject D).R) ρv g = ρ0 D g) (m : A.R) : snd (u m) = 0 := by
  have h0 : ∀ g ∈ H, push ((il D).comp (res D A) : A.R →+* (DualNumberObject D).R) ρv g = ρ0 D g := fun g hg => by
    rw [ρ0, push, push, ← lift_red D hH hU.1 hg]; rfl
  rw [(hU.2 (DualNumberObject D) (ρ0 D) (ρ0_lift h hH)).unique hu h0]; rfl

variable {a : G → M0 D.k ≃ₗ[D.k] M0 D.k} {z : (Gal F → M0 D.k) × (T → M0 D.k)}

lemma fixedDetGlobalLift_dualNumber_of_cocycle (h : NebentypusResidualData w F T E ρb) (hA : IsAd D a) (hz : z ∈ PolarisedDeformation.GreenbergWilesCohomology.FramedCocycles F a T ∅ fun _ => 0) :
    IsNebentypusGlobalLift w F T ρb (DualNumberObject D) (TraceZeroAdjoint.sg z) := by
  obtain ⟨⟨h1, N, fN, h2⟩, h3, h4, -⟩ := hz
  have hom : IsHom (Gal F) (TraceZeroAdjoint.sg (D := D) z) := fun x hx y hy => by
    have e : cb z (x * y) = cb z x + D.ad x (cb z y) := by
      rw [cochain_apply_of_mem z hx, cochain_apply_of_mem z hy, cochain_apply_of_mem z (mul_mem hx hy), ad_a hA hx]
      exact congrArg Subtype.val (h1 ⟨x, hx⟩ ⟨y, hy⟩)
    simp only [TraceZeroAdjoint.sg]
    rw [e, I0_add, ρ0_hom h x hx y hy, mul_assoc, mul_assoc, ← mul_assoc (ρ0 D x), ρ0_conj D hx, mul_assoc]
  refine ⟨lift_of D le_rfl hom ?_ fun g hg => ?_, fun g hg => ?_, fun P hP ho g hg => ?_⟩
  · refine smooth_of_smooth_pair (f := fun g => I0 D (cb z g)) (H := Gal F)
      ⟨N, fN, fun g hg h' => ?_⟩ (traceZeroAdjointRep_smooth (D := D) h le_rfl) fun g hg e1 e2 => ?_
    · beta_reduce; rw [cochain_apply_of_mem z hg, h2 ⟨g, hg⟩ h']; exact I0_zero D
    · simp only [TraceZeroAdjoint.sg]; rw [e1 hg, e2 hg, mul_one]
  · simp only [TraceZeroAdjoint.sg]
    rw [map_mul, (one_iff D).1 (I0_one D _), one_mul]
    exact gm_rho_gm_il D _
  · simp only [TraceZeroAdjoint.sg]
    rw [Units.val_mul, Matrix.det_mul, I0_det ?_, one_mul]
    · have e := congrArg (il D) (e_det D h hg)
      rw [map_mul, map_one] at e
      have e1 : algebraMap (OE E) (DualNumberObject D).R (eO w E g) = il D (algebraMap _ D.k (eO w E g)) :=
        (AlgHom.commutes _ _).symm
      have e2 : (ρ0 D g).val.det = il D (D.ρ g).val.det :=
        ((il D : D.k →+* (DualNumberObject D).R).map_det (D.ρ g).val).symm
      rw [e1, e2]; exact e
    · rw [cochain_apply_of_mem z hg]; exact mem_ker_traceLinearMap.1 (z.1 ⟨g, hg⟩).2
  · simp only [TraceZeroAdjoint.sg]
    have hc : cb z g = 0 := by
      rw [cochain_apply_of_mem z hg.2, h4 P hP ho (fun _ h => absurd h (Finset.notMem_empty _)) _ hg.1]; rfl
    rw [hc, I0_zero, one_mul, ρ0, push, ρ_one D hg.2 (h.unr P hP ho g hg), map_one]

theorem cnt_aux (h : NebentypusResidualData w F T E ρb) {Rv : T → CompleteNoetherianLocalAlgebra E} {ρv : ∀ P, Rep 2 (Rv P).R} {C : CompleteNoetherianLocalAlgebra E} {r : Rep 2 C.R}
    {γ : T → GL (Fin 2) C.R} {f : ∀ P, (Rv P).R →ₐ[OE E] C.R} {g : ℕ} {x : Fin g → C.R}
    (hA : IsAd D a) (hL : AreUniversalLocalLifts F ρb Rv ρv) (hF : IsFr w F T ρb C r γ) (hC : Cls F ρv r γ f)
    (hm : maximalIdeal C.R = loI f (fun _ => maximalIdeal _) ⊔ Ideal.span (Set.range x) ⊔ lam C) :
    finrank D.k (Submodule.span D.k (PolarisedDeformation.GreenbergWilesCohomology.FramedCocycles F a T ∅ fun _ => 0)) + T.card ≤ g := by
  rw [PolarisedDeformation.df4.span_Zc_eq_framedCocycleSubspace]
  set W := PolarisedDeformation.df4.FramedCocycleSubspace F a T ∅ (fun _ => 0) with hW
  have ex : ∀ p : W × (T → D.k), ∃ φ : C.R →ₐ[OE E] (DualNumberObject D).R,
      (∀ s ∈ Gal F, push (φ : C.R →+* (DualNumberObject D).R) r s = TraceZeroAdjoint.sg p.1.1 s) ∧
      ∀ P, Matrix.GeneralLinearGroup.map (φ : C.R →+* (DualNumberObject D).R) (γ P) = gp p.1.1 p.2 P :=
    fun p => (hF.2.2 (DualNumberObject D) _ _ (fixedDetGlobalLift_dualNumber_of_cocycle h hA p.1.2) (fun P => I0_one D _)).exists
  choose u u1 u2 using ex
  have hloc : ∀ p P m, snd (u p (f P m)) = 0 := fun p P m => by
    refine snd_eq_zero_of_isUniv_trivial_lift h inf_le_right (hL P) ((u p).comp (f P)) (fun s hs => ?_) m
    rw [push_cls hC (u p) P s hs, ← cj_gp_sg_eq_of_mem_loc hA p.1.2 p.2 P hs]
    simp only [cj]
    rw [u1 p s hs.2, u2 p P]
  let Ψ : W × (T → D.k) → (Fin g → D.k) := fun p i => snd (u p (x i))
  have hinj : Function.Injective Ψ := fun p p' e => by
    have hu : u p = u p' := agree f x hm _ _ (hloc p) (hloc p') fun i => congrFun e i
    have c1 : ∀ s (hs : s ∈ Gal F), cb p.1.1 s = cb p'.1.1 s := fun s hs => by
      have e1 := (u1 p s hs).symm.trans (hu ▸ u1 p' s hs)
      exact I0_inj D (mul_right_cancel e1)
    have c2 : ∀ P, (p.1.1.2 P).1 + p.2 P • (1 : Matrix (Fin 2) (Fin 2) D.k) = (p'.1.1.2 P).1 + p'.2 P • 1 :=
      fun P => I0_inj D ((u2 p P).symm.trans (hu ▸ u2 p' P))
    have ht : ∀ P, p.2 P = p'.2 P := fun P => by
      have e1 := congrArg Matrix.trace (c2 P)
      simp only [Matrix.trace_add, Matrix.trace_smul, mem_ker_traceLinearMap.1 (p.1.1.2 P).2, mem_ker_traceLinearMap.1 (p'.1.1.2 P).2, zero_add,
        Matrix.trace_one, Fintype.card_fin, smul_eq_mul] at e1
      exact mul_right_cancel₀ (by simpa using two_ne D h) e1
    refine Prod.ext (Subtype.ext (Prod.ext (funext fun s => Subtype.ext ?_) (funext fun P => Subtype.ext ?_)))
      (funext ht)
    · have := c1 s.1 s.2
      rwa [cochain_apply_of_mem _ s.2, cochain_apply_of_mem _ s.2] at this
    · have := c2 P
      rwa [ht P, add_left_inj] at this
  have : Finite (W × (T → D.k)) := Finite.of_injective Ψ hinj
  have : Finite W := Finite.of_injective (fun w : W => (w, (0 : T → D.k))) fun _ _ e => congrArg Prod.fst e
  have : Module.Finite D.k W := Module.Finite.of_finite
  have hc := Nat.card_le_card_of_injective Ψ hinj
  rw [Nat.card_prod, Nat.card_fun, Nat.card_fun, Module.natCard_eq_pow_finrank (K := D.k), ← pow_add] at hc
  simpa using (Nat.pow_le_pow_iff_right Finite.one_lt_card).1 hc

end TotallyRealModularity.NebentypusGlobalDeformations
end
end
section

namespace TotallyRealModularity.SerreNebentypus

theorem glob : T.Glob := fun _ _ _ _ _ _ _ h => by
  obtain ⟨R, ρ, hU⟩ := NebentypusGlobalDeformations.univ h
  exact NebentypusGlobalDeformations.frame h.fd hU

theorem ad0 : T.NebentypusTraceZeroAdjoint := NebentypusGlobalDeformations.traceZeroAdjoint_holds₂

theorem cnt : T.Cnt := fun _ _ _ _ _ _ _ h D _ _ _ _ _ _ _ _ _ hA hL hF hC hm =>
  have := PolarisedDeformation.df4.fin_k (D := D) h.fd
  NebentypusGlobalDeformations.cnt_aux h hA hL hF hC hm

end TotallyRealModularity.SerreNebentypus

end
