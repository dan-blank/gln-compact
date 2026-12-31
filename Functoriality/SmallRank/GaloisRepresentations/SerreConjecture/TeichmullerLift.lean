import Functoriality.SmallRank.GaloisRepresentations.SerreConjecture.Statement
import Functoriality.SmallRank.Statements.SerreConjecture.AlgebraicClosureLargePrimes
import Functoriality.SmallRank.GaloisRepresentations.FontaineMazurGL2.RegularWeightDefs
import Functoriality.SmallRank.GaloisRepresentations.PotentialAutomorphy.DicksonUnipotent
import Functoriality.SmallRank.GaloisRepresentations.GlobalLifts.CoprimeOrderLifting
import Functoriality.SmallRank.GaloisRepresentations.PotentialAutomorphy.Statement
import Functoriality.SmallRank.GaloisRepresentations.FontaineMazurPrimeRank.CurveStepStatement
import Functoriality.SmallRank.GaloisRepresentations.FontaineMazurGL2.Defs
import Functoriality.SmallRank.GaloisRepresentations.GlobalLifts.AdjointModule
import Functoriality.SmallRank.GaloisRepresentations.SerreConjecture.BlochKatoExponential
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Module
open PolarisedDeformation (integralCyclotomicChar One AreUniversalLocalLifts Cls Pt V van IsGeometricallyIrreducibleSet quotientKrullDim eta)
open EllipticTateModule (IsOpenKernelHom)
open TotallyRealModularity.G (LargeResidualData ResidualPotentialAutomorphy LgK cT ek)
noncomputable section
namespace TotallyRealModularity.Q
variable {l : ℕ} [Fact l.Prime]
def wE (w : G → (Ol l)ˣ) (E : Cf l) (g : G) : OE E :=
  if h : ((w g : Ol l) : Ql l) ∈ E then ⟨((w g : Ol l) : Ql l), mem_coefficientRing_iff.2 ⟨h, mem_padicClosureIntegers_iff_norm_le_one₂.1 (w g : Ol l).2⟩⟩ else 1
def eO (w : G → (Ol l)ˣ) (E : Cf l) (g : G) : OE E := integralCyclotomicChar E g * wE w E g
def eQ (w : G → (Ol l)ˣ) (g : G) : Ql l := eps l g * ((w g : Ol l) : Ql l)
def eK (w : G → (Ol l)ˣ) (g : G) : kl l := ek l g * residue (Ol l) (w g : Ol l)
structure IsPrimeToLOrderCharacter (H : Subgroup G) (w : G → (Ol l)ˣ) : Prop where
  fz : IsOpenKernelHom H w
  ord : ∃ m, ¬ l ∣ m ∧ ∀ g ∈ H, w g ^ m = 1
def InE (w : G → (Ol l)ˣ) (E : Cf l) (H : Subgroup G) : Prop := ∀ g ∈ H, ((w g : Ol l) : Ql l) ∈ E
def Det (w : G → (Ol l)ˣ) (E : Cf l) (H : Subgroup G) {A : Type} [CommRing A] [Algebra (OE E) A] (r : Rep 2 A) : Prop :=
  ∀ g ∈ H, algebraMap _ A (eO w E g) * (r g).val.det = 1
def dI (w : G → (Ol l)ˣ) {E : Cf l} (H : Subgroup G) (R : CompleteNoetherianLocalAlgebra E) (ρ : Rep 2 R.R) : Ideal R.R :=
  Ideal.span {x | ∃ g ∈ H, x = algebraMap _ R.R (eO w E g) * (ρ g).val.det - 1}
structure TeichmullerResidualData (w : G → (Ol l)ˣ) (F : Fld) (T : Finset (Ideal Zb)) (E : Cf l) (ρb : Rep 2 (kl l)) : Prop where
  two : l ≠ 2
  tch : IsPrimeToLOrderCharacter (Gal F) w
  inE : InE w E (Gal F)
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
structure IsFixedDetGlobalLift (w : G → (Ol l)ˣ) (F : Fld) (T : Finset (Ideal Zb)) (ρb : Rep 2 (kl l)) (A : CompleteNoetherianLocalAlgebra E) (r : Rep 2 A.R) : Prop where
  lift : IsLift E (Gal F) ρb (maximalIdeal A.R) r
  det : Det w E (Gal F) r
  unr : ∀ P : Ideal Zb, P.IsMaximal → PolarisedDeformation.GreenbergWilesCohomology.Out F T P → Unram F P r
def IsFr (w : G → (Ol l)ˣ) (F : Fld) (T : Finset (Ideal Zb)) (ρb : Rep 2 (kl l)) (C : CompleteNoetherianLocalAlgebra E) (r : Rep 2 C.R)
    (γ : T → GL (Fin 2) C.R) : Prop :=
  IsFixedDetGlobalLift w F T ρb C r ∧ (∀ P, One C (γ P)) ∧ ∀ (A : CompleteNoetherianLocalAlgebra E) (σ : Rep 2 A.R) (γ' : T → GL (Fin 2) A.R), IsFixedDetGlobalLift w F T ρb A σ →
    (∀ P, One A (γ' P)) → ∃! f : C.R →ₐ[OE E] A.R, (∀ g ∈ Gal F, push (f : C.R →+* A.R) r g = σ g) ∧
      ∀ P, Matrix.GeneralLinearGroup.map (f : C.R →+* A.R) (γ P) = γ' P
set_option linter.unusedVariables false
def All (p : ∀ (l : ℕ) [Fact l.Prime] (w : G → (Ol l)ˣ) (E : Cf l), Fld → Finset (Ideal Zb) → Rep 2 (kl l) → Prop) : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (w : G → (Ol l)ˣ) (E : Cf l) F T ρb, TeichmullerResidualData w F T E ρb → p l w E F T ρb
def KhareWintenbergerFixedDet : Prop := All fun l _ w E F T ρb => ∀ (Rv : T → CompleteNoetherianLocalAlgebra E) (ρv : ∀ P, Rep 2 (Rv P).R) (Z : ∀ P, Set (Pt (Rv P))) (e : T → ℕ),
  AreUniversalLocalLifts F ρb Rv ρv → (∀ P, IsGeometricallyIrreducibleSet _ (Z P) ∧ (e P + 1 : ℕ) ≤ quotientKrullDim _ (van _ (Z P)) ∧ dI w (loc F P.1) (Rv P) (ρv P) ≤ van _ (Z P)) →
  3 * T.card + finrank ℚ F ≤ ∑ P, e P →
  (∀ (A : CompleteNoetherianLocalAlgebra E) (r : Rep 2 A.R) (γ : T → GL (Fin 2) A.R) f, IsDomain A.R → (l : A.R) = 0 → IsFixedDetGlobalLift w F T ρb A r →
    (∀ P, One A (γ P)) → Cls F ρv r γ f → (∀ P, van _ (Z P) ≤ RingHom.ker (f P)) →
    ∀ g ∈ Gal F, IsIntegral (OE E) (r g).val.trace) →
  ∃ σ ∈ Lifts (Gal F) ρb, (∀ g ∈ Gal F, eQ w g * (gen σ g).val.det = 1) ∧
    (∀ P : Ideal Zb, P.IsMaximal → PolarisedDeformation.GreenbergWilesCohomology.Out F T P → Unram F P σ) ∧ ∀ P : T, ∃ (γ : GL (Fin 2) (Ol l)) (y : Pt (Rv P)),
      y ∈ V _ (van _ (Z P)) ∧ IsPt (loc F P.1) (ρv P) (y : (Rv P).R →+* Ql l) (cj γ σ)
def Retr : Prop := ∀ (l : ℕ) [Fact l.Prime] (w : G → (Ol l)ˣ) (E : Cf l) (F : Fld) (P : Ideal Zb) (ρb : Rep 2 (kl l)) (R : CompleteNoetherianLocalAlgebra E) (ρ : Rep 2 R.R)
  (Z : Set (Pt R)) (e : ℕ), l ≠ 2 → IsPrimeToLOrderCharacter (loc F P) w → InE w E (loc F P) → FiniteDimensional ℚ F → P.IsMaximal → FiniteDimensional ℚ_[l] E →
  IsUniv E (loc F P) ρb R ρ → (∀ g ∈ loc F P, rs E (eO w E g) * (ρb g).val.det = 1) → IsGeometricallyIrreducibleSet R Z → (e + 2 : ℕ) ≤ quotientKrullDim R (van R Z) →
  dI w (Ine P ⊓ Gal F) R ρ ≤ van R Z → ∃ Z₀ : Set (Pt R), IsGeometricallyIrreducibleSet R Z₀ ∧ (e + 1 : ℕ) ≤ quotientKrullDim R (van R Z₀) ∧
    dI w (loc F P) R ρ ≤ van R Z₀ ∧ ∀ y₀ ∈ Z₀, ∃ y ∈ Z, ∃ ψ : G → (Ol l)ˣ, IsRep (loc F P) (PolarisedDeformation.c1 ψ) ∧
      (∀ g ∈ Ine P ⊓ Gal F, ψ g = 1) ∧ ∀ g ∈ loc F P, (ρ g).val.map y₀ = ((ψ g : Ol l) : Ql l) • (ρ g).val.map y
def NSt (H : Subgroup G) (ρb : Rep 2 (kl l)) : Prop := ∀ X : GL (Fin 2) (kl l),
  (∀ g ∈ H, (X * ρb g * X⁻¹).val 1 0 = 0 ∧ (X * ρb g * X⁻¹).val 0 0 = ek l g * (X * ρb g * X⁻¹).val 1 1) →
  ∃ b, ∀ g ∈ H, (X * ρb g * X⁻¹).val 0 1 = b * ((X * ρb g * X⁻¹).val 0 0 - (X * ρb g * X⁻¹).val 1 1)
def Lift : Prop := ∀ (l : ℕ) [Fact l.Prime] (w : G → (Ol l)ˣ) (F : Fld) (ρb : Rep 2 (kl l)) k₀ Y, 24 < l → TR F →
  LargeResidualData cT F ρb k₀ Y → IsPrimeToLOrderCharacter (Gal F) w → (∀ c ∈ Gal F, PolarisedDeformation.GreenbergWilesCohomology.Conj c → w c = 1) → (∀ g ∈ Gal F, eK w g * (ρb g).val.det = 1) →
  (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → NSt (loc F P) ρb) →
  ∃ R : Rep 2 (Ol l), H.PotCrystallineAnyRamificationRep F R ∧ (∀ g ∈ Gal F, eQ w g * (gen R g).val.det = 1) ∧ ∀ g ∈ Gal F, red R g = ρb g
end TotallyRealModularity.Q
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField
open PolarisedDeformation (integralCyclotomicChar eta)
open TotallyRealModularity.G (ek)
noncomputable section
namespace TotallyRealModularity.Q
variable {l : ℕ} [Fact l.Prime]
def Coc {A : Type} [CommRing A] (D : Subgroup G) (a c : G → A) : Prop := ∀ g ∈ D, ∀ h ∈ D, c (g * h) = c g + a g * c h
def IsOpenSubgroupInvariant {A : Type} (D : Subgroup G) (c : G → A) : Prop :=
  ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g ∈ D, ∀ h ∈ D ⊓ Gal N, c (g * h) = c g
def BlochKatoExponential : Prop := ∀ (l : ℕ) [Fact l.Prime] (F : Fld) (P : Ideal Zb) (E : Cf l) (ψ : G → (OE E)ˣ), At l F P →
  FiniteDimensional ℚ_[l] E → LocalLiftingRing.Large E F P → IsHom (loc F P) ψ →
  ContinuousOn (fun g => ((ψ g : OE E) : Ql l)) (loc F P) → (∃ m, 0 < m ∧ ∀ g ∈ Ine P ⊓ Gal F, ψ g ^ m = 1) →
  ∃ c : Fin (PerfectRingCohomology.deg l F P) → G → OE E, (∀ i, ContinuousOn (fun g => (c i g : Ql l)) (loc F P) ∧
      Coc (loc F P) (fun g => integralCyclotomicChar E g * ψ g) (c i)) ∧
    (∀ (a : Fin _ → Ql l) (b : Ql l), (∀ g ∈ loc F P, ∑ i, a i * c i g = (eps l g * (ψ g : OE E) - 1) * b) → a = 0) ∧
    ∀ (a : Fin _ → Ql l) (b : Ql l) (σ : Rep 2 (Ol l)), IsRep (loc F P) σ → (∀ g ∈ loc F P, (gen σ g).val =
      !![1, (∑ i, a i * c i g + (eps l g * (ψ g : OE E) - 1) * b) * (eps l g * (ψ g : OE E))⁻¹;
        0, (eps l g * (ψ g : OE E))⁻¹]) → PadicHodge.D.IsPotentiallyCrystalline₂ F P σ ∧ PadicHodge.D.dR 2 l F P σ (eta l 2)
def IsLocallyConstantCyclotomicCocycle (k : Subfield (kl l)) (D : Subgroup G) (c : G → kl l) : Prop := Coc D (ek l) c ∧ IsOpenSubgroupInvariant D c ∧ ∀ g ∈ D, c g ∈ k
def CupProductIsCoboundary (D : Subgroup G) (η c : G → kl l) : Prop := ∃ c₁ : G → kl l, IsOpenSubgroupInvariant D c₁ ∧
  ∀ g ∈ D, ∀ h ∈ D, c₁ (g * h) = c₁ g + ek l g * c₁ h + ek l g * η g * c h
def IsAdditiveCharacterModL (D : Subgroup G) (η : G → ZMod l) : Prop := (∀ g ∈ D, ∀ h ∈ D, η (g * h) = η g + η h) ∧ IsOpenSubgroupInvariant D η
end TotallyRealModularity.Q
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField
open TotallyRealModularity.G (ek)
noncomputable section
namespace TotallyRealModularity.Q
def KummerLocalCohomologyValuation : Prop := ∀ (l : ℕ) [Fact l.Prime] (F : Fld) (P : Ideal Zb), l ≠ 2 → At l F P → ∃ v : (G → kl l) → kl l,
  (∃ c, IsLocallyConstantCyclotomicCocycle ⊥ (loc F P) c ∧ v c ≠ 0) ∧
  (∀ c c' (a b : kl l), IsLocallyConstantCyclotomicCocycle ⊤ (loc F P) c → IsLocallyConstantCyclotomicCocycle ⊤ (loc F P) c' →
    v (fun g => a * c g + c' g + (ek l g - 1) * b) = a * v c + v c') ∧
  (∀ c c', (∀ g ∈ loc F P, c g = c' g) → v c = v c') ∧ (∀ k c, IsLocallyConstantCyclotomicCocycle k (loc F P) c → v c ∈ k) ∧
  (∀ (n : ℕ) (c : Fin n → G → kl l), PerfectRingCohomology.deg l F P + 1 + (if ∀ g ∈ loc F P, ek l g = 1 then 1 else 0) < n →
    (∀ i, IsLocallyConstantCyclotomicCocycle ⊤ (loc F P) (c i)) → ∃ (a : Fin n → kl l) (b : kl l), a ≠ 0 ∧ ∀ g ∈ loc F P, ∑ i, a i * c i g = (ek l g - 1) * b) ∧
  (∀ η : G → ZMod l, IsAdditiveCharacterModL (loc F P) η → (∀ g ∈ Ine P ⊓ Gal F, η g = 0) → (∃ g ∈ loc F P, η g ≠ 0) →
    ∀ c, IsLocallyConstantCyclotomicCocycle ⊤ (loc F P) c → CupProductIsCoboundary (loc F P) (fun g => ((η g).val : kl l)) c → v c = 0) ∧
  ∃ η : G → ZMod l, IsAdditiveCharacterModL (loc F P) η ∧ ∃ c, IsLocallyConstantCyclotomicCocycle ⊥ (loc F P) c ∧ v c = 0 ∧ ¬ CupProductIsCoboundary (loc F P) (fun g => ((η g).val : kl l)) c
end TotallyRealModularity.Q
end
end
section
open scoped Matrix Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing Module
open PolarisedDeformation (integralCyclotomicChar One AreUniversalLocalLifts Cls Pt V van IsGeometricallyIrreducibleSet quotientKrullDim lam loI IsCop Ad)
open TotallyRealModularity.KhareWintenbergerLifts (M0 IsAd)
namespace TotallyRealModularity.Q
set_option linter.unusedVariables false
def Glob : Prop := All fun _ _ w E F T ρb => ∃ (C : CompleteNoetherianLocalAlgebra E) (r : _) (γ : _), IsFr w F T ρb C r γ
def TraceZeroAdjointSetup : Prop := All fun l _ w E F T ρb => ∃ (D : Ad E F F ρb) (a a' : G → M0 D.k ≃ₗ[D.k] M0 D.k) (B : _), IsAd D a ∧
  PolarisedDeformation.GreenbergWilesCohomology.Setup l F D.k _ _ a a' B T ∧ (∀ c ∈ Gal F, PolarisedDeformation.GreenbergWilesCohomology.Conj c → PolarisedDeformation.GreenbergWilesCohomology.rk a c ≤ 1) ∧ PolarisedDeformation.GreenbergWilesCohomology.H0 F a' ⊆ {0} ∧
  finrank D.k (M0 D.k) = 3
def Cnt : Prop := All fun _ _ w E F T ρb => ∀ (D : Ad E F F ρb) a (Rv : T → CompleteNoetherianLocalAlgebra E) ρv (C : CompleteNoetherianLocalAlgebra E) r γ f (g : ℕ) (x : Fin g → C.R),
  IsAd D a → AreUniversalLocalLifts F ρb Rv ρv → IsFr w F T ρb C r γ → Cls F ρv r γ f →
  maximalIdeal C.R = loI f (fun _ => maximalIdeal _) ⊔ Ideal.span (Set.range x) ⊔ lam C →
  finrank D.k (Submodule.span D.k (PolarisedDeformation.GreenbergWilesCohomology.FramedCocycles F a T ∅ fun _ => 0)) + T.card ≤ g
def DeformationRelationBound : Prop := All fun l _ w E F T ρb => ∀ (D : Ad E F F ρb) a a' B (Rv : T → CompleteNoetherianLocalAlgebra E) ρv (C : CompleteNoetherianLocalAlgebra E) r γ f (g : ℕ) (R : CompleteNoetherianLocalAlgebra E)
  (f' : ∀ P, (Rv P).R →ₐ[OE E] R.R) (x : Fin g → R.R) (π : R.R →ₐ[OE E] C.R), IsAd D a →
  PolarisedDeformation.GreenbergWilesCohomology.Setup l F D.k (M0 D.k) (M0 D.k) a a' B T → (∀ c ∈ Gal F, PolarisedDeformation.GreenbergWilesCohomology.Conj c → PolarisedDeformation.GreenbergWilesCohomology.rk a c ≤ 1) → PolarisedDeformation.GreenbergWilesCohomology.H0 F a' ⊆ {0} →
  finrank D.k (M0 D.k) = 3 → AreUniversalLocalLifts F ρb Rv ρv → IsFr w F T ρb C r γ → Cls F ρv r γ f → IsCop Rv g R f' x →
  Function.Surjective π → (∀ P, π.comp (f' P) = f P) →
  RingHom.ker π ≤ maximalIdeal R.R ^ 2 ⊔ lam R ⊔ loI f' (fun _ => maximalIdeal _) →
  ∃ (n : ℕ) (b : Fin n → R.R), RingHom.ker π = loI f' (fun P => dI w (loc F P.1) (Rv P) (ρv P)) ⊔ Ideal.span (Set.range b) ∧
    n + 3 ≤ finrank D.k (Submodule.span D.k (PolarisedDeformation.GreenbergWilesCohomology.FramedCocycles F a T ∅ fun _ => 0)) + finrank ℚ F
def KhareWintenbergerFixedDetReduction : Prop := Glob → TraceZeroAdjointSetup → TotallyRealModularity.KhareWintenbergerLifts.T.Pres → Cnt → DeformationRelationBound → KhareWintenbergerFixedDet
end TotallyRealModularity.Q
open TotallyRealModularity.Q
open TotallyRealModularity.InverseCyclotomicDetLifts (det_push)

namespace TotallyRealModularity.H.o
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {F : Fld} {T : Finset (Ideal Zb)} {ρb : Rep 2 (kl l)}
  {w : G → (Ol l)ˣ}

theorem coe_coeffCharacter {g : G} (h : ((w g : Ol l) : Ql l) ∈ E) : ((wE w E g : OE E) : Ql l) = ((w g : Ol l) : Ql l) := by
  simp [wE, h]

theorem globalLift_push_fixedDet {B A : CompleteNoetherianLocalAlgebra E} {s : Rep 2 B.R} (h : IsFixedDetGlobalLift w F T ρb B s) (f : B.R →ₐ[OE E] A.R) :
    IsFixedDetGlobalLift w F T ρb A (push (f : B.R →+* A.R) s) := by
  refine ⟨lift_push h.lift f fun _ hx => map_max f hx, fun g hg => ?_, fun P hP hO g hg => ?_⟩
  · have := congrArg f (h.det g hg)
    rw [map_mul, AlgHom.commutes, map_one] at this
    rw [det_push]
    exact this
  · change Matrix.GeneralLinearGroup.map _ (s g) = 1
    rw [h.unr P hP hO g hg, map_one]

def IsUniversalFixedDetLift (w : G → (Ol l)ˣ) (F : Fld) (T : Finset (Ideal Zb)) (ρb : Rep 2 (kl l)) (R : CompleteNoetherianLocalAlgebra E) (ρ : Rep 2 R.R) : Prop :=
  IsFixedDetGlobalLift w F T ρb R ρ ∧ ∀ (A : CompleteNoetherianLocalAlgebra E) (σ : Rep 2 A.R), IsFixedDetGlobalLift w F T ρb A σ →
    ∃! f : R.R →ₐ[OE E] A.R, ∀ g ∈ Gal F, push (f : R.R →+* A.R) ρ g = σ g

theorem frame (fd : FiniteDimensional ℚ_[l] E) {R : CompleteNoetherianLocalAlgebra E} {ρ : Rep 2 R.R} (h : IsUniversalFixedDetLift w F T ρb R ρ) :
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
  refine ⟨C, push (j : R.R →+* C.R) ρ, γ, globalLift_push_fixedDet h.1 j, fun P i i' => ?_, fun A σ γ' hσ hγ' => ?_⟩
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

theorem univ (h : TeichmullerResidualData w F T E ρb) : ∃ (R : CompleteNoetherianLocalAlgebra E) (ρ : Rep 2 R.R), IsUniversalFixedDetLift w F T ρb R ρ := by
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

end TotallyRealModularity.H.o
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open PolarisedDeformation (Big)
open EllipticTateModule (IsOpenKernelHom IsComplexConjugation₄ IsValuationRingOf)
open DworkFamily (Jac K0)
open DworkFamily.M (HasFrobeniusFixedEntries)
open TotallyRealModularity.D (RankTwoDworkFamily RankTwoDworkParameters Ord WeightZeroOneTwistedFibre Mon)
open TotallyRealModularity.G (ek IsResiduallyAutomorphicOverCM PotCrystallineRegularWeightRep IsAttachedUnitaryOfWeight)
noncomputable section
namespace TotallyRealModularity.ResiduallyIrreducible
variable {l : ℕ} [Fact l.Prime]
structure Base (B : Fld) (ρb : Rep 2 (kl l)) (N f : ℕ) : Prop where
  tr : TR B
  par : RankTwoDworkParameters N
  ndvd : ¬ l ∣ N
  ord : Ord N l f
  le : K0 N 2 (N - 1) ≤ B
  fz : IsOpenKernelHom (Gal B) ρb
  rat : ∃ Z : GL (Fin 2) (kl l), ∀ g ∈ Gal B, HasFrobeniusFixedEntries (l ^ f) (Z⁻¹ * ρb g * Z) ∧ ek l g * (ρb g).val.det = 1
  irr : Irr (Gal (B ⊔ cyc N) ⊓ Gal (cyc l)) ρb
def CurveFrobeniusGenerating : Prop := ∀ (N p q l : ℕ) [Fact p.Prime] [Fact l.Prime] jp jl (Jp : Jac p jp) (Jl : Jac l jl) (Fp : RankTwoDworkFamily N p jp Jp)
  (Fl : RankTwoDworkFamily N l jl Jl) Yp Yl (F X : Fld) (ρb : Rep 2 (kl p)) (Z : GL (Fin 2) (kl p)) (B₀ : Finset ℕ), RankTwoDworkParameters N → p ≠ 2 → ¬ p ∣ N → ¬ l ∣ N →
  (∃ f, 0 < f ∧ q = p ^ f) → q ^ 2 < l → Mon Fp q Yp → Mon Fl l Yl → TR F → K0 N 2 (N - 1) ≤ F → IsOpenKernelHom (Gal F) ρb →
  (∀ g ∈ Gal F, HasFrobeniusFixedEntries q (Z⁻¹ * ρb g * Z) ∧ ek p g * (ρb g).val.det = 1) → FiniteDimensional ℚ X → GalOver F X →
  (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → ∀ σ ∈ loc F P, ρb σ = 1 ∧ red (WeightZeroOneTwistedFibre Fp 0) σ = 1) →
  ∃ (F' : Fld) (a : Qb), GalOver F F' ∧ TR F' ∧ a ∈ F' ∧ a ^ N ≠ 1 ∧ Iso (Gal F') ρb (red (WeightZeroOneTwistedFibre Fp a)) ∧
    Iso (Gal F') (red (WeightZeroOneTwistedFibre Fl 0)) (red (WeightZeroOneTwistedFibre Fl a)) ∧
    (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → loc F P ≤ Gal F' ∧ ∀ O, IsValuationRingOf O P → O.valuation a < 1) ∧
    ∀ g ∈ Gal F, ∃ (P : Ideal Zb) (φ : G), P.IsMaximal ∧ Off B₀ P ∧ IsFrob F P φ ∧ φ⁻¹ * g ∈ Gal X ∧
      ∀ s ∈ Gal F, Dec (s • P) ≤ Gal F' ∧ Unram F' (s • P) (WeightZeroOneTwistedFibre Fl a)
def ResidualPotentialAutomorphyDisjoint : Prop := ∀ (l : ℕ) [Fact l.Prime] (B X : Fld) (ι : Ql l ≃+* ℂ) (ρb : Rep 2 (kl l)) (N f : ℕ), 24 < l →
  Base B ρb N f → FiniteDimensional ℚ X → GalOver B X → ∃ (K E₀ L : Fld) (_ : NumberField L) (_ : IsCMField L),
    L = K ⊔ E₀ ∧ GalOver B K ∧ TR K ∧ ImaginaryQuadratic E₀ ∧ LinearlyDisjointFromGalois B L X ∧ IsResiduallyAutomorphicOverCM ι L ρb
def PotAutomorphyDisjointImplication : Prop := DworkFamily.DworkFamilyNonempty → D.DworkFamilyMonodromyStatement → D.DworkFibreDeterminant → CurveFrobeniusGenerating → D.DworkFibreWeights → D.FermatFibreAutomorphicLargeImage → D.DworkChangeOfPrime → D.SplitAutomorphyLiftingStep → ResidualPotentialAutomorphyDisjoint
end TotallyRealModularity.ResiduallyIrreducible
end
end
section
open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Module TotallyRealModularity.Q TotallyRealModularity.TraceZeroAdjoint
open PolarisedDeformation (integralCyclotomicChar Ad)
open TotallyRealModularity.KhareWintenbergerLifts (M0 IsAd)

noncomputable section
namespace TotallyRealModularity.H.o
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {F : Fld} {T : Finset (Ideal Zb)} {ρb : Rep 2 (kl l)}
  {w : G → (Ol l)ˣ}

variable (D : Ad E F F ρb) (h : TeichmullerResidualData w F T E ρb)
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

end TotallyRealModularity.H.o

open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A Module IsLocalRing TrivSqZeroExt PolarisedDeformation.df4 TotallyRealModularity.Q TotallyRealModularity.TraceZeroAdjoint
open PolarisedDeformation (integralCyclotomicChar Ad One Cls AreUniversalLocalLifts loI lam)
open TotallyRealModularity.KhareWintenbergerLifts (M0 IsAd)

end
end
