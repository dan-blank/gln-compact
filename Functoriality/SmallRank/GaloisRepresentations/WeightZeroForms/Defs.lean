import Functoriality.SmallRank.HomologicalAlgebra.DerivedPatching.InjectiveModulesPID
import Functoriality.SmallRank.GaloisRepresentations.WeightZeroFormsCM.Statements
import Functoriality.SmallRank.PadicHodgeTheory.CrystallineLiftingRings.Statement
import Functoriality.SmallRank.GaloisRepresentations.LocalGlobalTorsion.Statements
import Functoriality.SmallRank.GaloisRepresentations.LiftingOverCMFields.Augmentation
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField MvPolynomial PolarisedDeformation PolarisedDeformation.th1

noncomputable section
namespace DerivedPatching.Q
def LiftingTheoremBaseLevel : Prop := ∃ C₀ : ℕ, ∀ (F : Fld) [NumberField F] [IsCMField F], ∃ δ : ℕ, ∀ (l : ℕ) [Fact l.Prime] (E : Cf l)
  (B : Finset ℕ) (U : Set (Ideal Zb)) (D : Finset (TameTaylorWilesSystems.Pl F)) (ρb : Rep 2 (kl l)) ϖ (a : HeckePolynomialComparisonPlaces l F B U → OE E)
  (Y : PGL2IwahoriSystem (OE E) D 1 (HeckePolynomialComparisonPlaces l F B U) ϖ) (m : ℕ), ModularityOverCMFields.IsAdmissibleCMField F → Lrg C₀ l F → ModularityOverCMFields.IsAuxiliaryLevelPlaceSet l F U → IsPlacesUnder U D →
  FiniteDimensional ℚ_[l] E → LocalGlobalTorsion.Res F E ρb → (∀ w, TameTaylorWilesSystems.Unif (ϖ w)) → (∀ w, Trc ρb w.1 (a w)) →
  (∃ j, PrimaryPart (residualSystemMaximalIdeal (RingHom.id _) a) (Y.H (OE E ⧸ maximalIdealExtension₂ E (OE E) ^ m) j) ≠ ⊥) →
  ∃ (A : CompleteNoetherianLocalAlgebra E) (ev : MvPolynomial (HeckePolynomialComparisonPlaces l F B U) (OE E) →ₐ[OE E] A.R) (ρ : Rep 2 A.R), Finite A.R ∧
    IsLift E (Gal F) ρb (maximalIdeal A.R) ρ ∧ (∀ g ∈ Gal F, algebraMap _ A.R (integralCyclotomicChar E g) * (ρ g).val.det = 1) ∧
    (∀ P : Ideal Zb, P.IsMaximal → P ∉ U → (l : Zb) ∉ P → Unram F P ρ) ∧
    (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → LocalGlobalTorsion.Cov (loc F P) ρb (TameTaylorWilesSystems.Box 2 1 F P) A ρ) ∧
    (∀ w P φ, TameTaylorWilesSystems.Ov w.1 P → IsFrob F P φ → ev (X w) = (ρ φ⁻¹).val.trace) ∧
    ∀ j, ∀ f ∈ RingHom.ker ev ^ δ, f ∈ Y.PrimaryCohomologyAnnihilator₂ (residualSystemMaximalIdeal (RingHom.id _) a) (OE E ⧸ maximalIdealExtension₂ E (OE E) ^ m) j
def PointKillsIntersection : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (R₀ : CompleteNoetherianLocalAlgebra E) (W : Type) (t : W → R₀.R) (δ j : ℕ)
  (𝔞 : ℕ → ℕ → Set (MvPolynomial W (OE E))) (u : W → Ql l) (𝔧 : ℕ → Ideal R₀.R), FiniteDimensional ℚ_[l] E →
  IsTopologicallyGeneratedBy R₀ (Set.range t) → (∀ w, u w ∈ E) → (∀ r, Finite (R₀.R ⧸ 𝔧 r) ∧ ∀ f, aeval t f ∈ 𝔧 r → f ^ δ ∈ 𝔞 j r) →
  EigensystemOccursBounded 𝔞 u j → ∃ z : Pt R₀, (∀ w, z (t w) = u w) ∧ ∀ x, (∀ r, x ∈ 𝔧 r) → z x = 0
def ResidualSetAndFieldExist : Prop := ∀ (l : ℕ) [Fact l.Prime] (F : Fld) [NumberField F] (U : Set (Ideal Zb)) (ρb : Rep 2 (kl l)) (E₁ : Cf l),
  ModularityOverCMFields.IsAdmissibleCMField F → Lrg 11 l F → ModularityOverCMFields.IsAuxiliaryLevelPlaceSet l F U → ModularityOverCMFields.Q.Rb F ρb → ModularityOverCMFields.Gen F ρb → FiniteDimensional ℚ_[l] E₁ →
  ∃ (E : Cf l) (T : Finset (Ideal Zb)), E₁ ≤ E ∧ FiniteDimensional ℚ_[l] E ∧ Over E (Gal F) ρb ∧
    (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Large E F P) ∧
    (∀ P : Ideal Zb, P.IsMaximal → (GreenbergWilesCohomology.Out F T P ↔ P ∉ U ∧ (l : Zb) ∉ P)) ∧
    ((∀ P : Ideal Zb, P.IsMaximal → P ∉ U → (l : Zb) ∉ P → Unram F P ρb) → Rsi F T E ρb)
def WeightZeroCrystallineGaloisRep : Prop := ∃ C : ℕ, ∀ (l : ℕ) [Fact l.Prime] (F : Fld) [NumberField F] (ι : Ql l ≃+* ℂ) (B : Finset ℕ)
  (U : Set (Ideal Zb)) (π : AutomorphicRepresentationsGL.Cusp F (Fin 2)) (ρb : Rep 2 (kl l)), ModularityOverCMFields.IsAdmissibleCMField F → Lrg C l F → ModularityOverCMFields.IsAuxiliaryLevelPlaceSet l F U → ModularityOverCMFields.Q.Rb F ρb →
  ModularityOverCMFields.Gen F ρb → ModularityOverCMFields.Lev U π → ModularityOverCMFields.HeckeCongruentResidual ι B U π ρb → ∃ R : Rep 2 (Ol l), ModularityOverCMFields.Q.IsLiftWithInverseCyclotomicDet F ρb R ∧ (∀ g ∈ Gal F, red R g = ρb g) ∧
    (∀ P : Ideal Zb, P.IsMaximal → P ∉ U → (l : Zb) ∉ P → Unram F P R) ∧
    (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → TameTaylorWilesSystems.Box 2 1 F P R) ∧
    ∀ P hP, ModularityOverCMFields.Cmp l F B U P → UnramifiedWithFrobeniusCharpoly ι F P R (TotallyRealModularity.hp2 π P hP)
end DerivedPatching.Q
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField MvPolynomial Module PolarisedDeformation PolarisedDeformation.th1

noncomputable section
namespace DerivedPatching.U
def A1f : Prop := ∀ (l : ℕ) (F : Fld) [NumberField F] (S : Type) [CommRing S] (D : Finset (TameTaylorWilesSystems.Pl F)) c I ϖ
  (Y : PGL2IwahoriSystem S D c I ϖ) (N : Type) [AddCommGroup N] [Module S N] (j : ℕ), l.Prime → ModularityOverCMFields.IsAdmissibleCMField F → ModularityOverCMFields.LargeUnramifiedSplitPrime 5 l F → Finite N →
  (∃ r, ∀ x : N, l ^ r • x = 0) → Finite (Y.H N j) ∧ (3 * Module.finrank ℚ (PolarisedDeformation.kp F) < j → Subsingleton (Y.H N j))
namespace G
def Loc : Prop := ∃ C : ℕ, ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (F : Fld) (P : Ideal Zb) (ρb : Rep 2 (kl l))
  (τ : G) (c : (OE E)ˣ) (σ₀ : Rep 2 (Ol l)), C < l → UnramIn l F → FiniteDimensional ℚ F → FiniteDimensional ℚ_[l] E →
  P.IsMaximal → ((l : Zb) ∈ P → Large E F P) → Over E (loc F P) ρb → σ₀ ∈ Lifts (loc F P) ρb → LcP F P τ σ₀ → ((l : Zb) ∉ P →
    loc F P ≤ Gal (cyc l) ∧ (∀ g ∈ loc F P, ρb g = 1) ∧ TameTaylorWilesSystems.GeneratesProLInertia l F P τ ∧ c ^ l = 1 ∧ c ≠ 1) →
  ∃ (Rv : CompleteNoetherianLocalAlgebra E) (ρv : Rep 2 Rv.R) (I : Bool → Ideal Rv.R) (e : ℕ), IsUniv E (loc F P) ρb Rv ρv ∧
    (∀ k, quotientKrullDim Rv (I k ⊔ lam _) ≤ e) ∧ IsGeometricallyIrreducibleSet _ (V _ (I false)) ∧ quotientKrullDim Rv (van _ (V _ (I false)) ⊔ lam _) ≤ e ∧
    (∀ y ∈ V _ (I true), IharaAvoidanceHypotheses Rv (I true) (van _ (V _ (I false))) e y) ∧ (e ≤ 4 + if (l : Zb) ∈ P then PerfectRingCohomology.deg l F P else 0) ∧
    (∀ (y : Pt Rv) σ, IsPt (loc F P) ρv (y : Rv.R →+* Ql l) σ → LcP F P τ σ → y ∈ V _ (I true)) ∧
    ∀ k (A B : CompleteNoetherianLocalAlgebra E) (σ : Rep 2 A.R) (j : A.R →ₐ[OE E] B.R) γ t f, IsLift E (loc F P) ρb (maximalIdeal A.R) σ →
      LcA F ρb P τ (if k then 1 else c) A σ → One B γ → t - 1 ∈ maximalIdeal B.R →
      ClassifiesUnramifiedTwist F P ρv B (push (j : A.R →+* B.R) σ) γ t f → I k ≤ RingHom.ker f
end G
namespace B
def Low : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (F : Fld) [NumberField F] (D : Finset (TameTaylorWilesSystems.Pl F))
  (I : Set (TameTaylorWilesSystems.Pl F)) ϖ (q N r : ℕ) (Q : TaylorWilesData F E q) (ρb : Rep 2 (kl l)) c (a₀ a : I → OE E)
  (Y₀ : PGL2IwahoriSystem (OE E) D 1 I ϖ) (Y : PGL2IwahoriSystem (DiamondGroupRing E q N) (Q.lev D) c I ϖ) (j : ℕ), FiniteDimensional ℚ_[l] E → ModularityOverCMFields.IsAdmissibleCMField F →
  ModularityOverCMFields.LargeUnramifiedSplitPrime 5 l F → r ≤ N + 1 → (∀ w ∈ I, w ∉ D ∧ ∀ P, TameTaylorWilesSystems.Ov w P → (l : Zb) ∉ P) → Q.Ok I ρb N → Tm (Q.lev D) c ϖ →
  Q.Ch N D I ρb 1 c a → (∀ g ∈ Gal F, rs E (integralCyclotomicChar E g) * (ρb g).val.det = 1) → (∀ w : I, Trc ρb w.1 (a₀ w)) →
  ∃ e : PrimaryPart (residualSystemMaximalIdeal (aug E q N).toRingHom a) (Y.H (DiamondGroupRing E q N ⧸ (Ideal.span (Set.range fun i => gn E q N i - 1) ⊔
      maximalIdealExtension₂ E (DiamondGroupRing E q N) ^ r)) j) ≃+ PrimaryPart (residualSystemMaximalIdeal (RingHom.id _) a₀) (Y₀.H (OE E ⧸ maximalIdealExtension₂ E (OE E) ^ r) j),
    ∀ f ∈ supported (OE E) {w : I | w.1 ∈ Q.off I}, ∀ x, e (map (algebraMap (OE E) (DiamondGroupRing E q N)) f • x) = f • e x
end B
variable {l : ℕ} [Fact l.Prime]
structure WeightZeroSetup (F : Fld) [NumberField F] (B : Finset ℕ) (U : Set (Ideal Zb)) (D : Finset (TameTaylorWilesSystems.Pl F)) (T : Finset (Ideal Zb))
    (E : Cf l) (R : Rep 2 (Ol l)) (τ : Ideal Zb → G) (ζ : (OE E)ˣ) (cU : ∀ w : TameTaylorWilesSystems.Pl F, TameTaylorWilesSystems.Fv w → OE E)
    (ϖ : ∀ w : TameTaylorWilesSystems.Pl F, (TameTaylorWilesSystems.Fv w)ˣ) (a₀ : HeckePolynomialComparisonPlaces l F B U → OE E) : Prop where
  bs : ModularityOverCMFields.IsAdmissibleCMField F
  lrg : ModularityOverCMFields.LargeUnramifiedSplitPrime 11 l F
  lv : ModularityOverCMFields.IsAuxiliaryLevelPlaceSet l F U
  und : IsPlacesUnder U D
  tg : ModularityOverCMFields.IsLiftingTarget F U R
  residualCondition : Rsi F T E (red R)
  cov : ∀ P : Ideal Zb, P.IsMaximal → (GreenbergWilesCohomology.Out F T P ↔ P ∉ U ∧ (l : Zb) ∉ P)
  large : ∀ P ∈ T, (l : Zb) ∈ P → Large E F P
  card : ∑ P ∈ T.filter (fun P => (l : Zb) ∈ P), PerfectRingCohomology.deg l F P ≤ 2 * finrank ℚ (kp F)
  gen : ∀ P ∈ T, (l : Zb) ∉ P → TameTaylorWilesSystems.GeneratesProLInertia l F P (τ P)
  zeta : ζ ^ l = 1 ∧ ζ ≠ 1
  tame : Tm D cU ϖ
  ord : ∀ w ∈ D, ∀ y, Valued.v y = 1 → cU w y ^ l = 1
  val : ∀ P ∈ T, (l : Zb) ∉ P → ∀ w, TameTaylorWilesSystems.Ov w P → cU w (TameTaylorWilesSystems.rc w P (τ P)) = ζ
  trc : ∀ w, Trc (red R) w.1 (a₀ w)
namespace A
def Lev : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (F : Fld) [NumberField F] B U D (T : Finset (Ideal Zb)) R τ ζ cU ϖ a₀ (q N g δ : ℕ)
  (Rv : T → CompleteNoetherianLocalAlgebra E) ρv (Ri : CompleteNoetherianLocalAlgebra E) f (x : Fin g → Ri.R) (R₀ : CompleteNoetherianLocalAlgebra E) r₀ (J : Bool → ∀ P, Ideal (Rv P).R)
  (Y₀ : PGL2IwahoriSystem (OE E) D 1 (HeckePolynomialComparisonPlaces l F B U) ϖ) (Da : AdjointTraceZero₂ E F (red R)), WeightZeroSetup F B U D T E R τ ζ cU ϖ a₀ → T2 F B U D R δ E →
  Module.Finite Da.k (Submodule.span Da.k (GreenbergWilesCohomology.DualSelmerCocycles₃ F Da.a' T ∅ fun _ => 0)) →
  finrank Da.k (Submodule.span Da.k (GreenbergWilesCohomology.DualSelmerCocycles₃ F Da.a' T ∅ fun _ => 0)) ≤ q → q ≤ g + 3 * finrank ℚ (kp F) →
  AreUniversalLocalLifts F (red R) Rv ρv → Cut F (red R) τ ζ ρv J → IsCop Rv g Ri f x → UnG F T (red R) emptyPrimeFamily 0 R₀ r₀ →
  ∃ (L : Lw Ri R₀ (fun k => loI f (J k)) q (4 * T.card) δ N (HeckePolynomialComparisonPlaces l F B U) fun j =>
      Nat.card (PrimaryPart (residualSystemMaximalIdeal (RingHom.id _) a₀) (Y₀.H (OE E ⧸ maximalIdealExtension₂ E (OE E) ^ 1) j))) (Z : Set (HeckePolynomialComparisonPlaces l F B U)),
    IsAdmissibleLevel Y₀ a₀ ρv f r₀ L Z
def Core : Prop := ∃ C₀ : ℕ, ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (F : Fld) [NumberField F] B U D (T : Finset (Ideal Zb)) R τ ζ cU ϖ a₀ (δ : ℕ)
  (Y₀ : PGL2IwahoriSystem (OE E) D 1 (HeckePolynomialComparisonPlaces l F B U) ϖ) (u₀ u : HeckePolynomialComparisonPlaces l F B U → Ql l), ModularityOverCMFields.LargeUnramifiedSplitPrime C₀ l F → WeightZeroSetup F B U D T E R τ ζ cU ϖ a₀ →
  T2 F B U D R δ E → (∀ w, u₀ w ∈ E) →
  (∃ j, EigensystemOccursBounded (fun j r => Y₀.PrimaryCohomologyAnnihilator₂ (residualSystemMaximalIdeal (RingHom.id _) a₀) (OE E ⧸ maximalIdealExtension₂ E (OE E) ^ r) j) u₀ j) →
  (∀ j, EigensystemOccurs₂ (fun j r => Y₀.PrimaryCohomologyAnnihilator₂ (residualSystemMaximalIdeal (RingHom.id _) a₀) (OE E ⧸ maximalIdealExtension₂ E (OE E) ^ r) j) u₀ j →
    finrank ℚ (kp F) ≤ j ∧ j ≤ 2 * finrank ℚ (kp F)) →
  (∀ w P φ, TameTaylorWilesSystems.Ov w.1 P → IsFrob F P φ → u w = (gen R φ⁻¹).val.trace) →
  ∃ j, EigensystemOccurs₂ (fun j r => Y₀.PrimaryCohomologyAnnihilator₂ (residualSystemMaximalIdeal (RingHom.id _) a₀) (OE E ⧸ maximalIdealExtension₂ E (OE E) ^ r) j) u j
end A
end DerivedPatching.U
end
end
section

open CharactersWithLocalConditions LocalLiftingRing IsLocalRing Polynomial NumberField
open AutomorphyLiftingStatement hiding Pl
open scoped Matrix Classical
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)
open LocalGlobalTorsion

noncomputable section
namespace DerivedPatching.W
variable {l : ℕ} [Fact l.Prime] {E E' : Cf l} {F : Fld} [NumberField F] [IsCMField F] {D : PGL2HeckeData F E}
structure Two (F N₁ N₂ : Fld) (E : Cf l) (ρb : Rep 2 (kl l)) : Prop where
  n1 : FiniteDimensional ℚ N₁ ∧ F ≤ N₁ ∧ GalOver (PolarisedDeformation.kp F) N₁
  n2 : FiniteDimensional ℚ N₂ ∧ F ≤ N₂ ∧ GalOver (PolarisedDeformation.kp F) N₂
  dis : ∀ g ∈ Gal F, ∃ a ∈ Gal N₁, ∃ b ∈ Gal N₂, g = a * b
  irr : Irr (Gal N₁ ⊓ Gal N₂) ρb
  big : ∀ s ∈ Gal (PolarisedDeformation.kp F), s ∉ Gal F →
    ∃ h ∈ ⁅Gal N₁, Gal N₁⁆, ((ρb h).val - 1).det ≠ 0 ∧ ((ρb (s * h * s⁻¹)).val - 1).det ≠ 0
  gen : ∃ σ : G, (∀ x : G, x * σ * x⁻¹ ∈ Gal N₁) ∧ rs E (PolarisedDeformation.integralCyclotomicChar E σ) ^ 12 ≠ 1 ∧
    ∀ (x s : G) (α β α' β' : kl l), s ∈ Gal (PolarisedDeformation.kp F) → s ∉ Gal F →
      (ρb (x * σ * x⁻¹)).val.charpoly = (X - C α) * (X - C β) →
      (ρb (s * (x * σ * x⁻¹) * s⁻¹)).val.charpoly = (X - C α') * (X - C β') → α ≠ rs E (PolarisedDeformation.integralCyclotomicChar E σ) * β ∧
        α * α' ≠ rs E (PolarisedDeformation.integralCyclotomicChar E σ) ^ 2 * (β * β') ∧ α * α' ≠ rs E (PolarisedDeformation.integralCyclotomicChar E σ) ^ 4 * (β * β')
end DerivedPatching.W
end
end
