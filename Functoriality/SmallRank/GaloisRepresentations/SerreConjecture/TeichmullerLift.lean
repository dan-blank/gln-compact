import Functoriality.SmallRank.GaloisRepresentations.SerreConjecture.Statement
import Functoriality.SmallRank.GaloisRepresentations.FontaineMazurGL2.RegularWeightDefs
import Functoriality.SmallRank.GaloisRepresentations.PotentialAutomorphy.DicksonUnipotent
import Functoriality.SmallRank.GaloisRepresentations.GlobalLifts.CoprimeOrderLifting
import Functoriality.SmallRank.GaloisRepresentations.FontaineMazurPrimeRank.CurveStepStatement
import Functoriality.SmallRank.GaloisRepresentations.FontaineMazurGL2.Defs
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
set_option linter.unusedVariables false
def All (p : ∀ (l : ℕ) [Fact l.Prime] (w : G → (Ol l)ˣ) (E : Cf l), Fld → Finset (Ideal Zb) → Rep 2 (kl l) → Prop) : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (w : G → (Ol l)ˣ) (E : Cf l) F T ρb, TeichmullerResidualData w F T E ρb → p l w E F T ρb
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
def IsLocallyConstantCyclotomicCocycle (k : Subfield (kl l)) (D : Subgroup G) (c : G → kl l) : Prop := Coc D (ek l) c ∧ IsOpenSubgroupInvariant D c ∧ ∀ g ∈ D, c g ∈ k
def CupProductIsCoboundary (D : Subgroup G) (η c : G → kl l) : Prop := ∃ c₁ : G → kl l, IsOpenSubgroupInvariant D c₁ ∧
  ∀ g ∈ D, ∀ h ∈ D, c₁ (g * h) = c₁ g + ek l g * c₁ h + ek l g * η g * c h
def IsAdditiveCharacterModL (D : Subgroup G) (η : G → ZMod l) : Prop := (∀ g ∈ D, ∀ h ∈ D, η (g * h) = η g + η h) ∧ IsOpenSubgroupInvariant D η
end TotallyRealModularity.Q
end
end
section
open scoped Matrix Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing Module
open PolarisedDeformation (integralCyclotomicChar One AreUniversalLocalLifts Cls Pt V van IsGeometricallyIrreducibleSet quotientKrullDim lam loI IsCop Ad)
open TotallyRealModularity.KhareWintenbergerLifts (M0 IsAd)
open TotallyRealModularity.Q
open TotallyRealModularity.InverseCyclotomicDetLifts (det_push)

namespace TotallyRealModularity.H.o
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {F : Fld} {T : Finset (Ideal Zb)} {ρb : Rep 2 (kl l)}
  {w : G → (Ol l)ˣ}

def IsUniversalFixedDetLift (w : G → (Ol l)ˣ) (F : Fld) (T : Finset (Ideal Zb)) (ρb : Rep 2 (kl l)) (R : CompleteNoetherianLocalAlgebra E) (ρ : Rep 2 R.R) : Prop :=
  IsFixedDetGlobalLift w F T ρb R ρ ∧ ∀ (A : CompleteNoetherianLocalAlgebra E) (σ : Rep 2 A.R), IsFixedDetGlobalLift w F T ρb A σ →
    ∃! f : R.R →ₐ[OE E] A.R, ∀ g ∈ Gal F, push (f : R.R →+* A.R) ρ g = σ g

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
