import Functoriality.SmallRank.GaloisRepresentations.SerreFontaineMazur.EqualTracesConjugate
import Functoriality.SmallRank.GaloisRepresentations.SerreFontaineMazur.Defs
import Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffailleRankTwo.FlatRepresentations
import Functoriality.SmallRank.GaloisRepresentations.GlobalLifts.Adequacy
import Mathlib.RingTheory.WittVector.Compare
import Mathlib.RingTheory.WittVector.Teichmuller
import Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffailleRankTwo.OrdinaryRepresentations
import Functoriality.SmallRank.GaloisRepresentations.GlobalLifts.CoprimeOrderLifting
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
def Lift : Prop := ∃ C : ℕ, ∀ (l : ℕ) [Fact l.Prime] (w : G → ℤ_[l]ˣ) (F : Fld) (r : Rep 2 (ZMod l)), TR F → C < l →
  SplC l F → IsEvenUnramifiedNebentypus w F → Res w F r → (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → IsFlatOnInertia P r) →
  ∃ R : Rep 2 (Ol l), IsRep (Gal F) R ∧ (∃ B : Finset ℕ, ∀ P : Ideal Zb, P.IsMaximal → Off B P → Unram F P R) ∧
    (∀ g ∈ Gal F, eQ w g * (gen R g).val.det = 1) ∧
    (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → TameTaylorWilesSystems.Box 2 1 F P R) ∧ DualRed (Gal F) R r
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

lemma teichmullerCharacter_pow_sub_one (x : (ZMod l)ˣ) : om l x ^ (l - 1) = 1 := by
  rw [← map_pow, ZMod.units_pow_card_sub_one_eq_one, map_one]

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
end

variable {H : Subgroup G} {c : G → ℤ_[l]ˣ} {ρb ρb' : Rep 2 (kl l)}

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
def Desc : Prop := ∃ C : ℕ, ∀ (l : ℕ) [Fact l.Prime] (F F₀ : Fld) [NumberField F] (ι : Ql l ≃+* ℂ) (R : Rep 2 (Ol l))
  (r : Rep 2 (ZMod l)), TR F → C < l → SolStep F F₀ → TR F₀ → UnramIn l F₀ → IsRep (Gal F) R →
  (∃ B : Finset ℕ, ∀ P : Ideal Zb, P.IsMaximal → Off B P → Unram F P R) →
  (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → TameTaylorWilesSystems.Box 2 1 F P R ∧ IsFlatOnInertia P r) → DualRed (Gal F) R r → IsBigResidualCyclotomicDet F₀ r →
  (∀ g ∈ Gal F₀, eps l g * (gen R g).val.det = 1) → IsModularWeightTwoPrimeToL F ι R
end T
end TotallyRealModularity.SerreNebentypus
end
end
