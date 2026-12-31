import Reciprocity.RegularWeight.Statements.EndStatements.LocalGlobalCompatibility
import Functoriality.Statements.Statements.AutomorphicRepresentations.Defs

set_option autoImplicit false

open scoped NumberField Polynomial Matrix
open NumberField IsDedekindDomain DworkFamily.St Matrix
open LocalCorrespondence (lf)

noncomputable section
namespace ArtinAllFieldsProofs.Top

def GalExt (K K' : Fld) : Prop :=
  K ≤ K' ∧ FiniteDimensional ℚ K' ∧ ((Gal K').subgroupOf (Gal K)).Normal

def IsPrimePowerDegreeExtension (p : ℕ) (K K' : Fld) : Prop := ∃ m : ℕ, ((Gal K').subgroupOf (Gal K)).index = p ^ m

variable {p : ℕ} [Fact p.Prime]

def Induces {K : Fld} [NumberField K] {v : RamanujanSelberg.Pl K} (i : Qb →+* (lf v).Kb) (P : Ideal Zb) : Prop :=
  ∀ z : Zb, z ∈ P ↔ spectralNorm (lf v).K (lf v).Kb (i z) < 1

def wtChar {K : Fld} [NumberField K] (v : RamanujanSelberg.Pl K) (k : (K →+* Ql p) → ℤ) (u : ((lf v).K)ˣ) : Ql p :=
  ∏ᶠ τ : {τ : (lf v).K →+* Ql p // Continuous τ},
    ((Units.map τ.1.toMonoidHom u ^ k (τ.1.comp (algebraMap K (lf v).K)) : (Ql p)ˣ) : Ql p)

def IsOrdinaryRegularWeight (K : Fld) [NumberField K] {N : ℕ} (r : Rep p N) (k : (K →+* Ql p) → Fin N → ℤ) : Prop :=
  (∀ τ, StrictAnti (k τ)) ∧
  ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P →
    ∃ (K₁ : Fld) (X : GL (Fin N) (Ql p)) (χ : Fin N → AbsGaloisRat → Ql p), K ≤ K₁ ∧ FiniteDimensional ℚ K₁ ∧
      (∀ g ∈ DecompositionGroupAt P ⊓ Gal K₁, ∀ a b : Fin N,
        (b < a → (X * r g * X⁻¹).val a b = 0) ∧ (X * r g * X⁻¹).val a a = χ a g) ∧
      ∀ art : LocalCorrespondence.ArtinMapFamily, LocalCorrespondence.IsArt art → ∀ (v : RamanujanSelberg.Pl K) (i : Qb →+* (lf v).Kb), RegularReciprocity.St.Over v i → Induces i P →
        ∀ (w : (lf v).W) (g : AbsGaloisRat), LocalCorrespondence.LF.deg w = 0 → g ∈ Gal K₁ → RegularReciprocity.St.IsWeilGroupImage i w g →
          ∀ j : Fin N, χ j g = wtChar v (fun τ => k τ j) (art (lf v) w)

def IrrOpen (K' : Fld) {n : ℕ} (ρ : Rep p n) : Prop :=
  ∀ K'' : Fld, K' ≤ K'' → FiniteDimensional ℚ K'' → RegularReciprocity.St.Irr K'' ρ

def twist {F : Type} [Field F] [NumberField F] {n : ℕ} (s : ℂ) (φ : RamanujanSelberg.G F n → ℂ) : RamanujanSelberg.G F n → ℂ :=
  fun g => ((AutomorphicRepresentation.adelicAbs (GeneralLinearGroup.det g).val : ℝ) : ℂ) ^ s * φ g

def HasWt {F : Type} [Field F] [NumberField F] {n : ℕ} (π : AutomorphicRepresentation.Rep F n) (k : (F →+* ℂ) → Fin n → ℤ) : Prop :=
  ∀ τ : F →+* ℂ, ∃ φ ∈ π.V, φ ∉ π.W ∧
    RamanujanSelberg.HasInfinitesimalCharacter τ (twist ((1 - (n : ℂ)) / 2) φ) (Finset.univ.val.map fun i => ((k τ i : ℤ) : ℂ))

def HasWtι (ι : Ql p ≃+* ℂ) {K : Fld} [NumberField K] {n : ℕ} (π : AutomorphicRepresentation.Rep K n) (k : (K →+* Ql p) → Fin n → ℤ) : Prop :=
  HasWt π fun τ => k (ι.symm.toRingHom.comp τ)

def WeilDeligneCompatible (ι : Ql p ≃+* ℂ) (K : Fld) [NumberField K] {n : ℕ} (ρ : Rep p n) (π : AutomorphicRepresentation.Rep K n) : Prop :=
  ∀ (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (rc : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a ε rc →
    ∀ v : RamanujanSelberg.Pl K, (p : 𝓞 K) ∉ v.asIdeal → (∃ σ : LocalCorrespondence.Irr (lf v) n, π.Loc v σ.π) ∧
      ∀ σ : LocalCorrespondence.Irr (lf v) n, π.Loc v σ.π →
        ∀ i : Qb →+* (lf v).Kb, RegularReciprocity.St.Over v i → RegularReciprocity.St.IsWeilDeligneAwayFromP ι ρ i (rc _ _ σ) ((1 - (n : ℂ)) / 2)

def Belongs (ι : Ql p ≃+* ℂ) (K : Fld) [NumberField K] {n : ℕ} (ρ : Rep p n) : Prop :=
  ∃ k : (K →+* Ql p) → Fin n → ℤ, IsOrdinaryRegularWeight K ρ k ∧
    ∃ π : AutomorphicRepresentation.Rep K n, π.Cuspidal ∧ HasWtι ι π k ∧ WeilDeligneCompatible ι K ρ π

def Splits (p : ℕ) (E : Fld) : Prop := ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → DecompositionGroupAt P ≤ Gal E

end ArtinAllFieldsProofs.Top
