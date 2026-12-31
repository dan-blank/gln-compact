import Mathlib
import AnabelianGeometry.Foundations.AbelianVarieties.FamilyOfTwoForms.Defs

noncomputable section

open Classical

open scoped TensorProduct

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

def TwoFormFamilyProperties.le : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω] (h : ℕ) (T : ThetaVarietyData K Ω) (C C' : Cv K Ω) (Δ : CoordinateDerivation₂ C) (Δ' : CoordinateDerivation₂ C')
    (π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T) (π' : C'.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T) (ks : C.F → Ω) (ks' : C'.F → Ω),
    TwoFormFamilyDefs.Hyp k p h T Δ Δ' π π' ks ks' → Hh → Lin3 → ∀ E : ℕ,
    TwoFormFamilyDefs.SpG k p h T Δ π ks E → TwoFormFamilyDefs.SpG k p h T Δ' π' ks' E →
  ∀ (a : T.M) (D₁ : C'.Dv × C.Dv), T.Gen h (k0 K k Ω) a →
    K2 T (fun V => (-((p ^ E : ℕ) : ℤ)) • π' V) (fun V => (-((p ^ E : ℕ) : ℤ)) • π V) a D₁ →
      TwoFormFamilyDefs.U p Δ Δ' T π π' ks ks' E (a) (D₁) ≤ TensorDifferentials Δ' Δ D₁

def TwoFormFamilyProperties.lam : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω] (h : ℕ) (T : ThetaVarietyData K Ω) (C C' : Cv K Ω) (Δ : CoordinateDerivation₂ C) (Δ' : CoordinateDerivation₂ C')
    (π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T) (π' : C'.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T) (ks : C.F → Ω) (ks' : C'.F → Ω),
    TwoFormFamilyDefs.Hyp k p h T Δ Δ' π π' ks ks' → Hh → Lin3 → ∀ E : ℕ,
    TwoFormFamilyDefs.SpG k p h T Δ π ks E → TwoFormFamilyDefs.SpG k p h T Δ' π' ks' E →
  ∀ (a : T.M) (D₁ : C'.Dv × C.Dv), T.Gen h (k0 K k Ω) a →
    K2 T (fun V => (-((p ^ E : ℕ) : ℤ)) • π' V) (fun V => (-((p ^ E : ℕ) : ℤ)) • π V) a D₁ →
      ∀ y ∈ T.Λ, TwoFormFamilyDefs.U p Δ Δ' T π π' ks ks' E (a + y) (D₁) = TwoFormFamilyDefs.U p Δ Δ' T π π' ks ks' E (a) (D₁)

def TwoFormFamilyProperties.mul : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω] (h : ℕ) (T : ThetaVarietyData K Ω) (C C' : Cv K Ω) (Δ : CoordinateDerivation₂ C) (Δ' : CoordinateDerivation₂ C')
    (π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T) (π' : C'.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T) (ks : C.F → Ω) (ks' : C'.F → Ω),
    TwoFormFamilyDefs.Hyp k p h T Δ Δ' π π' ks ks' → Hh → Lin3 → ∀ E : ℕ,
    TwoFormFamilyDefs.SpG k p h T Δ π ks E → TwoFormFamilyDefs.SpG k p h T Δ' π' ks' E →
  ∀ (a : T.M) (D₁ : C'.Dv × C.Dv), T.Gen h (k0 K k Ω) a →
    K2 T (fun V => (-((p ^ E : ℕ) : ℤ)) • π' V) (fun V => (-((p ^ E : ℕ) : ℤ)) • π V) a D₁ →
      ∀ (f : C'.F) (f' : C.F) (E' : C'.Dv × C.Dv), f ≠ 0 → f' ≠ 0 → B.IsDivOf Ω C'.F f E'.1 →
        B.IsDivOf Ω C.F f' E'.2 → ∀ t ∈ TwoFormFamilyDefs.U p Δ Δ' T π π' ks ks' E (a) (D₁), (f ⊗ₜ[Ω] f') * t ∈ TwoFormFamilyDefs.U p Δ Δ' T π π' ks ks' E (a) (D₁ - E')

def TwoFormFamilyProperties.ca : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω] (h : ℕ) (T : ThetaVarietyData K Ω) (C C' : Cv K Ω) (Δ : CoordinateDerivation₂ C) (Δ' : CoordinateDerivation₂ C')
    (π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T) (π' : C'.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T) (ks : C.F → Ω) (ks' : C'.F → Ω),
    TwoFormFamilyDefs.Hyp k p h T Δ Δ' π π' ks ks' → Hh → Lin3 → ∀ E : ℕ,
    TwoFormFamilyDefs.SpG k p h T Δ π ks E → TwoFormFamilyDefs.SpG k p h T Δ' π' ks' E →
  ∀ (a : T.M) (D₁ : C'.Dv × C.Dv), T.Gen h (k0 K k Ω) a →
    K2 T (fun V => (-((p ^ E : ℕ) : ℤ)) • π' V) (fun V => (-((p ^ E : ℕ) : ℤ)) • π V) a D₁ →
      ∀ t ∈ TwoFormFamilyDefs.U p Δ Δ' T π π' ks ks' E (p • a) (p • D₁), C2 p Δ' Δ t ∈ TwoFormFamilyDefs.U p Δ Δ' T π π' ks ks' E (a) (D₁)

def TwoFormFamilyProperties.nn : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω] (h : ℕ) (T : ThetaVarietyData K Ω) (C C' : Cv K Ω) (Δ : CoordinateDerivation₂ C) (Δ' : CoordinateDerivation₂ C')
    (π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T) (π' : C'.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T) (ks : C.F → Ω) (ks' : C'.F → Ω),
    TwoFormFamilyDefs.Hyp k p h T Δ Δ' π π' ks ks' → Hh → Lin3 → ∀ E : ℕ,
    TwoFormFamilyDefs.SpG k p h T Δ π ks E → TwoFormFamilyDefs.SpG k p h T Δ' π' ks' E →
  ∃ (a : T.M) (D₁ : C'.Dv × C.Dv), T.Gen h (k0 K k Ω) a ∧
    K2 T (fun V => (-((p ^ E : ℕ) : ℤ)) • π' V) (fun V => (-((p ^ E : ℕ) : ℤ)) • π V) a D₁ ∧
    ¬ DichotomyFirstCase p Δ' Δ T (TwoFormFamilyDefs.U p Δ Δ' T π π' ks ks' E) a D₁ ∧
    ¬ StableTensorDifferentials p Δ' Δ D₁ ⊆ TwoFormFamilyDefs.U p Δ Δ' T π π' ks ks' E (a) (D₁)

end PadicSections.G.Mv
