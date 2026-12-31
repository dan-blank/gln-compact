import Mathlib
import AnabelianGeometry.Foundations.Statements.Automorphic.Basic
import AnabelianGeometry.Foundations.GaloisRepresentations.CompatibleSystems.NarrowClassReduction
noncomputable section
open Classical Matrix Filter NumberField
namespace PadicSections.G.HilbertFormsSmallSlope
open PadicSections.G.SectionDatumSenTheory
open PadicSections.G.HilbertFormsHodgeTate hiding G1 IsSmallSlopeEigenform HeckeSemisimplicity B0 BoundedFormsSpan IsLimitOfFiniteSlopeForms okF BoundedFormsFiltration LevelSubgroupInclusion TotallyRealLevelStatement₂ BoundedFormsStatement TotallyRealLevelStatement TotallyRealFormExists X1 X2 Z0 Z2 Z1 HilbertGaloisRepExists PartialWeightOneLimitReduction HodgeTateMainImplication GaloisRepLocalCondition HBa
open RealQuadraticModularity (Fx)
def G1 (F : Type) [Field F] [NumberField F] (M : ℕ) : Subgroup (SpecialLinearGroup (Fin 2) F) :=
  Subgroup.closure {γ | (∃ a d : 𝓞 F, γ 0 0 = a ∧ γ 1 1 = d ∧ (M : 𝓞 F) ∣ a ^ 2 - 1) ∧ γ 0 1 ∈ HilbertQuasimodularForms.dual (⊤ : Ideal (𝓞 F)) ∧
    ∀ ξ ∈ HilbertQuasimodularForms.dual (⊤ : Ideal (𝓞 F)), ∃ c : 𝓞 F, γ 1 0 * ξ = M * (c : F)}
section F2
variable {F : Type} [Field F] [NumberField F]
variable {l : ℕ} [Fact l.Prime] (j : Qc →+* ℂ_[l])
def IsSmallSlopeEigensystem (M N : ℕ) (κ : HilbertQuasimodularForms.T F → ℤ) (ω : 𝓞 F) (la : Qc) (a : 𝓞 F → Qc) : Prop := ‖j (pw (κ - 2) ω)‖ < ‖j la‖ ^ 2 ∧
  ∃ A ≠ 0, IsHilbertModularFormCoeffs (G1 F M) κ A ∧ HeckeUOperator ω A = la • A ∧ ∀ π, IsPositiveDegreeOnePrimeOneMod N π → HeckeTOperator κ π A = a π • A
def HeckeOperatorsSemisimple (M N : ℕ) (κ : HilbertQuasimodularForms.T F → ℤ) (ω : 𝓞 F) : Prop := ∀ A (c : Qc), IsHilbertModularFormCoeffs (G1 F M) κ A →
  (∀ π, IsPositiveDegreeOnePrimeOneMod N π → HeckeTOperator κ π (HeckeTOperator κ π A - c • A) = c • (HeckeTOperator κ π A - c • A) → HeckeTOperator κ π A = c • A) ∧
  (‖j (pw (κ - 2) ω)‖ < ‖j c‖ ^ 2 → HeckeUOperator ω (HeckeUOperator ω A - c • A) = c • (HeckeUOperator ω A - c • A) → HeckeUOperator ω A = c • A)
structure B0 (V : HilbertQuasimodularForms.T F → ℤ) (M : ℕ) (A a : 𝓞 F → Qc) : Prop where
  fm : IsAdmissibleLevel₄ F l M ∧ A ≠ 0 ∧ IsHilbertModularFormCoeffs (G1 F M) V A ∧ ∃ Ω : IntermediateField ℚ Qc, FiniteDimensional ℚ Ω ∧ IsBoundedCoeffsOver j Ω A
  tp : ∀ π, IsPositiveDegreeOnePrimeOneMod M π → HeckeTOperator V π A = a π • A
  fs : ∃ p : Polynomial Qc, p.coeff 0 ≠ 0 ∧ ∀ ν, (p.sum fun i c => c * A ((l : 𝓞 F) ^ i * ν)) = 0
  ns : ∀ ω (μ : Qc), Pp l ω → HeckeUOperator ω A = μ • A → ∃ m > 0, μ ^ (2 * m) = pw (V - 2) ω ^ m
end F2
section D6
variable {F : Type} [Field F] [NumberField F] {l : ℕ} [Fact l.Prime]
variable (j : Qc →+* ℂ_[l]) (k : FinitePadicSubfield l) (Ω : IntermediateField ℚ Qc)
def BoundedFormsSpan₂ (M : ℕ) (κ : HilbertQuasimodularForms.T F → ℤ) : Submodule k.1 (𝓞 F → ℂ_[l]) := Submodule.span k.1 {f | ∃ A, IsHilbertModularFormCoeffs (G1 F M) κ A ∧ IsBoundedCoeffsOver j Ω A ∧ f = j ∘ A}
def LiesInPadicFormFamily (M : ℕ) (V : HilbertQuasimodularForms.T F → ℤ) (A : 𝓞 F → Qc) : Prop := ∃ (R e : ℕ) (r t : ℝ) (m : ℕ → ℕ) (f : ℕ → Fin R → 𝓞 F → ℂ_[l]) (f₀ : Fin R → 𝓞 F → ℂ_[l]),
  0 < e ∧ 0 < r ∧ j ∘ A ∈ Submodule.span k.1 (Set.range f₀) ∧ (∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ a, SupNormLe (f n a - f₀ a) ε) ∧
  (∀ (c : Fin R → ℂ_[l]) s, SupNormLe (∑ a, c a • f₀ a) s → ‖c‖ ≤ s) ∧ (∀ a, SupNormLe (f₀ a) 1) ∧ ∀ n, 0 < m n ∧ l ^ n ∣ m n ∧
    (Submodule.span k.1 (Set.range (f n)) : Set _) = BoundedHeckeUBackwardOrbitSet k ((l : 𝓞 F) ^ e) r (BoundedFormsSpan₂ j k Ω M fun τ => V τ + 2 * m n) ∧
    ∀ g ∈ Submodule.span k.1 (Set.range (f n)), ∀ s, SupNormLe (HeckeUOperator ((l : 𝓞 F) ^ e) g) s → SupNormLe g (t * s)
def okF (M N : ℕ) (V : HilbertQuasimodularForms.T F → ℤ) (ω : 𝓞 F) (m : ℕ → ℕ) (n : ℕ) (la : ℂ_[l]) (e : 𝓞 F → ℂ_[l]) : Prop :=
  ∃ la' a, IsSmallSlopeEigensystem j M N (fun τ => V τ + 2 * m n) ω la' a ∧ la = j la' ∧ ∀ π, IsPositiveDegreeOnePrimeOneMod N π → e π * rt j V π = j (a π)
end D6
def ShiftedWeightFormsSpan {F : Type} [Field F] [NumberField F] {l : ℕ} [Fact l.Prime] (j : Qc →+* ℂ_[l]) (k : FinitePadicSubfield l) (Ω : IntermediateField ℚ Qc)
    {K 𝓔 : Type} [Field K] [Field 𝓔] [Algebra K 𝓔] (i : K →+* ℂ_[l]) (s : (𝓞 F → K) → 𝓔) (Θ : 𝓞 F → K) (M t : ℕ) (κ : HilbertQuasimodularForms.T F → ℤ) (n : ℕ) :
    Submodule K 𝓔 := Submodule.span K {x | ∃ A, i ∘ A ∈ BoundedFormsSpan₂ j k Ω M (fun τ => κ τ + 2 * t * n) ∧ x = s A / s Θ ^ n}
def X1 : Prop := ∀ (l : ℕ) [Fact l.Prime] (F : Type) [Field F] [NumberField F] (j : Qc →+* ℂ_[l]) (k : FinitePadicSubfield l) (Ω : IntermediateField ℚ Qc),
    l ≠ 2 → IsTotallyReal F → 2 ≤ Module.finrank ℚ F → IsCoefficientField j k Ω F → ∀ (K : Type) [NontriviallyNormedField K] (𝓔 : Type) [NormedField 𝓔] [NormedAlgebra K 𝓔]
    (d e : ℕ) (ϖ : K) V U δ s (i : K →+* ℂ_[l]) (β : Fin d → F) φ μ (M t : ℕ) Θ, HodgeTateEtaleChartDefinitions.IsFrobeniusDerivationField (d := d) (𝓔 := 𝓔) (l ^ e) ϖ V U δ → HodgeTateEtaleChartDefinitions.IsBoundedSeriesEmbedding (l ^ e) V U δ s →
    (∀ c, ‖i c‖ = ‖c‖) → Set.range i = k.1 → IsPrimeToLIndexCoordinates l β φ μ → IsAdmissibleLevel₄ F l M → i ∘ Θ ∈ BoundedFormsSpan₂ j k Ω M (fun _ => 2 * t) → ‖s (se φ Θ) - 1‖ < 1 → 0 < t →
  ∀ κ, (0 ≤ κ → HodgeTateEtaleChartDefinitions.IsPolynomialGrowthFiltration d (ShiftedWeightFormsSpan j k Ω i (fun A => s (se φ A)) Θ M t κ)) ∧ ∀ n, ∀ x ∈ ShiftedWeightFormsSpan j k Ω i (fun A => s (se φ A)) Θ M t κ n,
    U ((s (se φ Θ) / V (s (se φ Θ))) ^ n * x) ∈ ShiftedWeightFormsSpan j k Ω i (fun A => s (se φ A)) Θ M t κ n ∧
    ∀ κ' n', ∀ x' ∈ ShiftedWeightFormsSpan j k Ω i (fun A => s (se φ A)) Θ M t κ' n', x * x' ∈ ShiftedWeightFormsSpan j k Ω i (fun A => s (se φ A)) Θ M t (κ + κ') (n + n')
def X2 : Prop := ∀ (l : ℕ) [Fact l.Prime] (F : Type) [Field F] [NumberField F] (j : Qc →+* ℂ_[l]) (k : FinitePadicSubfield l) (Ω : IntermediateField ℚ Qc),
    l ≠ 2 → IsTotallyReal F → 2 ≤ Module.finrank ℚ F → IsCoefficientField j k Ω F → ∀ (K : Type) [NontriviallyNormedField K] (𝓔 : Type) [NormedField 𝓔] [NormedAlgebra K 𝓔]
    (d e : ℕ) (ϖ : K) V U δ s (i : K →+* ℂ_[l]) (β : Fin d → F) φ μ (M t : ℕ) Θ, HodgeTateEtaleChartDefinitions.IsFrobeniusDerivationField (d := d) (𝓔 := 𝓔) (l ^ e) ϖ V U δ → HodgeTateEtaleChartDefinitions.IsBoundedSeriesEmbedding (l ^ e) V U δ s →
    (∀ c, ‖i c‖ = ‖c‖) → Set.range i = k.1 → IsPrimeToLIndexCoordinates l β φ μ → IsAdmissibleLevel₄ F l M → i ∘ Θ ∈ BoundedFormsSpan₂ j k Ω M (fun _ => 2 * t) → ‖s (se φ Θ) - 1‖ < 1 → 0 < t →
  ∀ y κ, 0 ≤ κ → HodgeTateEtaleChartDefinitions.HasUnitJacobian δ y → (∀ a, y a ∈ ShiftedWeightFormsSpan j k Ω i (fun A => s (se φ A)) Θ M t 0 1) → HodgeTateEtaleChartDefinitions.IsFilteredWithConnection y (ShiftedWeightFormsSpan j k Ω i (fun A => s (se φ A)) Θ M t κ)
def Z0 : Prop := ∀ (l : ℕ) [Fact l.Prime] (F : Type) [Field F] [NumberField F] (j : Qc →+* ℂ_[l]) (k : FinitePadicSubfield l) (Ω : IntermediateField ℚ Qc),
    l ≠ 2 → IsTotallyReal F → 2 ≤ Module.finrank ℚ F → IsCoefficientField j k Ω F → ∀ V M (A a : 𝓞 F → Qc), MultivariableSenOperator V → B0 j V M A a → IsBoundedCoeffsOver j Ω A →
  ∃ M' ≠ 0, M ∣ M' ∧ LiesInPadicFormFamily j k Ω M' V A
def Z2 : Prop := ∀ (l : ℕ) [Fact l.Prime] (F : Type) [Field F] [NumberField F] (j : Qc →+* ℂ_[l]) (k : FinitePadicSubfield l) (Ω : IntermediateField ℚ Qc),
    l ≠ 2 → IsTotallyReal F → 2 ≤ Module.finrank ℚ F → IsCoefficientField j k Ω F → ∀ (M N R e : ℕ) κ (ω : 𝓞 F) (r : ℝ) (f : Fin R → 𝓞 F → ℂ_[l]), IsAdmissibleLevel₄ F l M → M ∣ N → 0 ≤ κ → Pp l ω →
  HeckeOperatorsSemisimple j M N κ ω → LinearIndependent ℂ_[l] f → (Submodule.span k.1 (Set.range f) : Set _) = BoundedHeckeUBackwardOrbitSet k ((l : 𝓞 F) ^ e) r (BoundedFormsSpan₂ j k Ω M κ) →
  (∀ c : ℂ_[l], ∀ g ∈ Submodule.span ℂ_[l] (Set.range f), g ≠ 0 → HeckeUOperator ω g = c • g → ‖j (pw (κ - 2) ω)‖ < ‖c‖ ^ 2) →
  ∃ (B : Matrix (Fin R) (Fin R) ℂ_[l]) (A a : Fin R → 𝓞 F → Qc) (la : Fin R → Qc), IsUnit B ∧ ∀ z, j ∘ A z = ∑ b, B b z • f b ∧
    IsHilbertModularFormCoeffs (G1 F M) κ (A z) ∧ HeckeUOperator ω (A z) = la z • A z ∧ ∀ π, IsPositiveDegreeOnePrimeOneMod N π → HeckeTOperator κ π (A z) = a z π • A z
def Z1 : Prop := ∀ (l : ℕ) [Fact l.Prime] (F : Type) [Field F] [NumberField F] (j : Qc →+* ℂ_[l]) (k : FinitePadicSubfield l) (Ω : IntermediateField ℚ Qc),
    l ≠ 2 → IsTotallyReal F → 2 ≤ Module.finrank ℚ F → IsCoefficientField j k Ω F → ∀ V (M M' N : ℕ) (A a : 𝓞 F → Qc) ω, MultivariableSenOperator V → B0 j V M A a → M' ≠ 0 → M ∣ M' → M' ∣ N →
  LiesInPadicFormFamily j k Ω M' V A → Pp l ω → 1 < ‖j (pw (V - 2) ω)‖ → (∀ m : ℕ, 1 ≤ m → HeckeOperatorsSemisimple j M' N (fun τ => V τ + 2 * m) ω) →
  ∃ (m : ℕ → ℕ) (R : ℕ), (∀ n, 0 < m n ∧ l ^ n ∣ m n) ∧ Nonempty (EigensystemLimitData k (IsPositiveDegreeOnePrimeOneMod N) (okF j M' N V ω m) (fun π => j (a π) / rt j V π) R)
def EvenDegreeTwoPrimesParity {F : Type} [Field F] [NumberField F] {l : ℕ} [Fact l.Prime] (j : Qc →+* ℂ_[l]) (V : HilbertQuasimodularForms.T F → ℤ) : Prop := Even (Module.finrank ℚ F) ∧
  (∃ 𝔭 𝔮 : CompatibleSystemConstruction.FinitePrime₆ F, 𝔭 ≠ 𝔮 ∧ (l : 𝓞 F) ∈ 𝔭.asIdeal ⊓ 𝔮.asIdeal) ∧ ∀ ν : 𝓞 F, (l : 𝓞 F) ∣ ν ^ 2 - 1 → ‖j (pw V ν) - 1‖ < 1
section P
variable {l : ℕ} [Fact l.Prime]
def IsStableUnderIsometries (k : FinitePadicSubfield l) : Prop := ∀ σ : Au l, Iso σ → ∀ c ∈ k.1, σ c ∈ k.1
def IsTwistingCharacterPair (k : FinitePadicSubfield l) (η η₂ : Au l → ℂ_[l]) : Prop := IsCharacterCocycleOver k η ∧ IsCharacterCocycleOver k η₂ ∧ (∀ σ, IsIsometryFixingField k σ → ‖η₂ σ - 1‖ < 1) ∧ HasPureHodgeTateWeight (fun σ => !![η σ ^ 2 * chi σ]) 0
def PeriodRingCondition (k : FinitePadicSubfield l) (q : ℕ) (U : Au l → M2 l) (α : ℂ_[l]) : Prop := ∀ (B : Type) [Field B] (O : ValuationSubring B) sh ϖ (R : Type) [NormedCommRing R]
  (D : BmaxPeriodRing O sh k ϖ q R) te θ, D.IsTeichmullerThetaPair te θ → ∃ y ≠ 0, D.IsPeriodRow U (α • 1) y
def LocalTwistCondition (ι : HE.Cl ℚ →+* ℂ_[l]) (W : Subgroup AbsoluteGaloisGroupRat₄) (k₁ : FinitePadicSubfield l) (η η₂ : Au l → ℂ_[l]) (L : ℂ_[l] → (AbsoluteGaloisGroupRat₄ → M2 l) → Prop) : Prop :=
  IsTwistingCharacterPair k₁ η η₂ ∧ (∀ σ, IsIsometryFixingField k₁ σ → ProLSectionsOverRationals.rs ι σ ∈ W) ∧ ∀ (k : FinitePadicSubfield l) (q : ℕ), k₁.1 ≤ k.1 → IsStableUnderIsometries k → ∃ (i : ℕ) (c c₂ : ℂ_[l]),
    0 < i ∧ c ≠ 0 ∧ c ∈ k.1 ∧ c₂ ∈ k.1 ∧ ‖c₂ - 1‖ < 1 ∧ ∀ (m : ℕ) la ρ, HasTraceOfRepresentationWith k W L la ρ → HasNoInvariantLine W ρ → (∀ g ∈ W, (ρ g).det = cc l g ^ (1 + 2 * m)) →
      PeriodRingCondition k q (fun σ => (η σ * η₂ σ ^ m) • ρ (ProLSectionsOverRationals.rs ι σ)) (c * c₂ ^ m * la ^ i)
end P
def R0 : Prop := ∀ (l : ℕ) [Fact l.Prime] (j : RealQuadraticModularity.Qb →+* ℂ_[l]) (F : Type) [Field F] [NumberField F] V N x ε a (Ω : IntermediateField ℚ RealQuadraticModularity.Qb), l ≠ 2 →
  IsTotallyReal F → HilbertFormsHodgeTate.MultivariableSenOperator V → CuspFormModules.IsRaySeriesForm (F := F) V N x ε a → FiniteDimensional ℚ Ω → (∀ ν, a ν ∈ Ω) → (∀ 𝔫, ‖j (x 𝔫)‖ ≤ 1) →
  (∀ 𝔭 : CompatibleSystemConstruction.FinitePrime₆ F, (l : 𝓞 F) ∈ 𝔭.asIdeal → ∃ κ ω, CuspFormModules.IsSystemExponentAndCentre V x ε 𝔭 κ ω ∧ ∀ i > 0, (∀ y, ((κ y : ℂ) ^ 2 / ω y / (‖(κ y : ℂ)‖ ^ 2 : ℝ)) ^ i = 1) →
    ∀ y, (κ y : ℂ) ^ 2 / ω y = (‖(κ y : ℂ)‖ ^ 2 : ℝ)) → (∃ N' ≠ 0, ∀ ν : 𝓞 F, HilbertQuasimodularForms.Pos ν → ((N' : ℕ) : 𝓞 F) ∣ ν ^ 2 - 1 → ε (Ideal.span {ν}) ^ 2 = 1) → ∃ (M : ℕ) (B : 𝓞 F → RealQuadraticModularity.Qb), N ∣ M ∧ B0 j V M B a
def HBa : Prop := ∀ (l : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) W m L r (R : ℕ) (Z : EigensystemLimitData k (· ∈ W) (okG W m L) (fun g => (r g).trace) R), IsLimitOfSystems k W m L r Z →
  ∀ ι η η₂, LocalTwistCondition ι W k η η₂ L → HasNoInvariantLine W r → IsProjectivelyTrivial fun σ => r (ProLSectionsOverRationals.rs ι σ)
end PadicSections.G.HilbertFormsSmallSlope
