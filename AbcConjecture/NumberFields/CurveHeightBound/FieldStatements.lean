import AbcConjecture.NumberFields.CurveHeightBound.AffineAlgebraStatements

noncomputable section
namespace AbcNumberFields.D
open NumberField Polynomial AbcFoundations AbcFoundations.WittJets.WittPolynomials
open AbcFoundations.JetTheory (Kb)

def dataHt {F : Type} [Field F] [NumberField F] (G : (BinaryFormRing F)[X]) (α β : F) (lam : BinaryFormRing F) : ℝ :=
  1 + hG G + AbcVojtaHyperbolicity.ht α + AbcVojtaHyperbolicity.ht β + hP lam + Real.log |(discr F : ℝ)|

abbrev toFieldPoly {F : Type} [Field F] [NumberField F] (Gi : (MvPolynomial (Fin 2) (𝓞 F))[X]) : (BinaryFormRing F)[X] :=
  Gi.map (MvPolynomial.map (algebraMap (𝓞 F) F))

abbrev reduceAt {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime] (σ : 𝓞 F →+* WittVector p (Kb p))
    (Gi : (MvPolynomial (Fin 2) (𝓞 F))[X]) : (BinaryFormRing (Kb p))[X] :=
  (Gi.map (MvPolynomial.map σ)).map (MvPolynomial.map wittReduction)

def IntegralModel (c1 : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (a N d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (G : (BinaryFormRing F)[X]) (α β : F) (lam : BinaryFormRing F), Data a N G α β lam →
  ∀ s t : F, G.eval₂ (MvPolynomial.eval ![1, t]) s = 0 →
    1 ≤ d ∧ 1 ≤ dataHt G α β lam ∧ 1 + Real.log |(discr F : ℝ)| ≤ dataHt G α β lam ∧
    (AbcVojtaHyperbolicity.ht t ≤ c1 a N d * dataHt G α β lam ∨
     ∃ (Gi : (MvPolynomial (Fin 2) (𝓞 F))[X]) (α₁ β₁ : 𝓞 F) (lam₁ : MvPolynomial (Fin 2) (𝓞 F)) (m0 : 𝓞 F)
       (z : Fin 5 → 𝓞 F),
      IsMonicWeightedForm a N Gi ∧ Data a N (toFieldPoly Gi) (α₁ : F) (β₁ : F) (lam₁.map (algebraMap (𝓞 F) F)) ∧
      (∀ i m, Real.log (max 1 (house (((Gi.coeff i).coeff m : 𝓞 F) : F))) ≤ c1 a N d * dataHt G α β lam) ∧
      Real.log (max 1 (house ((α₁ : 𝓞 F) : F))) ≤ c1 a N d * dataHt G α β lam ∧
      Real.log (max 1 (house ((β₁ : 𝓞 F) : F))) ≤ c1 a N d * dataHt G α β lam ∧
      (∀ m, Real.log (max 1 (house ((lam₁.coeff m : 𝓞 F) : F))) ≤ c1 a N d * dataHt G α β lam) ∧
      Real.log (max 1 (house ((m0 : 𝓞 F) : F))) ≤ c1 a N d * dataHt G α β lam ∧
      (∀ i, (rho Gi m0 i).totalDegree ≤ kD a N d ∧
        (∀ m, Real.log (max 1 (house (((rho Gi m0 i).coeff m : 𝓞 F) : F))) ≤ c1 a N d * dataHt G α β lam) ∧
        MvPolynomial.eval z (rho Gi m0 i) = 0) ∧
      (∀ l, Real.log (max 1 (house ((z l : 𝓞 F) : F))) ≤ wt a l * (AbcVojtaHyperbolicity.ht t + c1 a N d * dataHt G α β lam)) ∧
      (d : ℝ) * (AbcVojtaHyperbolicity.ht t - c1 a N d * dataHt G α β lam) ≤ lp (Algebra.norm ℤ (z 0)) ∧
      lp (Algebra.norm ℤ (z 0)) ≤ (d : ℝ) * (AbcVojtaHyperbolicity.ht t + c1 a N d * dataHt G α β lam) ∧
      m0 ≠ 0 ∧ z 0 ≠ 0 ∧
      MvPolynomial.eval ![0, 1] (res (toFieldPoly Gi) (derivative (toFieldPoly Gi))) ≠ 0 ∧
      MvPolynomial.eval ![((z 0 : 𝓞 F) : F), ((z 2 : 𝓞 F) : F)] (res (toFieldPoly Gi) (derivative (toFieldPoly Gi))) ≠ 0)

def RankReduction : Prop :=
  ∀ (d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) (𝓞 F)) (l : ℝ), 0 ≤ l →
    (∀ i j, Real.log (max 1 (house ((A i j : 𝓞 F) : F))) ≤ l) →
    ∃ E : ℤ, E ≠ 0 ∧ lp E ≤ (d : ℝ) * (m + n) * (l + Real.log (m + n + 1)) ∧
      ∀ (K : Type) [Field K] (φ : 𝓞 F →+* K), (E : K) ≠ 0 →
        (A.map (algebraMap (𝓞 F) F)).rank ≤ (A.map φ).rank

def DataReduction (c3 : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (a N d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (Gi : (MvPolynomial (Fin 2) (𝓞 F))[X]) (α₁ β₁ : 𝓞 F) (lam₁ : MvPolynomial (Fin 2) (𝓞 F)) (Λ : ℝ), 0 ≤ Λ →
    IsMonicWeightedForm a N Gi → Data a N (toFieldPoly Gi) (α₁ : F) (β₁ : F) (lam₁.map (algebraMap (𝓞 F) F)) →
    MvPolynomial.eval ![0, 1] (res (toFieldPoly Gi) (derivative (toFieldPoly Gi))) ≠ 0 →
    (∀ i m, Real.log (max 1 (house (((Gi.coeff i).coeff m : 𝓞 F) : F))) ≤ Λ) →
    Real.log (max 1 (house ((α₁ : 𝓞 F) : F))) ≤ Λ → Real.log (max 1 (house ((β₁ : 𝓞 F) : F))) ≤ Λ →
    (∀ m, Real.log (max 1 (house ((lam₁.coeff m : 𝓞 F) : F))) ≤ Λ) →
    ∃ E : ℤ, E ≠ 0 ∧ lp E ≤ c3 a N d * (1 + Λ) ∧
      ∀ (p : ℕ) [Fact p.Prime] (σ : 𝓞 F →+* WittVector p (Kb p)), ¬ (p : ℤ) ∣ E → kD a N d < p →
        IrreducibleCurveData a N (reduceAt σ Gi) (wittReduction (σ α₁)) (wittReduction (σ β₁)) (lam₁.map (wittReduction.comp σ))

def PointReduction (c5 : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (a N d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (Gi : (MvPolynomial (Fin 2) (𝓞 F))[X]) (m0 : 𝓞 F) (z : Fin 5 → 𝓞 F) (E₃ : ℤ) (Λ L : ℝ), 0 ≤ Λ → 0 ≤ L → E₃ ≠ 0 →
    IsMonicWeightedForm a N Gi → (∀ i m, Real.log (max 1 (house (((Gi.coeff i).coeff m : 𝓞 F) : F))) ≤ Λ) →
    Real.log (max 1 (house ((m0 : 𝓞 F) : F))) ≤ Λ →
    Real.log (max 1 (house ((z 0 : 𝓞 F) : F))) ≤ L → Real.log (max 1 (house ((z 2 : 𝓞 F) : F))) ≤ L →
    m0 ≠ 0 → z 0 ≠ 0 →
    MvPolynomial.eval ![0, 1] (res (toFieldPoly Gi) (derivative (toFieldPoly Gi))) ≠ 0 →
    MvPolynomial.eval ![((z 0 : 𝓞 F) : F), ((z 2 : 𝓞 F) : F)] (res (toFieldPoly Gi) (derivative (toFieldPoly Gi))) ≠ 0 →
    (∀ q, MvPolynomial.eval z (rho Gi m0 q) = 0) →
    ∃ E : ℤ, E ≠ 0 ∧ E₃ ∣ E ∧ lp E ≤ lp E₃ + c5 a N d * (1 + Λ) + 2 * d * (a * N ^ 2 + 1) * L ∧
      ∀ (p : ℕ) [Fact p.Prime] (σ : 𝓞 F →+* WittVector p (Kb p)), ¬ (p : ℤ) ∣ E →
        IsMonicWeightedForm a N (Gi.map (MvPolynomial.map σ)) ∧
        MvPolynomial.eval ![0, 1] (res (reduceAt σ Gi) (derivative (reduceAt σ Gi))) ≠ 0 ∧
        MvPolynomial.eval ![wittReduction (σ (z 0)), wittReduction (σ (z 2))] (res (reduceAt σ Gi) (derivative (reduceAt σ Gi))) ≠ 0 ∧
        wittReduction (σ (z 0)) ≠ 0 ∧ wittReduction (σ m0) ≠ 0 ∧
        ∀ q, MvPolynomial.eval (fun l => σ (z l)) (rho (Gi.map (MvPolynomial.map σ)) (σ m0) q) = 0


def dT {K : Type} [Field K] (u : K[X][X]) : K[X][X] := ∑ j ∈ u.support, monomial j (derivative (u.coeff j))

def dZero {K : Type} [Field K] (G u : K[X][X]) : K[X][X] := derivative G * dT u - dT G * derivative u

def KernelCharZero : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] [CharZero K] (G u : K[X][X]), G.Monic → Irreducible G →
    G ∣ derivative G * dZero G u - u * dZero G (derivative G) → ∃ c : K, G ∣ u - C (C c) * derivative G

end AbcNumberFields.D
