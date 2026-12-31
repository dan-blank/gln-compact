module
public import AbcConjecture.NumberFields.BinaryForm.AlgebraAtPrime.Defs

@[expose] public section

noncomputable section
namespace AbcNumberFields.BinaryForm.AlgebraAtPrime
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial AbcNumberFields.UniformInequality AbcNumberFields.BinaryForm

def levelWeight (p : ℕ) {ι : Type} (dep : ι → ℕ) : Var dep → ℕ := fun v => p ^ v.1.2

def lowSum (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {S : Type} [CommRing S] [Algebra K S] (m : ℕ)
    (P : O K (constDepth 2 (m + 1))) (x e : Pt p (Fin 2) S) : S :=
  ∑ I ∈ (cop p (constDepth 2 (m + 1)) K P).support.filter (fun I => deg p 1 I < 1),
    ev K (constDepth 2 (m + 1)) x (D p K I P) * ev K (constDepth 2 (m + 1)) e (monomial I 1)

def ClassIsobaric : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m q : ℕ) (θ : Fin q → WittVector p K) (R : ℕ) (l T s : ℝ)
    (P : O K (constDepth 2 (m + 1))) (N : ℕ), P ∈ formClass p K m θ R l T s →
    weightedHomogeneousComponent (levelWeight p (constDepth 2 (m + 1))) N P ∈ formClass p K m θ R l T s

def TeichmullerScale : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] {ι : Type} (dep : ι → ℕ) (S : Type) [CommRing S] [Algebra K S]
    (x : Pt p ι S) (c : S) (N : ℕ) (P : O K dep), P.IsWeightedHomogeneous (levelWeight p dep) N →
    ev K dep (fun l => WittVector.teichmuller p c * x l) P = c ^ N * ev K dep x P

def InverseTower : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] {ι : Type} (dep : ι → ℕ) (m : ℕ)
    (y : WittVector p (O K dep)), ∃ w : WittVector p (O K dep),
    WittVector.truncate (m + 1) (y * w) = WittVector.truncate (m + 1) (WittVector.teichmuller p (y.coeff 0 ^ (m + 1))) ∧
    (∀ (ω : ι → ℝ) (lam : ℝ), 0 ≤ lam → (∀ l, 0 ≤ ω l) →
      (∀ j ≤ m, y.coeff j ∈ weightedDegreeLE p dep K ω (lam * p ^ j / p ^ m)) →
      ∀ j ≤ m, w.coeff j ∈ weightedDegreeLE p dep K ω (m * lam * p ^ j / p ^ m)) ∧
    ∀ u : Var dep, (∀ j ≤ m, u ∉ (y.coeff j).vars) → ∀ j ≤ m, u ∉ (w.coeff j).vars

def WittDegree : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι : Type} (dep : ι → ℕ) (m : ℕ) (ω : ι → ℝ), (∀ l, 0 ≤ ω l) →
    (∀ (x y : WittVector p (O K dep)) (lam mu : ℝ), 0 ≤ lam → 0 ≤ mu →
      (∀ j ≤ m, x.coeff j ∈ weightedDegreeLE p dep K ω (lam * p ^ j / p ^ m)) →
      (∀ j ≤ m, y.coeff j ∈ weightedDegreeLE p dep K ω (mu * p ^ j / p ^ m)) → ∀ j ≤ m,
        (x * y).coeff j ∈ weightedDegreeLE p dep K ω ((lam + mu) * p ^ j / p ^ m) ∧
        (x + y).coeff j ∈ weightedDegreeLE p dep K ω (max lam mu * p ^ j / p ^ m) ∧
        (x - y).coeff j ∈ weightedDegreeLE p dep K ω (max lam mu * p ^ j / p ^ m)) ∧
    (∀ (c : O K dep) (lam : ℝ), 0 ≤ lam → c ∈ weightedDegreeLE p dep K ω (lam / p ^ m) →
      ∀ j ≤ m, (WittVector.teichmuller p c).coeff j ∈ weightedDegreeLE p dep K ω (lam * p ^ j / p ^ m)) ∧
    (∀ (c : WittVector p K) (j : ℕ), (WittVector.map (C : K →+* O K dep) c).coeff j ∈ weightedDegreeLE p dep K ω 0) ∧
    ∀ l, dep l = m + 1 → ∀ j ≤ m, (uni p dep K l).coeff j ∈ weightedDegreeLE p dep K ω (ω l * p ^ j / p ^ m)

def EvalDegree : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι : Type} (dep : ι → ℕ) (m : ℕ) (ω : ι → ℝ) (n : ℕ)
    (x : Pt p (Fin n) (O K dep)) (Λ D' : ℝ) (Q : O K (constDepth n (m + 1))), 0 ≤ Λ → (∀ l, 0 ≤ ω l) →
    (∀ i, ∀ j ≤ m, (x i).coeff j ∈ weightedDegreeLE p dep K ω (Λ * p ^ j / p ^ m)) → Q ∈ weightedDegreeLE p _ K 1 D' →
    ev K (constDepth n (m + 1)) x Q ∈ weightedDegreeLE p dep K ω (Λ * D')

def HighPart : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m k : ℕ) (ρ : Fin 5 → MvPolynomial (Letter r) (WittVector p K))
    (j₀ : Fin 5) (c' : WittVector p K) (P : O K (constDepth 2 (m + 1))) (x : Pt p (Fin 2) (O K (depOne r m)))
    (w : WittVector p (O K (depOne r m))) (D' Λ Γ : ℝ),
    P ∈ weightedDegreeLE p _ K 1 D' → D' ≤ k → 0 ≤ Λ → 0 ≤ Γ →
    (∀ i, ∀ j ≤ m, (x i).coeff j ∈ weightedDegreeLE p (depOne r m) K 1 (Λ * p ^ j / p ^ m)) →
    (∀ j ≤ m, w.coeff j ∈ weightedDegreeLE p (depOne r m) K 1 (Γ * p ^ j / p ^ m)) →
    ev K _ (x + ![0, WittVector.map C c' * relPointOne p K r m ρ j₀ * w]) P -
        lowSum p K m P x ![0, WittVector.map C c' * relPointOne p K r m ρ j₀ * w] ∈
      relIdealOne p K r m k ρ * weightedDegreeLE p (depOne r m) K 1 ((Λ + Γ) * D')

def LowSumDegree : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι : Type} (dep : ι → ℕ) (m : ℕ) (ω : ι → ℝ)
    (P : O K (constDepth 2 (m + 1))) (x e : Pt p (Fin 2) (O K dep)) (Λ D' : ℝ), 0 ≤ Λ → (∀ l, 0 ≤ ω l) →
    (∀ i, ∀ j ≤ m, (x i).coeff j ∈ weightedDegreeLE p dep K ω (Λ * p ^ j / p ^ m) ∧
      (e i).coeff j ∈ weightedDegreeLE p dep K ω (Λ * p ^ j / p ^ m)) →
    P ∈ weightedDegreeLE p _ K 1 D' → lowSum p K m P x e ∈ weightedDegreeLE p dep K ω (Λ * D')

end AbcNumberFields.BinaryForm.AlgebraAtPrime
