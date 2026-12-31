module
public import AbcConjecture.NumberFields.Vojta.WeakDiscriminant.ProductFormulas
public import AbcConjecture.NumberFields.SharpDiscriminant.Statements.RationalSystems
public import AbcConjecture.NumberFields.Foundations.NumberFieldDefs

@[expose] public section

noncomputable section
namespace AbcNumberFields.V.Rational
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial NumberField Module AbcVojtaHyperbolicity AbcNumberFields.SharpDiscriminant.Rat
open AbcNumberFields.UniformInequality (lh lD)

def specialize {γ α R : Type} [CommRing R] (c : γ → R) (f : MvPolynomial (γ ⊕ α) ℤ) : MvPolynomial α R :=
  aeval (Sum.elim (fun g => C (c g)) X) f

def Killable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) {α β σ : Type} (den : MvPolynomial α (WittVector p K))
    (num : β → MvPolynomial α (WittVector p K)) (e : σ → α) (u : α) (τ : α ⊕ β → ℝ) (γ : ℝ) (a a' κ E k : ℕ) : Prop :=
  ∃ 𝒳 : Submodule K (Jet K n (α ⊕ β)), 𝒳 ≤ weightedDegreeLE p _ K 1 k ∧ 𝒳 ≤ weightedDegreeLE p _ K τ γ ∧
    (∀ Q ∈ 𝒳, ∃ B ∈ weightedDegreeLE p (fun _ : α ⊕ β => n) K 1 k, denBar p K n den ^ E * (Q - xBar p K n u ^ a * B) ∈
      null₀ p K n k (rel p K n den num) * weightedDegreeLE p _ K 1 k) ∧
    ∃ h : MvPolynomial σ K, h ≠ 0 ∧ h.IsHomogeneous κ ∧
      denBar p K n den ^ E * bar p _ K (rename (fun s => Sum.inl (e s)) h) ^ a' ∈
        (𝒳 ⊔ null₀ p K n k (rel p K n den num)) * weightedDegreeLE p _ K 1 k

def Family (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) {α β σ : Type} (den : MvPolynomial α (WittVector p K))
    (num : β → MvPolynomial α (WittVector p K)) (e : σ → α) (u : α) (τ : α ⊕ β → ℝ) (γ : ℝ) (κ k : ℕ) : Prop :=
  ∃ (m : ℕ) (P R : Fin m → Jet K n (α ⊕ β)) (A : Fin m → Jet K n α) (h : MvPolynomial σ K),
    (∀ i, P i ∈ weightedDegreeLE p _ K τ γ ∧ P i ∈ weightedDegreeLE p _ K 1 k ∧ R i ∈ weightedDegreeLE p _ K 1 k ∧ A i ∈ weightedDegreeLE p _ K 1 k ∧
      Vanishes p K n den num (P i - xBar p K n u * R i)) ∧ h ≠ 0 ∧ h.IsHomogeneous κ ∧
    Vanishes p K n den num (denBar p K n den * bar p _ K (rename (fun s => Sum.inl (e s)) h) -
      ∑ i, pull p K n .inl (A i) * P i)

structure IntegralPoint {γ α β F : Type} [Field F] [NumberField F] (den : MvPolynomial (γ ⊕ α) ℤ)
    (num : β → MvPolynomial (γ ⊕ α) ℤ) (k : ℕ) (ρ J : ℝ) (c : γ → 𝓞 F) (z : α ⊕ β → 𝓞 F) (τ : α ⊕ β → ℝ) (M : ℤ) :
    Prop where
  discr : lD F ≤ ρ * J
  small : ∀ g, lh (c g) ≤ ρ * J
  size : ∀ l, lh (z l) ≤ τ l * J ∧ τ l ≤ k
  den_ne : evalAt c (z ∘ .inl) den ≠ 0
  rel : ∀ l, evalAt c (z ∘ .inl) den * z (.inr l) = evalAt c (z ∘ .inl) (num l)
  modulus : M ≠ 0 ∧ lp M ≤ k * J

def HasForm {σ F : Type} [Field F] [NumberField F] (κ : ℕ) (r : ℝ) (y : σ → 𝓞 F) : Prop :=
  ∃ H : MvPolynomial σ (𝓞 F), H ≠ 0 ∧ H.IsHomogeneous κ ∧ (∀ a, lh (H.coeff a) ≤ r) ∧ eval y H = 0

def Stages : Prop := ∀ (γ α β σ : Type) [Fintype γ] [Fintype α] [Fintype β] [Fintype σ] (den : MvPolynomial (γ ⊕ α) ℤ)
  (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (u : α) (n k d a a' κ E : ℕ), 0 < n → ∀ r > (0 : ℝ), ∃ ρ > (0 : ℝ),
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (J γ' : ℝ) (c : γ → 𝓞 F) z τ M,
    IntegralPoint den num k ρ J c z τ M → 0 ≤ γ' → (d * γ' + 1) * J ≤ a * lp (Algebra.norm ℤ (z (.inl u))) →
    (∀ (p : ℕ) [Fact p.Prime], k < p → ¬ (p : ℤ) ∣ M → ∀ s : 𝓞 F →+* WittVector p (JetTheory.Kb p),
      denBar p _ n (β := β) (specialize (s ∘ c) den) ≠ 0 →
      Killable p _ n (specialize (s ∘ c) den) (fun l => specialize (s ∘ c) (num l)) e u τ γ' a a' κ E k) →
    HasForm κ (r * J) fun i => z (.inl (e i))

def CommonDenominator : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι] (x : ι → F),
  ∃ (N : ℕ) (y : ι → 𝓞 F), 0 < N ∧ Real.log N ≤ finrank ℚ F * ∑ i, ht (x i) ∧
    ∀ i, (y i : F) = N * x i ∧ lh (y i) ≤ 2 * finrank ℚ F * ∑ i, ht (x i)

def HouseLaws : Prop := ∀ (F : Type) [Field F] [NumberField F], 1 ≤ lD F ∧ ∀ x y : 𝓞 F,
  lh (x * y) ≤ lh x + lh y ∧ lh (x + y) ≤ max (lh x) (lh y) + 1 ∧ lh (-x) = lh x ∧ 0 ≤ lh x ∧
  (y ≠ 0 → lh x ≤ lh (x * y) + ((finrank ℚ F : ℝ) - 1) * lh y) ∧ ht (x : F) ≤ lh x ∧
  lp (Algebra.norm ℤ x) ≤ finrank ℚ F * lh x ∧
  (x ≠ 0 → lp (Algebra.norm ℤ x) = ∑ w : InfinitePlace F, w.mult * Real.log (w (x : F))) ∧
  (∀ L : ℝ, 0 ≤ L → (lh x ≤ L ↔ ∀ w : InfinitePlace F, w (x : F) ≤ Real.exp L)) ∧ ∀ n : ℤ, lh (n : 𝓞 F) = lp n

abbrev Extended (α β μ : Type) : Type := (α ⊕ β) ⊕ Fin 4 ⊕ μ ⊕ μ × μ × Bool

def extendedRel {α β σ μ R : Type} [CommRing R] (den : MvPolynomial α R) (num : β → MvPolynomial α R) (e : σ → α)
    (u : α) (a E : ℕ) (mon : μ → σ →₀ ℕ) : β ⊕ Bool ⊕ μ × μ → MvPolynomial (Extended α β μ) R
  | .inl l => rename (.inl ∘ .inl) den * X (.inl (.inr l)) - rename (.inl ∘ .inl) (num l)
  | .inr (.inl false) => X (.inr (.inl 1)) - X (.inr (.inl 0)) * rename (.inl ∘ .inl) den
  | .inr (.inl true) => X (.inr (.inl 2)) - X (.inl (.inl u)) ^ a * X (.inr (.inl 1)) ^ E
  | .inr (.inr (b, i)) => X (.inr (.inr (.inr (b, i, true)))) -
      (X (.inr (.inr (.inl b))) * rename (.inl ∘ .inl ∘ e) (monomial (mon i) 1) +
        X (.inr (.inl 3)) * X (.inr (.inr (.inr (b, i, false)))))

abbrev Free (ι φ : Type) : Type := Option ι ⊕ φ × Fin 4 ⊕ Fin 2
abbrev Dependent (ζ φ : Type) : Type := Option (φ × Bool × ζ)
def Free.denominator {ι φ : Type} (f : φ) (s : Bool) : Free ι φ := .inr (.inl (f, if s then 1 else 0))
def Free.coordinate {σ ν φ : Type} (o : Option σ) : Free (σ ⊕ ν) φ := .inl (o.map .inl)

open Classical in
def weightedSum {ι φ R : Type} [Fintype φ] [CommRing R] (A : ℕ) (x : Free ι φ → R) (D : R) (β : φ → R) (j : Fin 4)
    (s : Bool) : R :=
  ∑ f, x (.inr (.inl (f, j))) * x (Free.denominator f s) ^ A * D * ∏ f' ∈ Finset.univ.erase f, β f'

def Presents {γ ι ζ φ : Type} [Fintype φ] (𝒜 : Cover γ ι ζ φ) (A e : ℕ) (den cof : MvPolynomial (Option γ ⊕ Free ι φ) ℤ)
    (num : Dependent ζ φ → MvPolynomial (Option γ ⊕ Free ι φ) ℤ) : Prop :=
  ∀ (R : Type) [CommRing R] (c' : Option γ → R) (x : Free ι φ → R),
    (IsUnit (evalAt c' x den) → IsUnit (c' none) ∧ IsUnit (x (.inl none))) ∧
    ∀ (c : γ → R) (t : ι → R) (Θ : R), (∀ g, c' (some g) = c' none * c g) →
      (∀ l, x (.inl (some l)) = x (.inl none) * t l) → evalRoot c t Θ 𝒜.W = 0 →
      let D := evalAt c t 𝒜.D
      let β := fun f => evalRoot c t Θ (𝒜.β f)
      (IsUnit (evalAt c' x den) ↔ IsUnit (c' none) ∧ IsUnit (x (.inl none)) ∧ IsUnit D ∧ (∀ f, IsUnit (β f)) ∧
        (∀ f s, IsUnit (x (Free.denominator f s))) ∧ (∀ j, IsUnit (x (.inr (.inr j)))) ∧
        IsUnit (weightedSum A x D β 2 true)) ∧
      evalAt c' x den * x (.inl none) ^ e * ∏ f, β f =
        evalAt c' x cof * x (.inl none) ^ A * x (.inr (.inr 1)) * weightedSum A x D β 2 true ∧
      (IsUnit (evalAt c' x den) → ∀ w : Dependent ζ φ → R, (∀ l, evalAt c' x den * w l = evalAt c' x (num l)) ↔
        (∀ f s i, D * w (some (f, s, i)) = x (Free.denominator f s) * evalRoot c t Θ (𝒜.z f i)) ∧
        x (.inr (.inr 1)) * weightedSum A x D β 2 true =
          x (.inr (.inr 0)) * (weightedSum A x D β 3 false + w none * weightedSum A x D β 2 true))

def InputExists : Prop := ∀ (γ σ ν ζ φ : Type) [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ]
  (𝒜 : Cover γ (σ ⊕ ν) ζ φ) (n k e : ℕ) den cof num, 0 < n → 𝒜.W.natDegree = 1 → Presents 𝒜 (n * k) e den cof num →
  ∃ k' : ℕ, ∀ (p : ℕ) [Fact p.Prime] (c' : Option γ → WittVector p (JetTheory.Kb p))
    (c : γ → WittVector p (JetTheory.Kb p)), (∀ g, c' (some g) = c' none * c g) →
    ∀ (m : ℕ) (Q A : Fin m → Jet (JetTheory.Kb p) n σ) (R : Fin m → φ → Jet (JetTheory.Kb p) n ζ)
      (h : MvPolynomial σ (JetTheory.Kb p)), h ≠ 0 → h.totalDegree ≤ e → bar p _ _ h = ∑ i, A i * Q i →
    (∀ i, A i ∈ weightedDegreeLE p _ _ 1 k ∧ ∀ f, R i f ∈ weightedDegreeLE p _ _ 1 k ∧ 𝒜.Form p n c f (Q i) (R i f)) →
    ∀ (τ : Free (σ ⊕ ν) φ ⊕ Dependent ζ φ → ℝ) (s s' : ℝ), 0 ≤ s → (∀ f, τ (.inl (Free.denominator f true)) ≤ s ∧
      τ (.inl (.inr (.inl (f, 2)))) ≤ s' ∧ ∀ i, τ (.inr (some (f, true, i))) ≤ s) →
    ∀ k'' ≥ k', Family p _ n (specialize c' den) (fun l => specialize c' (num l)) Free.coordinate (.inr (.inr 0)) τ
      (τ (.inl (.inr (.inr 1))) + s' + (n * k : ℕ) * s) e k''

end AbcNumberFields.V.Rational
