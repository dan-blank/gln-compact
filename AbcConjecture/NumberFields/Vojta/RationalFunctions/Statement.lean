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

def DescentStep : Prop := ∀ (d a c : ℕ) (G : Fin d → ℕ), ∃ k : ℕ, ∀ (p : ℕ) [Fact p.Prime] (K ι : Type) [Field K] (n : ℕ)
  (I : Submodule K (Jet K n ι)) (g : Jet K n ι) (h ℓ t w v : Fin d → Jet K n ι), g ∈ weightedDegreeLE p _ K 1 c →
  (∀ i, h i ∈ weightedDegreeLE p _ K 1 c ∧ ℓ i ∈ weightedDegreeLE p _ K 1 c ∧ t i ∈ weightedDegreeLE p _ K 1 c ∧ w i ∈ weightedDegreeLE p _ K 1 c ∧ v i ∈ weightedDegreeLE p _ K 1 c ∧
    ℓ i - (t i * h i + w i * v i) ∈ I) →
  let F : ℕ → Jet K n ι := fun j => g * ∏ i : Fin d,
    if (i : ℕ) < j then ℓ i ^ (a + G i) * ∏ i' ∈ Finset.univ.erase i, w i' ^ G i else h i ^ a
  ∀ j : Fin d, F (j + 1) ∈ weightedDegreeLE p _ K 1 k ∧
    F (j + 1) ∈ (Submodule.span K {(∏ i, w i) ^ G j} ⊔ I ⊔ Submodule.span K {F j}) * weightedDegreeLE p _ K 1 k

def Prescribed : Prop := ∀ (F : Type) [Field F] [NumberField F] (I : Ideal (𝓞 F)), I ≠ ⊥ →
  ∀ t : InfinitePlace F → ℝ, Real.log (Ideal.absNorm I) ≤ ∑ w : InfinitePlace F, w.mult * t w →
    ∃ u ∈ I, u ≠ 0 ∧ ∀ w : InfinitePlace F, |Real.log (w (u : F)) - t w| ≤ 2 * finrank ℚ F * lD F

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

def StagesAlgebra : Prop := ∀ (d N n k a a' κ E : ℕ), 0 < n → ∃ c₀ : ℕ, ∀ G : ℕ → ℕ, ∃ k₀ : ℕ, ∀ k' ≥ k₀,
  ∀ (p : ℕ) [Fact p.Prime] (K α β σ μ : Type) [Field K] [CharP K p] [Fintype α] [Fintype β] [Fintype μ] [DecidableEq μ]
    (den : Fin d → MvPolynomial α (WittVector p K)) (num : Fin d → β → MvPolynomial α (WittVector p K)) (e : σ → α)
    (u : α) (mon : μ → σ →₀ ℕ) (τ : Extended α β μ → ℝ) (γ' t s : ℝ) (γ : ℕ → ℝ),
    (∀ i, (den i).totalDegree ≤ N) → Function.Injective mon → (∀ b, Finsupp.degree b = κ → b ∈ Set.range mon) →
    (∀ l, 0 ≤ τ l ∧ τ l ≤ t) → (∀ b i, τ (.inr (.inr (.inr (b, i, true)))) ≤ s) →
    (∀ i, Killable p K n (den i) (num i) e u (τ ∘ .inl) γ' a a' κ E k) →
    d * (γ' + E * τ (.inr (.inl 1))) ≤ γ 0 →
    (∀ j < d, c₀ * t + ∑ i ∈ Finset.range (j + 1), ((a' + G i) * s + G i * (d - 1) * τ (.inr (.inl 3))) ≤ γ (j + 1)) →
    ∀ x : Pt p (Extended α β μ × Fin d) K,
      (∀ Q ∈ null (ι := Extended α β μ × Fin d) (κ := (β ⊕ Bool ⊕ μ × μ) × Fin d) (φ := Unit) p K n k'
        (fun q => eval₂ (WittVector.map C) (fun l => uni p (fun _ : Extended α β μ × Fin d => n) K (l, q.2))
          (extendedRel (den q.2) (num q.2) e u a E mon q.1)) (fun q => τ q.1) γ
        (fun j _ => (∏ i, bar p _ K (X (.inr (.inl (if j = 0 then 2 else 3)), i))) ^ (if j = 0 then 1 else G (j - 1)))
        (d + 1), ev K _ x Q = 0) →
      ∃ i, (x (.inr (.inl 1), i) * eval (fun l => x (.inl (.inl l), i)) (den i) * x (.inr (.inl 3), i) *
        (Matrix.of fun b j => x (.inr (.inr (.inr (b, j, true))), i)).det).coeff 0 = 0

def Merge : Prop := ∀ (ζ φ : Type) [Fintype ζ] [Fintype φ] (d A : ℕ) (C : ℝ), ∃ N : ℕ,
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (J : ℝ) (z : φ → ζ → F) (β : φ → F)
    (a : InfinitePlace F → φ) (b : FinitePlace F → φ), lD F ≤ J → (∀ f i, ht (z f i) ≤ C * J) →
    (∀ f, β f ≠ 0 ∧ ht (β f) ≤ C * J) → (∀ (w : FinitePlace F) i, w (z (b w) i) ≤ 1) →
    (∀ (v : InfinitePlace F) i, v (z (a v) i) ≤ 1) →
    ∃ (n : φ → Bool → 𝓞 F) (w : φ → Bool → ζ → 𝓞 F) (y g : φ → 𝓞 F) (U M μ : 𝓞 F) (ν ν' : ℝ),
      (∀ f s, n f s ≠ 0 ∧ lh (n f s) ≤ ν ∧ ∀ i, (w f s i : F) = n f s * z f i ∧ lh (w f s i) ≤ ν) ∧
      (∀ f, lh (y f) ≤ ν' ∧ lh (g f) ≤ N * J) ∧ ν ≤ N * J ∧ ν' ≤ N * J ∧ U ≠ 0 ∧ lh U ≤ N * J ∧ M ≠ 0 ∧
      lh M ≤ N * lD F ∧ lh μ ≤ N * J ∧ ∑ f, (y f : F) * n f true ^ A / β f ≠ 0 ∧
      (M : F) * ∑ f, (y f : F) * n f true ^ A / β f =
        U * (∑ f, (g f : F) * n f false ^ A / β f + μ * ∑ f, (y f : F) * n f true ^ A / β f) ∧
      d * (ν' + A * ν) + orderSum β a b ≤ lp (Algebra.norm ℤ U) + N * lD F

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
