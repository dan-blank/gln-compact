module
public import AbcConjecture.NumberFields.Vojta.WeakDiscriminant.ProductFormulas
public import AbcConjecture.Foundations.WittJets.WittPolynomials.Filtrations

@[expose] public section

noncomputable section
namespace AbcNumberFields.V.Cover
open AbcFoundations AbcFoundations.WittJets.WittPolynomials Polynomial

section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ)

def jetSpan {η S : Type} [CommRing S] [Algebra K S] (x : η → WittVector p S) (k : ℝ) : Submodule K S :=
  (weightedDegreeLE p (fun _ : η => n) K 1 k).map (ev K _ x).toLinearMap

def InSpan {η S : Type} [CommRing S] [Algebra K S] (x : η → WittVector p S) (c : ℝ) (a : WittVector p S) : Prop :=
  ∀ j < n, a.coeff j ∈ jetSpan p K n x (c * (p : ℝ) ^ (j + 1) / p ^ n)
end

def SpanLaws : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) (η S : Type) [CommRing S]
  [Algebra K S] (x : η → WittVector p S),
    Monotone (jetSpan p K n x) ∧ (1 : S) ∈ jetSpan p K n x 0 ∧
    (∀ a b y z, y ∈ jetSpan p K n x a → z ∈ jetSpan p K n x b → y * z ∈ jetSpan p K n x (a + b)) ∧
    (∀ l, InSpan p K n x 1 (x l)) ∧ (∀ m : ℤ, InSpan p K n x 0 m) ∧
    (∀ (c : ℕ) a b, InSpan p K n x c a → InSpan p K n x c b → InSpan p K n x c (a + b) ∧ InSpan p K n x c (-a)) ∧
    (∀ (c c' : ℕ) a b, InSpan p K n x c a → InSpan p K n x c' b → InSpan p K n x (c + c' : ℕ) (a * b)) ∧
    ∀ (η' : Type) (y : η' → WittVector p S) (c : ℕ) (k : ℝ), (∀ l, InSpan p K n x c (y l)) →
      jetSpan p K n y k ≤ jetSpan p K n x (c * k)

def RootJets : Prop := ∀ G c n : ℕ, ∃ c' : ℕ, ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (η S : Type)
  [CommRing S] [Algebra K S] (x : η → WittVector p S) (g : (WittVector p S)[X]) (θ : WittVector p S) (u : S),
    g.natDegree ≤ G → (∀ k, InSpan p K n x c (g.coeff k)) → g.eval θ = 0 → u * ((derivative g).eval θ).coeff 0 = 1 →
    InSpan p K n x c (WittVector.teichmuller p (θ.coeff 0)) → InSpan p K n x c (WittVector.teichmuller p u) →
    InSpan p K n x c' θ

def ClearInverse : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) (η S : Type) [CommRing S]
  [Algebra K S] (x : η → WittVector p S) (v u : S) (c k : ℕ), 0 < n → v * u = 1 →
    InSpan p K n x c (WittVector.teichmuller p v) →
    ∀ y ∈ jetSpan p K n (fun o : Option η => o.elim (WittVector.teichmuller p u) x) k,
      v ^ (k * p ^ (n - 1)) * y ∈ jetSpan p K n x ((c + 1) * k : ℕ)

def PowerSums : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n N : ℕ) (η S : Type) [CommRing S]
  [Algebra K S] (x : η → WittVector p S) (e : Fin N → S) (k : ℝ), 0 < n →
    (∀ j < N, ∃ l, (∏ i, (X - C (e i))).coeff j = (x l).coeff 0) →
    ∀ y ∈ jetSpan p K n (fun o : Option η => o.elim (WittVector.teichmuller p e)
      fun l => WittVector.map (Pi.constRingHom (Fin N) S) (x l)) k, ∑ i, y i ∈ jetSpan p K n x k

def weight {S : Type} [CommRing S] {N : ℕ} (ε : Fin N → S) (i : Fin N) : S :=
  (derivative (∏ j, (X - C (ε j)))).eval (ε i) * ε i

def TraceForm : Prop := ∀ N M n k : ℕ, 0 < n → ∃ E k' : ℕ, 0 < E ∧ ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K]
  [CharP K p] (η ζ Ω : Type) [Field Ω] [Algebra K Ω] (x : η → WittVector p Ω) (ε : Fin N → WittVector p Ω)
  (Z : Fin N → ζ → WittVector p Ω) (a : ζ → Fin (M + 1) → η) (R : O K fun _ : ζ => n) (y : Ω),
    (∀ i, (weight ε i).coeff 0 ≠ 0) → (∀ j < N, ∃ l, (∏ i, (X - C (ε i))).coeff j = x l) →
    (∀ i w, ε i ^ M * Z i w = ∑ j, x (a w j) * ε i ^ (M - j)) → R ∈ weightedDegreeLE p _ K 1 k → (∀ i, y = ev K _ (Z i) R) →
    (∑ i, weight ε i ^ E).coeff 0 ^ p ^ (n - 1) * y ∈ jetSpan p K n x k'

def WeightSum : Prop := ∀ N E : ℕ, ∃ τ : MvPolynomial (Fin N) ℤ, ∀ (S : Type) [CommRing S] (ε : Fin N → S),
  MvPolynomial.aeval (fun j : Fin N => (∏ i, (X - C (ε i))).coeff j) τ = ∑ i, weight ε i ^ E

def Expansion : Prop := ∀ (S : Type) [CommRing S] [IsDomain S] (N : ℕ) (Θ : Fin N → S) (ϑ u : S),
  let W := ∏ i, (X - C (Θ i))
  let η := W.eval ϑ * u
  let ε := fun i => (∏ j ∈ Finset.univ.erase i, (ϑ - Θ j)) * u
  u * (derivative W).eval ϑ = 1 → η ≠ 0 → (∀ i, ε i * (ϑ - Θ i) = η) ∧
    (∀ j < N, (∏ i, (X - C (ε i))).coeff j = (-1) ^ (N - j) * (hasseDeriv (N - j) W).eval ϑ * η ^ (N - j - 1) * u) ∧
    ∀ (M : ℕ) (a : S[X]) (i : Fin N), a.natDegree ≤ M →
      ε i ^ M * a.eval (Θ i) = ∑ j : Fin (M + 1), (hasseDeriv j a).eval ϑ * (-η) ^ (j : ℕ) * ε i ^ (M - j)

def WittRoots : Prop := ∀ (p : ℕ) [Fact p.Prime] (Ω : Type) [Field Ω] [CharP Ω p] [IsAlgClosed Ω]
  (W : (WittVector p Ω)[X]), W.Monic → (W.map WittVector.constantCoeff).Separable →
    ∃ Θ : Fin W.natDegree → WittVector p Ω, W = ∏ i, (X - C (Θ i)) ∧ Function.Injective fun i => (Θ i).coeff 0

def GenericPoint : Prop := ∀ (γ σ ν ζ φ : Type) (𝒜 : Cover γ (σ ⊕ ν) ζ φ) (p : ℕ) [Fact p.Prime] (n : ℕ)
  (c : γ → WittVector p (JetTheory.Kb p)) (f : φ) (Q₀ : O (JetTheory.Kb p) fun _ : σ => n) (k : ℝ), 0 < n → 𝒜.W = X →
    (∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra (JetTheory.Kb p) Ω] (x : Pt p (σ ⊕ ν) Ω) (β : WittVector p Ω)
      (Z : Pt p ζ Ω), let c' := fun g => WittVector.map (algebraMap (JetTheory.Kb p) Ω) (c g)
      Function.Injective (ev (JetTheory.Kb p) (fun _ : σ ⊕ ν => n) x) → (evalAt c' x 𝒜.D).coeff 0 ≠ 0 →
      (∀ i, evalAt c' x 𝒜.D * Z i = evalRoot c' x 0 (𝒜.z f i)) → evalAt c' x 𝒜.D * β = evalRoot c' x 0 (𝒜.β f) →
      ∃ y ∈ jetSpan p (JetTheory.Kb p) n Z k,
        ev (JetTheory.Kb p) _ (fun l => x (.inl l)) Q₀ = β.coeff 0 ^ p ^ (n - 1) * y) →
    ∃ R ∈ weightedDegreeLE p _ (JetTheory.Kb p) 1 k, 𝒜.Form p n c f Q₀ R

abbrev Base (N M : ℕ) (ζ : Type) : Type := Fin N ⊕ Option ζ × Fin (M + 1) ⊕ Unit

structure IsBase {γ σ ν ζ φ : Type} (𝒜 : Cover γ (σ ⊕ ν) ζ φ) (M : ℕ) (τ : MvPolynomial (Fin 𝒜.W.natDegree) ℤ)
    (ℬ : Cover γ (σ ⊕ Option ν) (Base 𝒜.W.natDegree M ζ) φ) : Prop where
  trivial : ℬ.W = X
  values : ∀ (S : Type) [CommRing S] (c : γ → S) (x : σ ⊕ Option ν → S), IsUnit (evalAt c x ℬ.D) →
    let χ := evalAt c (x ∘ Sum.map id some)
    let ϑ := x (.inr none)
    ∃ u : S, u * (derivative (𝒜.W.map χ)).eval ϑ = 1 ∧ IsUnit (χ 𝒜.D) ∧ ∀ f, IsUnit (((𝒜.β f).map χ).eval ϑ) ∧
      let η := (𝒜.W.map χ).eval ϑ * u
      (∀ β, evalAt c x ℬ.D * β = evalRoot c x 0 (ℬ.β f) → χ 𝒜.D * β = ((𝒜.β f).map χ).eval ϑ) ∧
      ∀ Z : Base 𝒜.W.natDegree M ζ → S, (∀ w, evalAt c x ℬ.D * Z w = evalRoot c x 0 (ℬ.z f w)) →
        (∀ j, Z (.inl j) = (-1) ^ (𝒜.W.natDegree - j) * (hasseDeriv (𝒜.W.natDegree - j) (𝒜.W.map χ)).eval ϑ *
          η ^ (𝒜.W.natDegree - j - 1) * u) ∧
        (∀ i j, χ 𝒜.D * Z (.inr (.inl (some i, j))) = (hasseDeriv j ((𝒜.z f i).map χ)).eval ϑ * (-η) ^ (j : ℕ)) ∧
        (∀ j, ((𝒜.β f).map χ).eval ϑ * Z (.inr (.inl (none, j))) =
          (hasseDeriv j ((𝒜.β f).map χ)).eval ϑ * (-η) ^ (j : ℕ)) ∧
        MvPolynomial.aeval (fun j => Z (.inl j)) τ * Z (.inr (.inr ())) = 1
  ne_zero : ∀ (F : Type) [Field F] (c : γ → F) (x : σ ⊕ Option ν → F),
    let χ := evalAt c (x ∘ Sum.map id some)
    let ϑ := x (.inr none)
    χ 𝒜.D ≠ 0 → (𝒜.W.map χ).eval ϑ = 0 → (derivative (𝒜.W.map χ)).eval ϑ ≠ 0 →
      (∀ f, ((𝒜.β f).map χ).eval ϑ ≠ 0) →
      MvPolynomial.aeval (fun j : Fin 𝒜.W.natDegree => if (j : ℕ) + 1 = 𝒜.W.natDegree then (-1 : F) else 0) τ ≠ 0 →
      evalAt c x ℬ.D ≠ 0

def IsWeightSum {N : ℕ} (E : ℕ) (τ : MvPolynomial (Fin N) ℤ) : Prop := ∀ (S : Type) [CommRing S] (ε : Fin N → S),
  MvPolynomial.aeval (fun j : Fin N => (∏ i, (X - C (ε i))).coeff j) τ = ∑ i, weight ε i ^ E

end AbcNumberFields.V.Cover
