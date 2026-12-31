import AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Statements.ProfiniteGroups

noncomputable section
namespace ProPGrothendieck.MeasureValuedCocycles
open Multiplicative NumberField
section
variable (p : ℕ) [Fact p.Prime]
variable {p}
variable (p) (P : Type) [Group P] [TopologicalSpace P]
structure FreePair₂ where
  x : Multiplicative ℤ_[p] →ₜ* P
  y : Multiplicative ℤ_[p] →ₜ* P
  ex : P →ₜ* Multiplicative ℤ_[p]
  ey : P →ₜ* Multiplicative ℤ_[p]
  free : Fr p (x (ofAdd 1)) (y (ofAdd 1))
  gen : Dense (Subgroup.closure {x (ofAdd 1), y (ofAdd 1)} : Set P)
  xx : ∀ t, ex (x t) = t
  xy : ∀ t, ex (y t) = 1
  yx : ∀ t, ey (x t) = 1
  yy : ∀ t, ey (y t) = t
variable {p P}
def FreePair₂.N (A : FreePair₂ p P) : Subgroup P := A.ex.toMonoidHom.ker
def FreePair₂.Y (A : FreePair₂ p P) (t b : ℤ_[p]) : P := A.x (ofAdd t) * A.y (ofAdd b) * (A.x (ofAdd t))⁻¹
def IteratedDifference₃ {R : Type} [AddCommGroup R] (l : List P) (Φ : P → R) : P → R := l.foldr (fun k Ψ g => Ψ (g * k) - Ψ g) Φ
def IsDegreeBelow {R : Type} [AddCommGroup R] (N : Subgroup P) (j : ℕ) (Φ : P → R) : Prop :=
  IsLocallyConstant Φ ∧ ∀ l : List P, l.length = j → (∀ k ∈ l, k ∈ N) → ∀ g ∈ N, IteratedDifference₃ l Φ g = 0
variable (p) in
def DegreeFiltrationSet (N : Subgroup P) (j : ℕ) : Set P := {f | f ∈ N ∧ ∀ k (Φ : P → ZMod (p ^ k)), IsDegreeBelow N j Φ → Φ f = Φ 1}
def FreePair₂.IsNormalisedAutomorphism (A : FreePair₂ p P) (b : MulAut P × ℤ_[p]ˣ) (f : P) : Prop := Continuous b.1 ∧ A.ex f = 1 ∧ A.ey f = 1 ∧
  (∀ t, b.1 (A.x (ofAdd t)) = A.x (ofAdd (b.2 * t))) ∧ ∀ t, b.1 (A.y (ofAdd t)) = f * A.y (ofAdd (b.2 * t)) * f⁻¹
def ArithmeticCharacterCondition {G W : Type} [Group G] [TopologicalSpace G] (χ : G →* ℤ_[p]ˣ) (J : W → Subgroup G) : Prop :=
  Continuous χ ∧ (∀ w, ∃ g ∈ J w, ¬ IsOfFinOrder (χ g)) ∧
    ∀ (U : OpenSubgroup G) (ψ : U →* Multiplicative ℤ_[p]), Continuous ψ → (∀ w (g : U), g.1 ∈ J w → ψ g = 1) → ψ = 1
variable {G E P' E' : Type} [Group G] [TopologicalSpace G] [Group E] [TopologicalSpace E] [Group P'] [TopologicalSpace P'] [Group E'] [TopologicalSpace E']
  {n : ℕ} {χ : G →* ℤ_[p]ˣ} {s : G →* Equiv.Perm (Fin (n + 2))}
end

def ProPGroupAuxiliaryProperty : Prop := ∀ (p : ℕ) [Fact p.Prime] (P : Type) [Group P] [TopologicalSpace P] [Pf P], (∀ U : OpenSubgroup P, ∃ e, U.toSubgroup.index = p ^ e) →
  ∀ f : P, f ≠ 1 → ∃ (j : ℕ) (Φ : P → ZMod (p ^ 1)), IsDegreeBelow ⊤ j Φ ∧ Φ f ≠ Φ 1
def IteratedDifferencePermutation : Prop := ∀ (P : Type) [Group P] [TopologicalSpace P] [Pf P] (R : Type) [AddCommGroup R] (N : Subgroup P) (l l' : List P) (Φ : P → R),
  IsDegreeBelow N (l.length + l'.length + 2) Φ → (∀ k ∈ l, k ∈ N) → (∀ k ∈ l', k ∈ N) → IsLocallyConstant (fun k => IteratedDifference₃ (l ++ k :: l') Φ 1) ∧
    ∀ k ∈ N, ∀ k' ∈ N, IteratedDifference₃ (l ++ (k * k') :: l') Φ 1 = IteratedDifference₃ (l ++ k :: l') Φ 1 + IteratedDifference₃ (l ++ k' :: l') Φ 1
def DegreeFiltrationProperties : Prop := ∀ (p : ℕ) [Fact p.Prime] (P : Type) [Group P] [TopologicalSpace P] [Pf P] (N : Subgroup P) (j : ℕ),
  (∀ f ∈ DegreeFiltrationSet p N j, ∀ k (Φ : P → ZMod (p ^ k)), IsDegreeBelow N (j + 1) Φ → ∀ g ∈ N, Φ (g * f) = Φ g + Φ f - Φ 1 ∧ Φ (f * g) = Φ g + Φ f - Φ 1) ∧
  (∃ H : Subgroup P, (H : Set P) = DegreeFiltrationSet p N j) ∧ DegreeFiltrationSet p N (j + 1) ⊆ DegreeFiltrationSet p N j ∧ (∀ g ∈ N, ∀ f ∈ DegreeFiltrationSet p N j, g * f * g⁻¹ * f⁻¹ ∈ DegreeFiltrationSet p N (j + 1)) ∧
  ∀ σ : P →* P, Continuous σ → (∀ f ∈ N, σ f ∈ N) → ∀ f ∈ DegreeFiltrationSet p N j, σ f ∈ DegreeFiltrationSet p N j
def FiniteSubextensionProperty : Prop := ∀ (K Ω : Type) [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω] (L : IntermediateField K Ω) [FiniteDimensional K L] [IsGalois K L]
  (w : Ideal (𝓞 Ω)), w.IsMaximal → (w.inertia (Ω ≃ₐ[K] Ω)).map (AlgEquiv.restrictNormalHom L) = (w.comap (algebraMap (𝓞 L) (𝓞 Ω))).inertia (L ≃ₐ[K] L)
def TM : Prop := ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] [IsGalois F L] (p a : ℕ) (Q : Ideal (𝓞 L)) (g : L ≃ₐ[F] L),
  (∀ h, Commute g h) → Q.IsMaximal → (p : 𝓞 L) ∉ Q → g ∈ Q.inertia (L ≃ₐ[F] L) → g ^ p ^ a = 1 →
  g ^ (Ideal.absNorm (Q.comap (algebraMap (𝓞 F) (𝓞 L))) - 1) = 1
def H1 : Prop := ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] [IsGalois F L], (∀ Q : Ideal (𝓞 L), Q.IsMaximal → Q.inertia (L ≃ₐ[F] L) = ⊥) →
  ∀ I : Ideal (𝓞 L), (∀ g : L ≃ₐ[F] L, ∀ a ∈ I, g • a ∈ I) → ∃ I₀ : Ideal (𝓞 F), I = I₀.map (algebraMap _ _)
def H2 : Prop := ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] [IsGalois F L] (σ : L ≃ₐ[F] L), (∀ g, g ∈ Subgroup.zpowers σ) → (∀ Q : Ideal (𝓞 L), Q.IsMaximal → Q.inertia (L ≃ₐ[F] L) = ⊥) →
  ∃ T : Finset (𝓞 L)ˣ, T.card ≤ Units.torsionOrder F * classNumber F ∧ ∀ u : (𝓞 L)ˣ, IsOfFinOrder (Algebra.norm F ((u : 𝓞 L) : L)) →
    ∃ t ∈ T, ∃ ε : (𝓞 L)ˣ, (u : 𝓞 L) * ε = t * σ • (ε : 𝓞 L)
def H3 : Prop := ∀ (M : Type) [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M] (σ : Module.End ℤ M) (n r : ℕ) (T : Finset M), 0 < n → σ ^ n = 1 →
  Module.finrank ℤ (LinearMap.range (∑ i ∈ Finset.range n, σ ^ i)) ≤ r → (∀ a, (∑ i ∈ Finset.range n, σ ^ i) a = 0 → ∃ t ∈ T, ∃ e, a = t + (σ e - e)) →
  (LinearMap.det (σ - 1 + ∑ i ∈ Finset.range n, σ ^ i)).natAbs ≤ T.card * n ^ (2 * r)
def H4 : Prop := ∀ (X : Type) [Fintype X] (π : Equiv.Perm X) (n r : ℕ), 0 < n → π ^ n = 1 → (∀ i x, (π ^ i) x = x → n ∣ i) → Fintype.card X = n * r →
  ∀ Θ : Module.End ℝ (X → ℝ), (∀ v x, Θ v x = v (π x)) → |LinearMap.det (Θ - 1 + ∑ i ∈ Finset.range n, Θ ^ i)| = (n : ℝ) ^ (2 * r)
def H5 : Prop := ∀ (X ι M : Type) [Fintype X] [Fintype ι] [AddCommGroup M] (b : Module.Basis ι ℤ M) (lg : M →+ (X → ℝ)) (θ : Module.End ℤ M)
  (Θ : Module.End ℝ (X → ℝ)) (c : ℝ), LinearIndependent ℝ (fun i => lg (b i)) → Fintype.card ι + 1 = Fintype.card X → (∀ m, ∑ x, lg m x = 0) →
  (∀ m, lg (θ m) = Θ (lg m)) → (∀ v, ∑ x, Θ v x = c * ∑ x, v x) → LinearMap.det Θ = c * (LinearMap.det θ : ℤ)
def H6 : Prop := ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] [IsGalois F L] [IsTotallyComplex F],
  (∀ (g : L ≃ₐ[F] L) (w : InfinitePlace L), g • w = w → g = 1) ∧ Fintype.card (InfinitePlace L) = Module.finrank F L * Fintype.card (InfinitePlace F)
def H9 : Prop := ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] [IsGalois F L] [IsTotallyComplex F] [IsCyclic (L ≃ₐ[F] L)], (∀ Q : Ideal (𝓞 L), Q.IsMaximal → Q.inertia (L ≃ₐ[F] L) = ⊥) →
  Module.finrank F L ≤ Units.torsionOrder F * classNumber F
def TotallyComplexGaloisLemma : Prop := ∀ (p : ℕ) [Fact p.Prime] (K Ω : Type) [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω] [IsTotallyComplex K] (ψ : (Ω ≃ₐ[K] Ω) →* Multiplicative ℤ_[p]), Continuous ψ →
  (∀ w : Ideal (𝓞 Ω), w.IsMaximal → (p : 𝓞 Ω) ∈ w → ∀ g ∈ w.inertia (Ω ≃ₐ[K] Ω), ψ g = 1) → ψ = 1
def LocalGaloisLemmaAtPrime : Prop := ∀ (p : ℕ) [Fact p.Prime] (K Ω : Type) [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω] (w : Ideal (𝓞 Ω)), w.IsMaximal → (p : 𝓞 Ω) ∈ w →
  ∃ g ∈ w.inertia (Ω ≃ₐ[K] Ω), ¬ IsOfFinOrder (cy p K Ω g)
def CyclotomicArithmeticCondition : Prop := ∀ (p : ℕ) [Fact p.Prime] (K Ω : Type) [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω],
  ArithmeticCharacterCondition (cy p K Ω) fun w : {w : Ideal (𝓞 Ω) // w.IsMaximal ∧ (p : 𝓞 Ω) ∈ w} => w.1.inertia (Ω ≃ₐ[K] Ω)
end ProPGrothendieck.MeasureValuedCocycles
