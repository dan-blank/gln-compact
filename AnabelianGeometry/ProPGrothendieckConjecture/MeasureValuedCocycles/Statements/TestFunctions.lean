import AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Statements.ProfiniteGroups

noncomputable section
namespace ProPGrothendieck.MeasureValuedCocycles
open Multiplicative NumberField
section
variable (p : ℕ) [Fact p.Prime]
abbrev LC (j k : ℕ) : Type := LocallyConstant (Fin j → ℤ_[p]) (ZMod (p ^ k))
variable {p}
def IsPadicMeasure {j : ℕ} (m : ∀ k, LC p j k → ZMod (p ^ k)) : Prop := (∀ k φ ψ, m k (φ + ψ) = m k φ + m k ψ) ∧
  ∀ k k' (θ : ZMod (p ^ k) →+ ZMod (p ^ k')) (φ : LC p j k) (ψ : LC p j k'), (∀ t, ψ t = θ (φ t)) → m k' ψ = θ (m k φ)
def IsTwistedPullback₂ {j k : ℕ} (b : ℤ_[p]) (τ : ℤ_[p] → ℤ_[p]) (φ ψ : LC p j k) : Prop := ∀ t, ψ t = PadicInt.toZModPow k b ^ j * φ (τ ∘ t)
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
def FreePair₂.sy {R : Type} [AddCommGroup R] (A : FreePair₂ p P) (j : ℕ) (Φ : P → R) (t : Fin j → ℤ_[p]) : R := IteratedDifference₃ (List.ofFn fun i => A.Y (t i) 1) Φ 1
variable (p) in
def DegreeFiltrationSet (N : Subgroup P) (j : ℕ) : Set P := {f | f ∈ N ∧ ∀ k (Φ : P → ZMod (p ^ k)), IsDegreeBelow N j Φ → Φ f = Φ 1}
def FreePair₂.ActsOnConjugateGenerators (A : FreePair₂ p P) (σ : P →* P) (b : ℤ_[p]) (τ : ℤ_[p] → ℤ_[p]) : Prop :=
  Continuous σ ∧ (∀ f ∈ A.N, σ f ∈ A.N) ∧ ∀ t, ∃ q ∈ A.N, σ (A.Y t 1) = q * A.Y (τ t) b * q⁻¹
structure Fil (A : FreePair₂ p P) where
  F : ℕ → Subgroup P
  pr : ∀ j, P → ∀ k, LC p j k → ZMod (p ^ k)
  one : F 1 = A.N
  zero : F 0 = A.N
  anti : ∀ j, F (j + 1) ≤ F j
  cl : ∀ j, IsClosed (F j : Set P)
  no : ∀ j, (F j).Normal
  comm : ∀ j, ∀ g ∈ A.N, ∀ f ∈ F j, g * f * g⁻¹ * f⁻¹ ∈ F (j + 1)
  sep : ∀ f, (∀ j, f ∈ F j) → f = 1
  lc : ∀ j k φ, IsLocallyConstant fun f => pr j f k φ
  mul : ∀ j k φ, ∀ f ∈ F j, ∀ g ∈ F j, pr j (f * g) k φ = pr j f k φ + pr j g k φ
  ms : ∀ j, ∀ f ∈ F j, IsPadicMeasure (pr j f)
  ker : ∀ j, ∀ f ∈ F j, (f ∈ F (j + 1) ↔ ∀ k φ, pr j f k φ = 0)
  en : ∀ σ b τ, A.ActsOnConjugateGenerators σ b τ → ∀ j, ∀ f ∈ F j, σ f ∈ F j ∧ ∀ k φ ψ, IsTwistedPullback₂ b τ φ ψ → pr j (σ f) k φ = pr j f k ψ
def FreePair₂.IsNormalisedAutomorphism (A : FreePair₂ p P) (b : MulAut P × ℤ_[p]ˣ) (f : P) : Prop := Continuous b.1 ∧ A.ex f = 1 ∧ A.ey f = 1 ∧
  (∀ t, b.1 (A.x (ofAdd t)) = A.x (ofAdd (b.2 * t))) ∧ ∀ t, b.1 (A.y (ofAdd t)) = f * A.y (ofAdd (b.2 * t)) * f⁻¹
structure MeasureFilteredGroup {B : Type} [Group B] (la : B →* ℤ_[p]ˣ) where
  F : ℕ → Subgroup B
  pr : ∀ j, B → ∀ k, LC p j k → ZMod (p ^ k)
  one : F 1 = la.ker
  anti : ∀ j, F (j + 1) ≤ F j
  no : ∀ j, (F j).Normal
  sep : ∀ f, (∀ j, f ∈ F j) → f = 1
  mul : ∀ j k φ, ∀ f ∈ F j, ∀ g ∈ F j, pr j (f * g) k φ = pr j f k φ + pr j g k φ
  ms : ∀ j, ∀ f ∈ F j, IsPadicMeasure (pr j f)
  ker : ∀ j, ∀ f ∈ F j, (f ∈ F (j + 1) ↔ ∀ k φ, pr j f k φ = 0)
  cj : ∀ σ j, ∀ f ∈ F j, ∀ k φ ψ, IsTwistedPullback₂ (la σ : ℤ_[p]) (fun t => (la σ : ℤ_[p]) * t) φ ψ → pr j (σ * f * σ⁻¹) k φ = pr j f k ψ
  co : ∀ j, ∀ f ∈ F j, ∀ k r, pr j f k (LocallyConstant.const _ r) = 0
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
def FX : Prop := ∀ (p : ℕ) [Fact p.Prime] (B : Type) [Group B] (la : B →* ℤ_[p]ˣ) (Γ : MeasureFilteredGroup la) (a σ : B) (j : ℕ),
  la a = 1 → ¬ IsOfFinOrder (la σ) → a * σ * a⁻¹ * σ⁻¹ ∈ Γ.F (j + 1) → a ∈ Γ.F (j + 1)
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
