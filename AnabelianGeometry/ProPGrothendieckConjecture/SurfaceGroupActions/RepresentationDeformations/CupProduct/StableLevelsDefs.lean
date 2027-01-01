import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.CoefficientOperators

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.B
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Matrix
section
variable {G A n : Type} [Group G] {g : ℕ}
def cm (a b : Fin g → G) (i : Fin g) : G := a i * b i * (a i)⁻¹ * (b i)⁻¹
def pf (a b : Fin g → G) (i : Fin g) : G := ((List.ofFn (cm a b)).take i).prod
def cv [AddCommGroup A] (c : G → G → A) (a b : Fin g → G) : A := ∑ i, (c (a i) (b i) - c (b i) (a i) - c (cm a b i) (b i * a i) + c (pf a b i) (cm a b i))
def IsTrivialActionTwoCocycle [Add A] (c : G → G → A) : Prop := ∀ x y z, c x y + c (x * y) z = c x (y * z) + c y z
variable [CommRing A] [Fintype n] [DecidableEq n]
def ad (u : GL n A) (x : Matrix n n A) : Matrix n n A := u.1 * x * u⁻¹.1
def RelationDerivative (α β : Fin g → GL n A) (ξ : Fin g ⊕ Fin g → Matrix n n A) : Matrix n n A := ∑ i, ad (pf α β i) (ξ (.inl i) * (α i)⁻¹.1 + ad (α i) (ξ (.inr i) * (β i)⁻¹.1) -
  ad (α i * β i * (α i)⁻¹) (ξ (.inl i) * (α i)⁻¹.1) - ad (cm α β i) (ξ (.inr i) * (β i)⁻¹.1))
def vl (α β : Fin g → GL n A) (i : Fin g ⊕ Fin g) : Matrix n n A := (Sum.elim α β i).1
end
section
variable {p : ℕ} [Fact p.Prime] {X : Fr p} {σ n : Type} [Fintype n] [DecidableEq n]
def HasTwoMinors (b : Prop) (ρ : X.Q →* Matrix n n (PS p σ)) (i : ℕ) : Prop := HasScalarCommutant₂ ρ ∧
  (∃ (D : Fin ((2 * X.g - 2) * Fintype.card n ^ 2 + 2) → X.Q → Matrix n n (PS p σ)) (w w' : _ → GeometricWordSpace X), (∀ j, De ρ (D j) ∧ (b → ∀ m k l I, ‖D j (X.z m) k l I‖ ≤ 1)) ∧
    (of fun k j => dF ρ (w k) (w' k) (D j)).det ≠ 0) ∧
  ∃ (v : Fin ((2 * X.g - 1) * Fintype.card n ^ 2 + 1) → X.I → Matrix n n (PS p σ)) (s : _ → X.I × n × n), (of fun k j => v j (s k).1 (s k).2.1 (s k).2.2).det ≠ 0 ∧
    ∀ j, (∃ k l, ∀ m, v j m = single k l 1 * ρ (X.z m) - ρ (X.z m) * single k l 1) ∨ (∃ k, v j = Pi.single k (ρ (X.z k))) ∨ ∃ w, HasLeadingTerm₃ w i 0 ∧ v j = cw (ev w) ρ ∘ X.z
end
def ForAllSurfaceMatrixTuples (T : ∀ (A n : Type) [CommRing A] [Fintype n] [DecidableEq n] (g : ℕ), (Fin g → GL n A) → (Fin g → GL n A) → Prop) : Prop :=
  ∀ (A n : Type) [CommRing A] [Fintype n] [DecidableEq n] g α β, T A n g α β
def LinearisedRelationProperties : Prop := ForAllSurfaceMatrixTuples fun A n _ _ _ g α β => IsLinearMap A (RelationDerivative α β) ∧ (∀ ξ, (RelationDerivative α β ξ).trace = 0) ∧
  (∀ (B : Type) [CommRing B] (f : A →+* B) α' β', (∀ i, vl α' β' i = (vl α β i).map f) → ∀ ξ, RelationDerivative α' β' (fun i => (ξ i).map f) = (RelationDerivative α β ξ).map f) ∧
  (∀ (K : Ideal A) (α' β' : Fin g → GL n A), (∀ i k l, (vl α' β' i - vl α β i) k l ∈ K) → ∀ k l, ((rel α' β').1 - (1 + RelationDerivative α β (vl α' β' - vl α β)) * (rel α β).1) k l ∈ K ^ 2) ∧
  (∀ (K : Ideal A) ξ, (∀ i k l, (vl α β i - 1) k l ∈ K) → ∀ k l, (RelationDerivative α β ξ - (mu (vl α β - 1) ξ + mu ξ (vl α β - 1))) k l ∈ K ^ 2 ∧
    ((rel α β).1 - 1 - mu (vl α β - 1) (vl α β - 1)) k l ∈ K ^ 3) ∧
  (rel α β = 1 → (∀ ξ, RelationDerivative α β ξ = 0 ↔ ∀ α' β' : Fin g → GL n (DualNumber A), (∀ i, (Sum.elim α' β' i).1 = du (vl α β) ξ i) → rel α' β' = 1) ∧
    (IsField A → (∀ Z, (∀ i, Z * vl α β i = vl α β i * Z) → ∃ s, Z = scalar n s) → ∀ W : Matrix n n A, W.trace = 0 → ∃ ξ, RelationDerivative α β ξ = W))
def IsGeneratorCorrectionData {A n : Type} [CommRing A] [Fintype n] [DecidableEq n] {g : ℕ} (α β : Fin g → GL n A) (K : Ideal A) (J : A) (o : n) (ξ : n × n → Fin g ⊕ Fin g → Matrix n n A) : Prop :=
  J ∈ nonZeroDivisors A ∧ ∀ x ≠ (o, o), ∃ S, RelationDerivative α β (ξ x) = J • S ∧ ∀ y ≠ (o, o), (S - single x.1 x.2 (1 : A)) y.1 y.2 ∈ K
def RelationHenselLemma : Prop := (ForAllSurfaceMatrixTuples fun A n _ _ _ _ α β => ∀ K J o ξ α' β' (W : n × n → A), IsGeneratorCorrectionData α β K J o ξ → K ≤ Ideal.jacobson ⊥ → rel α β = 1 → rel α' β' = 1 → W (o, o) = 0 → (∀ x, W x ∈ K) →
    vl α' β' = vl α β + J • ∑ x, W x • ξ x → W = 0) ∧
  ∀ (O σ n : Type) [CommRing O] [Finite σ] [Fintype n] [DecidableEq n] (g : ℕ) (α β : Fin g → GL n (MvPowerSeries σ O)) J o ξ (c : Matrix n n (MvPowerSeries σ O)),
    IsGeneratorCorrectionData α β (RingHom.ker MvPowerSeries.constantCoeff) J o ξ → (rel α β).1 = 1 + J ^ 2 • c → (∀ k l, c k l 0 = 0) →
    ∃ (W : n × n → MvPowerSeries σ O) (α' β' : _), W (o, o) = 0 ∧ (∀ x, W x 0 = 0) ∧ rel α' β' = 1 ∧ vl α' β' = vl α β + J • ∑ x, W x • ξ x
end ProPGrothendieck.SurfaceGroupOuterActions.B
