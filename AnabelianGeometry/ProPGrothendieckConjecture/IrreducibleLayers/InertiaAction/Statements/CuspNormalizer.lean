import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.InertiaAction.Statements.AdmissibleFunctions

noncomputable section
namespace ProPGrothendieck.IR.J2
open Filter Topology Matrix Multiplicative Module
open ProPGrothendieck.MarkedExtensions₂ (HyperbolicMarkedExtension Up)
open ProPGrothendieck.CuspidalExtension (KernelConj)
open ProPGrothendieck.MeasureValuedCocycles (Pf)
open ProPGrothendieck.SurfaceGroupOuterActions (bc)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
section
variable {C G W W' : Type} [Field C] [Group G] [AddCommGroup W] [Module C W] [AddCommGroup W'] [Module C W']
def hm (ρ : G → End C W) (ρ' : G → End C W') (y : G) : End C (W →ₗ[C] W') := LinearMap.llcomp C W W' W' (ρ' y) ∘ₗ LinearMap.lcomp C W' (ρ y⁻¹)
def hz (z : (End C W)ˣ) (z' : (End C W')ˣ) : (End C (W →ₗ[C] W'))ˣ := LinearMap.GeneralLinearGroup.ofLinearEquiv ((LinearMap.GeneralLinearGroup.toLinearEquiv z).arrowCongr (LinearMap.GeneralLinearGroup.toLinearEquiv z'))
def ex (c : G → W) : (G →₀ C) →ₗ[C] W := Finsupp.linearCombination C c
end
section
variable {p : ℕ} [Fact p.Prime] {g n : ℕ} {X : HyperbolicMarkedExtension p g n} (ζ : (X.E → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]) (O : OpenSubgroup X.F) {W : Type} [AddCommGroup W] [Module ℂ_[p] W] (ρ : X.F → End ℂ_[p] W)
def HasNoTrivialFactor : Prop := ∀ O' ≤ O, 1 ∈ Submodule.span ℂ_[p] ((ρ · - 1) '' O')
end
def A2 (T : ∀ (p : ℕ) [Fact p.Prime] (g n : ℕ) (X : HyperbolicMarkedExtension p g n), ((X.E → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]) → OpenSubgroup X.F → ∀ (W W' : Type) [AddCommGroup W] [Module ℂ_[p] W] [AddCommGroup W'] [Module ℂ_[p] W'],
  (X.F → End ℂ_[p] W) → (X.F → End ℂ_[p] W') → Prop) : Prop := ForallFunctionalAndModule fun p _ g n X ζ O W _ _ => ∀ (W' : Type) [AddCommGroup W'] [Module ℂ_[p] W'] ρ ρ', IsAdmissibleRepresentation₂ O ρ → IsAdmissibleRepresentation₂ O ρ' → T p g n X ζ O W W' ρ ρ'
def CocycleFaithfulRestrictionLifting : Prop := A2 fun p _ _ _ _ _ O W W' _ _ _ _ ρ ρ' => (∀ ψ : W →ₗ[ℂ_[p]] W', (∀ V, ∃ O' ≤ O ⊓ V, ∀ c, IsAdmissibleCocycle O' ρ c → Bd O' ρ' (ψ ∘ c)) → ψ = 0) ∧ (∀ O' ≤ O, ∀ c, IsAdmissibleCocycle O ρ c → Bd O' ρ c → Bd O ρ c) ∧
  (∃ V, ∀ O' ≤ O ⊓ V, Nontrivial W → ∃ c : Fin 2 → _, (∀ i, IsAdmissibleCocycle O' ρ (c i)) ∧ ∀ a : Fin 2 → ℂ_[p], Bd O' ρ (∑ i, a i • c i) → a = 0) ∧
  ∀ ψ : W →ₗ[ℂ_[p]] W', (∀ y ∈ O, ψ ∘ₗ ρ y = ρ' y ∘ₗ ψ) → Function.Surjective ψ → HasNoTrivialFactor O ρ → ∀ c', IsAdmissibleCocycle O ρ' c' → ∃ c, IsAdmissibleCocycle O ρ c ∧ ∀ y ∈ O, ψ (c y) = c' y
def ConjugatingPairFirstFacts : Prop := A2 fun p _ _ _ X ζ O W W' _ _ _ _ ρ ρ' => IsAdmissibleRepresentation₂ O (hm ρ ρ') ∧ ∀ z z', IsSemisimpleConjugatingPair ζ O ρ z → (IsSemisimpleConjugatingPair ζ O ρ' z' → IsSemisimpleConjugatingPair ζ O (hm ρ ρ') (hz z z')) ∧
  (∀ c, IsAdmissibleCocycle O ρ c → (∀ c', Tr ζ O c c' → IsAdmissibleCocycle O ρ (fun y => z.inv (c' y)) ∧ (Bd O ρ c ↔ Bd O ρ fun y => z.inv (c' y))) ∧
    ∃ (s : Finset ℂ_[p]) (d : ℂ_[p] → X.F → W), (∀ y ∈ O, c y = ∑ b ∈ s, d b y) ∧ ∀ b ∈ s, b ≠ 0 ∧ IsAdmissibleCocycle O ρ (d b) ∧ Tr ζ O (d b) fun y => b • z.1 (d b y)) ∧
  (∀ O' ≤ O, IsSemisimpleConjugatingPair ζ O' ρ z ∧ (IsInnerPart ζ O' ρ z ↔ IsInnerPart ζ O ρ z)) ∧ ∀ ψ : W →ₗ[ℂ_[p]] W', (∀ y ∈ O, ψ ∘ₗ ρ y = ρ' y ∘ₗ ψ) → IsInnerPart ζ O ρ z →
    (IsInnerPart ζ O ρ' z' → ψ ∘ₗ z.1 = z'.1 ∘ₗ ψ) ∧ (Function.Bijective ψ → ψ ∘ₗ z.1 = z'.1 ∘ₗ ψ → IsInnerPart ζ O ρ' z')
abbrev ch {p : ℕ} [Fact p.Prime] {Γ : Type} (η : Γ → ℤ_[p]ˣ) (e : Γ) : ℂ_[p] := algebraMap ℚ_[p] _ (η e : ℤ_[p])
end ProPGrothendieck.IR.J2
