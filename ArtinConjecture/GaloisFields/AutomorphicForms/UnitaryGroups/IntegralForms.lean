import Functoriality.SmallRank.TraceFormula.UnitaryBaseChange.Statement
import Functoriality.SmallRank.AutomorphicForms.UnitaryDefinitions.AscentDescent
import Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.Defs
set_option autoImplicit false
open scoped Matrix Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (Rp GLv)
open UnitaryBaseChange
open DefiniteUnitaryGroup (FiniteAdelicUnitaryGroup₄ LocalUnitarySubgroup₂ prG Datum Frame Hyp Comp HasNonzeroFixedVector act IsUnramifiedTwist splitPlaceProjection)
open AutomorphicRepresentationsGL (Cusp)
open UnitaryTraceFormula (PrincipalCongruenceSubgroup₆)
open AutomorphyLiftingStatement (Ql conjPlace)
open LocalLiftingRing (Cf OE)
noncomputable section
namespace ArtinGalois.UnitaryFormCount
def WeylLat : Prop := ∀ (p n d : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (a : Fin n → ℤ) (ξ : GL (Fin n) ℂ →* WeilDeligneTheory.Mat d ℂ),
  DefiniteUnitaryGroup.IsHighestWeightRep a ξ → ∃ X : GL (Fin d) ℂ, ∀ (g : GL (Fin n) (Ql p)) i j,
    let m : Ql p := ι.symm ((X.val * ξ (Matrix.GeneralLinearGroup.map ι.toRingHom g) * X⁻¹.val) i j)
    (∀ E : Cf p, (∀ r s, g.val r s ∈ E) → m ∈ E) ∧
    ((∀ r s, ‖g.val r s‖ ≤ 1 ∧ ‖g⁻¹.val r s‖ ≤ 1) → ‖m‖ ≤ 1) ∧
    ∀ t : Fin n → Ql p, g.val = Matrix.diagonal t → (Antitone fun r => ‖t r‖) → ‖m‖ ≤ ∏ r, ‖t r‖ ^ a r

section abs
variable {p : ℕ} [Fact p.Prime] {E : Cf p} {Γ₁ Γ' κ : Type} [Group Γ₁] [Group Γ'] [Fintype κ]
def up (A : Matrix κ κ (OE E)) : Matrix κ κ (Ql p) := A.map fun o => (o : Ql p)
def IsIntegralForm₂ (Δ : Subgroup (Γ₁ × Γ')) (V : Subgroup Γ₁) (U' : Subgroup Γ') (τ₁ : Γ₁ → Matrix κ κ (OE E))
    (τ' : Γ' → Matrix κ κ (OE E)) (χ : Γ₁ → OE E) (f : Γ₁ × Γ' → κ → Ql p) : Prop :=
  (∀ δ ∈ Δ, ∀ x, f (δ * x) = f x) ∧ ∀ u ∈ V, ∀ u' ∈ U', ∀ x, up (τ₁ u * τ' u') *ᵥ f (x * (u, u')) = (χ u : Ql p) • f x
def IntegralOperator (J : Finset Γ') (cf : Γ' → Matrix κ κ (OE E)) (f : Γ₁ × Γ' → κ → Ql p) (x : Γ₁ × Γ') : κ → Ql p :=
  ∑ j ∈ J, up (cf j) *ᵥ f (x * (1, j))
end abs
def AbsCount : Prop := ∀ (p : ℕ) [Fact p.Prime] (E : Cf p) (Γ₁ Γ' κ I : Type) [Group Γ₁] [Group Γ'] [Fintype κ] [DecidableEq κ]
  (Δ : Subgroup (Γ₁ × Γ')) (K H K₁ : Subgroup Γ₁) (U' : Subgroup Γ') (τ₁ : Γ₁ → Matrix κ κ (OE E)) (τ' : Γ' → Matrix κ κ (OE E))
  (θ : Γ₁ → OE E) (J : I → Finset Γ') (cf : I → Γ' → Matrix κ κ (OE E)) (f₀ : Γ₁ × Γ' → κ → Ql p) (c₀ : I → OE E),
  FiniteDimensional ℚ_[p] E → K ≤ H → H ≤ K₁ → (∀ g ∈ K₁, ∀ k ∈ K, g * k * g⁻¹ ∈ K) → (∃ a, K.relIndex K₁ = p ^ a) →
  τ₁ 1 = 1 → (∀ a ∈ K₁, ∀ b ∈ K₁, τ₁ (a * b) = τ₁ a * τ₁ b) → τ' 1 = 1 → (∀ a ∈ U', ∀ b ∈ U', τ' (a * b) = τ' a * τ' b) →
  (∀ a ∈ K₁, (∀ b ∈ U', Commute (τ₁ a) (τ' b)) ∧ ∀ b j, Commute (τ₁ a) (cf b j)) →
  (∀ a ∈ H, ∀ b ∈ H, θ (a * b) = θ a * θ b) → (∀ a ∈ K, θ a = 1) →
  (∃ R : Finset (Γ₁ × Γ'), ∀ x, ∃ δ ∈ Δ, ∃ r ∈ R, ∃ u ∈ K₁.prod U', x = δ * r * u) →
  (∀ x, ∀ δ ∈ Δ, x⁻¹ * δ * x ∈ K₁.prod U' → δ = 1) →
  (∀ f, IsIntegralForm₂ Δ K U' τ₁ τ' 1 f → (∀ b, IsIntegralForm₂ Δ K U' τ₁ τ' 1 (IntegralOperator (J b) (cf b) f)) ∧
    (∀ b b', IntegralOperator (J b) (cf b) (IntegralOperator (J b') (cf b') f) = IntegralOperator (J b') (cf b') (IntegralOperator (J b) (cf b) f)) ∧
    f ∈ Submodule.span (Ql p) {f' | IsIntegralForm₂ Δ K U' τ₁ τ' 1 f' ∧ ∀ b, ∃ c : Ql p, IntegralOperator (J b) (cf b) f' = c • f'}) →
  IsIntegralForm₂ Δ K₁ U' τ₁ τ' 1 f₀ → f₀ ≠ 0 → (∀ b, IntegralOperator (J b) (cf b) f₀ = (c₀ b : Ql p) • f₀) →
  H.relIndex K₁ ≤ Module.finrank (Ql p) (Submodule.span (Ql p)
    {f | IsIntegralForm₂ Δ H U' τ₁ τ' θ f ∧ ∀ b, ∃ c : Ql p, ‖c - c₀ b‖ < 1 ∧ IntegralOperator (J b) (cf b) f = c • f})

section glob
variable {k : CharactersWithLocalConditions.Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B] [StarModule k B]
  [FiniteDimensional k B] {N : ℕ} {C : AutomorphyLiftingStatement.AdConj k} {S : Finset (Pl k)} {A : UnitaryTraceComparison.Arch N (E := k) B}
def mlt {w : Pl k} (m : ℕ) (θ : GLv (Fin N) w → ℂ) (ρ : Rp (GLv (Fin N) w)) : ℕ :=
  Module.finrank ℂ (Submodule.span ℂ {y | ∀ g ∈ PrincipalCongruenceSubgroup₆ w N m, ρ.π g y = θ g • y})
def Cst (F : Frame N B C S) (l : HighestWeightDatum A) (π : Submodule ℂ (FiniteAdelicUnitaryGroup₄ B C → l.κ → ℂ)) (σ : ∀ w : Pl k, Rp (GLv (Fin N) w)) : Prop :=
  ConstA l π ∧ (∀ w, conjPlace k w = w → HasNonzeroFixedVector t1 π (F.K ⊓ LocalUnitarySubgroup₂ B C w : Subgroup _)) ∧
    (∀ w hw, conjPlace k w ≠ w → Comp t1 π (F.ψ w hw) (σ w)) ∧ ∀ w ∈ S, LocalJacquetLanglandsComponent π w (σ w)
end glob
def ForallHyperspecialFrames (P : ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k] [IsCMField k] (B : Type) [DivisionRing B] [Algebra k B] [StarRing B]
    [StarModule k B] [FiniteDimensional k B] (N : ℕ) (C : AutomorphyLiftingStatement.AdConj k) (S : Finset (Pl k)) (A : UnitaryTraceComparison.Arch N (E := k) B),
    Frame N B C S → HighestWeightDatum A → Prop) : Prop :=
  ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k] [IsCMField k] (B : Type) [DivisionRing B] [Algebra k B] [StarRing B] [StarModule k B]
    [FiniteDimensional k B] (N : ℕ) (C : AutomorphyLiftingStatement.AdConj k) (S : Finset (Pl k)) (A : UnitaryTraceComparison.Arch N (E := k) B) (F : Frame N B C S)
    (l : HighestWeightDatum A), UnitaryLift.Unr k → Odd N → 1 < N → Datum B N C S →
    (∀ w, conjPlace k w = w → Hyp B N C w (F.K ⊓ LocalUnitarySubgroup₂ B C w)) → P k B N C S A F l
def BoundedBaseChangeMultiplicity : Prop := ForallHyperspecialFrames fun _ _ _ B _ _ _ _ _ N C S _ F l => ∃ c : ℕ, ∀ (Pi : Cusp _ (Fin N)) (r : ℕ)
  (π : Fin r → Submodule ℂ (FiniteAdelicUnitaryGroup₄ B C → l.κ → ℂ)), iSupIndep π → (∀ i, (∃ σ, Cst F l (π i) σ) ∧ IsUnitaryBaseChangeOf S l.a (π i) Pi) → r ≤ c
end ArtinGalois.UnitaryFormCount
