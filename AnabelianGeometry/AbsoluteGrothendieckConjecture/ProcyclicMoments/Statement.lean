import AnabelianGeometry.AbsoluteGrothendieckConjecture.TraceDistribution.Statement

namespace AbsoluteGrothendieck.ScaledProcyclicMoments
open Polynomial AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def InPadicInt (y : ℂ_[p]) : Prop := ∃ z : ℤ_[p], y = algebraMap ℚ_[p] ℂ_[p] (z : ℚ_[p])

def HasPadicIntFourier {ι : Type} (μ : Dist p (Lat p ι)) : Prop :=
  ∀ ψ : LocallyConstant (Lat p ι) ℂ_[p], ψ 0 = 1 → (∀ x y, ψ (x + y) = ψ x * ψ y) → InPadicInt p (μ ψ)

def OrdOn {ι : Type} (μ : Dist p (Lat p ι)) (S : Set (Lat p ι)) (i : ℕ) : Prop :=
  ∃ (C : ℝ) (n₁ : ℕ), ∀ n ≥ n₁, ∀ a ∈ S, ∀ f, IsInd p f (cell p n a) → ‖μ f‖ ≤ C * (p : ℝ) ^ (i * n)

def FormCongruentOneSet {ι : Type} (s : Lat p ι →ₗ[ℤ_[p]] ℤ_[p]) (k : ℕ) : Set (Lat p ι) :=
  {y | ‖s y - 1‖ ≤ (p : ℝ) ^ (-(k : ℤ))}

def LatticePassData {ι : Type} (μ : Dist p (Lat p ι)) (Ψ : Module.End ℤ_[p] (Lat p ι))
    (s s'' : Lat p ι →ₗ[ℤ_[p]] ℤ_[p]) (k C₀ : ℕ) : Prop :=
  HasPadicIntFourier p μ ∧ (∀ x i, ‖Ψ x i - x i‖ < 1) ∧ Inv p μ Ψ ∧ 2 ≤ C₀ ∧ C₀ < k ∧
  (∃ e₁ e₂, s e₁ = 1 ∧ s'' e₁ = 0 ∧ s e₂ = 0 ∧ s'' e₂ = 1) ∧
  ∀ x ∈ FormCongruentOneSet p s k, ∀ t : ℕ,
    ‖s ((Ψ ^ t) x) - s x‖ ≤ ‖(t : ℤ_[p])‖ * (p : ℝ) ^ (-((k : ℤ) + 1)) ∧
    ‖s'' ((Ψ ^ t) x) - s'' x‖ = ‖(t : ℤ_[p])‖ * (p : ℝ) ^ (-(C₀ : ℤ))

section Group
variable {F : Type} [Group F] [TopologicalSpace F]

def Chart (V : Subgroup F) (h : ℕ) (π : Fin h → F → ℤ_[p]) : Prop :=
  (∀ i, IsHom p V (π i)) ∧ (∀ a : Fin h → ℤ_[p], ∃ x ∈ V, ∀ i, π i x = a i) ∧
    ∀ lam, IsHom p V lam → ∃ c : Fin h → ℤ_[p], ∀ x ∈ V, lam x = ∑ i, c i * π i x

def Heis (V : Subgroup F) : Prop :=
  ∃ (h : ℕ) (π : Fin h → F → ℤ_[p]) (Ω : Matrix (Fin h) (Fin h) ℤ_[p]), Chart p V h π ∧
    (Ω = 0 ∨ (3 ≤ h ∧ Ω.transpose = -Ω ∧ IsUnit Ω.det)) ∧
    ∀ c c' : Fin h → ℤ_[p], c ⬝ᵥ Ω.mulVec c' = 0 → ∀ k : ℕ, ∃ T : F → ZMod (p ^ k),
      IsLocallyConstant (fun x : V => T x) ∧ ∀ x ∈ V, ∀ y ∈ V, T (x * y) = T x + T y +
        PadicInt.toZModPow k ((∑ i, c i * π i x) * ∑ i, c' i * π i y)

def HasCosetGrowthOrder (Q : Dist p F) (j : ℕ) (V : Subgroup F) : Prop :=
  ∃ c : ℕ, ∀ (n : ℕ), ∀ d ∈ V, ∀ f, IsInd p f {x | d⁻¹ * x ∈ NN p n V} →
    ‖(V.index : ℂ_[p]) * Q f‖ ≤ (p : ℝ) ^ (j * n + c)

def IsChr (V : Subgroup F) (ψ : LocallyConstant F ℂ_[p]) : Prop :=
  (∀ x ∉ V, ψ x = 0) ∧ ψ 1 = 1 ∧ ∀ x ∈ V, ∀ y ∈ V, ψ (x * y) = ψ x * ψ y

def HasIntegralCharacterTransform (Q : Dist p F) (V : Subgroup F) : Prop :=
  ∀ ψ, IsChr p V ψ → InPadicInt p ((V.index : ℂ_[p]) * Q ψ)

def IsCharacterEquivariant (φ : MulAut F) (χ : ℤ_[p]) (Q : Dist p F) (V : Subgroup F) : Prop :=
  ∀ (i n b : ℕ) (ψ ψ' : LocallyConstant F ℂ_[p]), Keeps (φ ^ p ^ i : MulAut F) V → IsChr p V ψ →
    (∀ x ∈ V, ψ x ^ p ^ n = 1) → 1 ≤ b → ‖(b : ℤ_[p]) - χ ^ p ^ i‖ ≤ (p : ℝ) ^ (-(n : ℤ)) →
    (∀ x, ψ' x = ψ ((φ ^ p ^ i : MulAut F) x)) → Q ψ' = Q (ψ ^ b)

end Group

end
end AbsoluteGrothendieck.ScaledProcyclicMoments
