import AnabelianGeometry.Foundations.LFunctions.CharacterSums.Gauss

noncomputable section
namespace PadicSections
namespace G
namespace TowerRegulators

open EulerProductAndPowerSums Classical Pointwise

structure FrobeniusTraceFormulaData (R A : Type) [CommRing R] [CommRing A] [Algebra R A] where
  Q : ℕ
  y : Aˣ
  φ : A →ₐ[R] A
  ψ : A →ₗ[R] A
  k : ℕ → ℕ
  e : ∀ d, Fin (k d) → A

section
variable {R A : Type} [CommRing R] [CommRing A] [Algebra R A] (D : FrobeniusTraceFormulaData R A) (q : R)

def FrobeniusTraceFormulaData.F (d : ℕ) : Submodule R A := Submodule.span R (Set.range (D.e d)) ⊔ q • ⊤

def FrobeniusTraceFormulaData.u (r : ℕ) : A := (D.y : A) ^ (D.Q ^ r - 1) - 1

def FrobeniusTraceFormulaData.Mx (d : ℕ) (T : A → A) (M : Matrix (Fin (D.k d)) (Fin (D.k d)) R) : Prop :=
  ∀ j, ∃ a, T (D.e d j) = ∑ i, M i j • D.e d i + q • a

end

section
variable (O : Type) [CommRing O] (M : ℕ)

abbrev Lo.R : Type := AdjoinRoot (Polynomial.X ^ M : Polynomial (Polynomial O))

def Lo.ι : AdjoinRoot (Polynomial.X ^ M : Polynomial O) →+* Lo.R O M :=
  AdjoinRoot.map Polynomial.C _ _ (by simp)

def Lo.δ : Lo.R O M := AdjoinRoot.of (Polynomial.X ^ M : Polynomial (Polynomial O)) (Polynomial.X : Polynomial O)

def Lo.ε : Lo.R O M := AdjoinRoot.root _

end

def Lo (O : Type) [CommRing O] (π : O) (M m : ℕ) (P : Polynomial O)
    (Λ : PowerSeries (AdjoinRoot (Polynomial.X ^ M : Polynomial O))) : Prop :=
  ∃ κ : O, κ ≠ 0 ∧ ∃ j : ℕ, ∀ n, ∃ s₀, ∀ s ≥ s₀,
    algebraMap O (Lo.R O M) κ * Lo.δ O M ^ j * ((PowerSeries.trunc s Λ).map (Lo.ι O M)).eval (1 + Lo.ε O M * Lo.δ O M) -
      Lo.δ O M ^ j * Lo.ε O M ^ m * AdjoinRoot.of (Polynomial.X ^ M : Polynomial (Polynomial O)) P ∈
    Ideal.span {algebraMap O (Lo.R O M) π ^ n, Lo.ε O M ^ (m + 1)}

def Lw : Prop := ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (π : O) (M m m' : ℕ) P P' Λ Λ' D,
  Irreducible π → IsAdicComplete (Ideal.span {π}) O → m < M → m' < M → P ≠ 0 → P' ≠ 0 →
  Lo O π M m P Λ → Lo O π M m' P' Λ' → Rst (algebraMap O _ π) Λ → Rst (algebraMap O _ π) D → Λ' = Λ * D →
  ∃ κ : O, κ ≠ 0 ∧ P ∣ Polynomial.C κ * P'

end TowerRegulators
end G
end PadicSections
