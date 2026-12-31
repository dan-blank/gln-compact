import ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.MultiplicativeGroup.Generator
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Families.Defs
namespace ArtinSoluble.C.Rec
variable {p : ℕ} [Fact p.Prime] {K : Type} [NormedField K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
  {ι κ Y : Type} [Fintype ι] [Fintype κ] {G : Cover p K ι} {w : AddChar G.X ℂ_[p]} {c : Emb p K → ℂ_[p]}

namespace Cover.IsMult

theorem size_smul (h : G.IsMult w c) : ∃ B, ∀ (a : K) x, G.size (a • x) ≤ B * ‖a‖ * G.size x :=
  MultiplicativeGroup.size_smul h

theorem isBase (h : G.IsMult w c) {I : ι → Emb p K} (hI : Function.Injective I) {v : G.X} (h0 : v ≠ 0)
    (hv : ∀ τ, G.q τ v = 0) : G.IsBase I v :=
  MultiplicativeGroup.isBase h hI h0 hv

theorem exists_psi (h : G.IsMult w c) (z : P.Roots p) : ∃ v : G.X, v ≠ 0 ∧ (∀ τ, G.q τ v = 0) ∧ ∀ a : K, w (a • v) = psi z a :=
  MultiplicativeGroup.exists_psi h z

theorem exists_gen [DecidableEq ι] (h : G.IsMult w c) {z : P.Roots p} (U : Unif p K) {I : ι → Emb p K} {v : G.X}
    (hb : G.IsBase I v) (hv : ∀ a : K, w (a • v) = psi z a) {𝒢 : Type} [CommGroup 𝒢] [TopologicalSpace 𝒢] [IsFiniteZpModule p 𝒢]
    (art : Kˣ →ₜ* 𝒢) :
    ∃ (gen : Char p 𝒢 → M p ι) (C : ℂ_[p]), IsFam (CompletedUnramifiedIntegers p K) gen ∧ C ∈ CompletedUnramifiedField p K ∧ ‖C‖ * rootDisc p K = 1 ∧
      ∀ χ k, HasIntegerWeights (χ.on art) k → (∀ τ, 1 ≤ k τ) →
        gen χ - (C * gammaStar z U (χ.on art) k * ∏ τ, (c τ)⁻¹ ^ k τ) • G.frac I v (onUnits (smooth (χ.on art) k)) k ∈
          G.cob U (χ.on art U.π) :=
  MultiplicativeGroup.Data.exists_gen ⟨G, w, c, z, U, I, v, h, hb, hv⟩ art

end Cover.IsMult
end ArtinSoluble.C.Rec
