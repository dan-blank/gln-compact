import ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.LubinTateCovers.Defs
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.LubinTateCovers.FieldPlace
noncomputable section
namespace ArtinSoluble.C.Zeta.Flip.LubinTateCoverComparison
open Rec Filter Topology Function
set_option linter.unusedSectionVars false
variable {p f : ℕ} [Fact p.Prime] {K₀ κ : Type} [NormedField K₀] [NormedAlgebra ℚ_[p] K₀] [FiniteDimensional ℚ_[p] K₀]
  [Field κ] [Fintype κ] [CharP κ p] {C₀ : Type} [NormedField C₀] [NormedAlgebra (PadicAlgCl p) C₀] {B : P.Boundary p C₀} {d : Type} [Fintype d] [DecidableEq d]
open Z.K
variable {k : Type} [Field k] [NumberField k] {X : CMTypeData k p} (T : FlipDat X B f)

structure Comps (U : Unr p f K₀) where
  j : Bool → Af k →+* K₀
  e_j : ∀ u r x, U.e r (j u x) = padicEmb X.ι (T.τ u r) x
  e_k : ∀ u r (x : k), U.e r (j u (algebraMap k _ x)) = X.ι (T.τ u r x)
  dense : DenseRange fun (x : k) u => j u (algebraMap k _ x)
  idem : ∀ u, j u (idem X.conn) = (if u then 1 else 0) ∧ j u (idem X.connᶜ) = if u then 0 else 1
  box : ∀ cs {n : Type} (x y : n → Af k) (m : ℕ), m ≠ 0 →
    (y ∈ box (T.cm cs 0).mixed x (m : k) ↔ ∀ i u, ‖j u (y i) - j u (x i)‖ ≤ ‖(m : K₀)‖)
  mixed : ∀ cs σ, (∃ w ∈ (T.cm cs 0).mixed, Induces X.ι σ w) ↔ ∃ u r, T.τ u r = σ
  extend : ∀ (K : Type) [NormedField K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K] (i : k →+* K) (τ : Emb p K) u r,
    (∀ x, τ (i x) = X.ι (T.τ u r x)) → ∃ φ : K₀ →ₐ[ℚ_[p]] K, ∀ x, φ (j u (algebraMap k _ x)) = i x

end ArtinSoluble.C.Zeta.Flip.LubinTateCoverComparison
