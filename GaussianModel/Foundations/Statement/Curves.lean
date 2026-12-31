import GaussianModel.Foundations.Defs.GeneralCode
import GaussianModel.Foundations.MovingDivisors.Defs
import GaussianModel.Foundations.RiemannRoch.Statement
import GaussianModel.Foundations.Classes.PartialEmbeddings
import GaussianModel.Foundations.Graphs.Boxes.Profile

namespace GaussianFoundations.Statement
open Lin.Sub Sheaf RiemannRochFamily Topology
variable {Z : Flow} {L : Lin} [World L] [Sheaves L] {C : Constants L} {A : Z → L.Sub Unit}

structure RiemannRochSectionProperties (σ : Sections C A) : Prop where
  tens {ι κ : Type} [Finite ι] [Finite κ] (k) {F : L.Sheaf ι} {X : L.Sub κ} : σ.Dom F → C X → On σ.sitesᶜ X →
    σ.Γ k (F.tens (sheaf X)) = ((σ.Γ k F).tens X).reindex (.prodAssoc ..)
  generation {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {k : ℕ} {w w' : ℝ} {F : L.Sheaf ι} : σ.Dom F → 0 ≤ w → w ≤ w' → w' ≤ k →
    exc ((σ.Γ k F ⊓ (σ.T k w').left ι).map (f.right (Fin k))) ((σ.T k w).left κ) ≤ (w' - w) * rk ((sat F).map f)
  exact {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {k : ℕ} {w : ℝ} {F : L.Sheaf ι} : σ.Dom F → 0 ≤ w → w ≤ k →
    exc (σ.Γ k (F.map f) ⊓ (σ.T k w).left κ) ((σ.Γ k F ⊓ (σ.T k w).left ι).map (f.right (Fin k))) ≤ H1 ⊥ (F ⊓ ker f) w

structure HasGraphs (π : Primes Z) (σ : Sections C A) (K : ∀ k : ℕ, (Z → ℝ) → L.Sub (Fin k)) : Prop where
  algebraic {ψ} (k) : IsProfile ψ → C.algebraic A (K k ψ) ∧ On σ.sites (K k ψ)
  comap_widen {ψ j k} (h : j ≤ k) : IsProfile ψ → (K k ψ).comap (.widen h) = K j ψ
  rk_eq {ψ} {k : ℕ} {w : ℝ} : IsProfile ψ → 0 ≤ w → w ≤ k → rk (K k ψ ⊓ σ.T k w) = max (w - ∫ z, ψ z) 0
  sup {ψ ψ'} (k) : IsProfile ψ → IsProfile ψ' → K k (ψ ⊔ ψ') = K k ψ ⊓ K k ψ'
  translate (u : Z) : ∃ tr : PartialRankEmbedding (C.algebraic A) L, (∀ {ι : Type} [Finite ι] (X : L.Sub ι), C X → tr X = X) ∧
    (∀ g z, tr (perm g (A z)) = perm g (A (z * u))) ∧ ∀ k ψ, IsProfile ψ → tr (K k ψ) = K k fun z => ψ (z * u⁻¹)
  bumps : ∀ V ∈ 𝓝 (1 : Z), ∃ ψ, IsProfile ψ ∧ Continuous ψ ∧ tsupport ψ ⊆ V ∧ 0 < ∫ z, ψ z ∧ ∫ z, Z.exp z * ψ z = ∫ z, ψ z ∧
    (∃ c, ∀ h > 0, ∀ (u : Z) (k : ℕ), ∀ w ∈ Set.Icc (0 : ℝ) k, let Y := K k (fun z => h * ψ (z * u⁻¹)) ⊓ σ.T k w
      Bdl Y ∧ ht Y ≤ h * Z.exp u * ((∫ z, ψ z) * w + c * h)) ∧ π.Weil ψ

open MeasureTheory Places Filter

end GaussianFoundations.Statement
