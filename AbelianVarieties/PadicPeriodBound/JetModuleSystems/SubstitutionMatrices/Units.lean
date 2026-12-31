import AbelianVarieties.PadicPeriodBound.JetModuleSystems.SubstitutionMatrices.WeightPreserving

open Filter Topology Matrix Fintype NumberField Metric
open scoped NNReal Kronecker
noncomputable section
namespace JetModuleSystems.S
open AbcFoundations HCone HeightLimitLattices PeriodBoundConeSystems Classical MumfordTateTateForms.AH
open JetTheory (NameSampleSpace Ren coord iv nm FZ)
open MumfordTateTateForms.V (UniversalCover₂)
open MumfordTateTateForms.N (mx)
open PeriodBoundJetGap (Fld)
variable {m n k l : ℕ} {Δ : Fam m n k} {A : Arith} {T : Δ.Tower l} {x : UniversalCover₂ Δ.x}
open MumfordTateTateForms.AW MvPolynomial
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
section
variable {R S σ : Type} [CommRing R] [CommRing S] [Fintype σ] {q w ν : ℕ}
variable [hq : Fact q.Prime]
omit hq in
theorem aff_fil (g : ℕ → Matrix σ σ R) (a : ℕ → σ → R) {d : ℕ → AddSubgroup R} (δ : ℕ) (hd : Fil d)
    (h : ∀ r < w, ∀ y, a r y ∈ d (δ * q ^ r) ∧ ∀ z, g r y z ∈ d (δ * q ^ r)) (e e') : (aff w g a (monomial e 1)).coeff e' ∈ d (δ * Finsupp.weight (wt q w) e) := by
  rw [aff, aeval_monomial, map_one, one_mul]
  exact Fil.mono (isFiltration_coeffFiltrationSubgroup _ hd) _ (wt q w) δ (fun y => add_mem (sum_mem fun z _ => by
    rw [X, C_mul_monomial, mul_one]; exact monomial_mem_coeffFiltrationSubgroup ((h _ y.2.2 _).2 _) _) (monomial_mem_coeffFiltrationSubgroup (h _ y.2.2 _).1 0)) e e'
end

end JetModuleSystems.S
