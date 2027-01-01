import ArtinConjecture.GaloisFields.Statements.Deformations.IntermediateStatements
set_option autoImplicit false
open scoped Matrix Classical
open DworkFamily.St ArtinGalois.Data ArtinGalois.Loc ArtinGalois.BMid
noncomputable section
namespace ArtinGalois.AutomorphyLiftingGlobalData
def lam {n : ℕ} (i : ℕ) {R : Type} [CommRing R] (A : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin (Fintype.card {I : Finset (Fin n) // I.card = i})) (Fin (Fintype.card {I : Finset (Fin n) // I.card = i})) R :=
  (exteriorPowerMatrix₂ i A).submatrix (Fintype.equivFin _).symm (Fintype.equivFin _).symm
def ExteriorTwistWeilDeligne : Prop := ∀ (p b κ i : ℕ) [Fact p.Prime] (H : Subgroup (Γ p)) (U : LocalGaloisMatrixFunction p (2 * b + 1)), 0 < κ → 0 < i → i < 2 * b + 1 →
  IsCrystallineRep H U → (∀ γ, HasHodgeTateWeightMultiset H U γ (stepWeights b κ)) → IsCrystallineRep H (TwistedExteriorPower κ i U) ∧
  (∀ γ, ∃ M, HasHodgeTateWeightMultiset H (TwistedExteriorPower κ i U) γ M ∧ (∀ m ∈ M, m ≤ 0) ∧ M.count 0 = 1) ∧ UnrQuot H (TwistedExteriorPower κ i U) ≤ 1 ∧
  ∀ r, PadicHodge.IsWeilDeligneRepOf H U r 0 → ∃ r', PadicHodge.IsWeilDeligneRepOf H (TwistedExteriorPower κ i U) r' 0 ∧ ∀ γ ∈ H, ∀ f, PadicHodge.Deg γ 0 f →
    r' γ = ((p : PadicAlgClosure p) ^ (f * (κ * i * (2 * b + 1 - i) / 2)))⁻¹ • lam i (r γ)
def SlopesUniq : Prop := ∀ (p n : ℕ) [Fact p.Prime] (H : Subgroup (Γ p)) (U : LocalGaloisMatrixFunction p n),
  (∀ r N r' N', PadicHodge.IsWeilDeligneRepOf H U r N → PadicHodge.IsWeilDeligneRepOf H U r' N' → ∀ γ ∈ H, ∀ a b, PadicHodge.Deg γ a b → (r γ).charpoly = (r' γ).charpoly) ∧
  (∀ r N, PadicHodge.IsWeilDeligneRepOf H U r N → ∃ s, Slopes H U s) ∧ (∀ s s', Slopes H U s → Slopes H U s' → s = s') ∧
  ∀ (U' : LocalGaloisMatrixFunction p n) (X : GL (Fin n) (PadicAlgClosure p)) s, (∀ g ∈ H, U' g = X * U g * X⁻¹) → Slopes H U s → Slopes H U' s
def PotCrystallineHasWeilDeligne : Prop := ∀ (p n : ℕ) [Fact p.Prime] (H H' : Subgroup (Γ p)) (U : LocalGaloisMatrixFunction p n), IsContinuousRepOnOpenSubgroup H U → H' ≤ H → IsCrystallineRep H' U →
  ∃ r, PadicHodge.IsWeilDeligneRepOf H U r 0
def BreakUnitOfSlopesUnique : Prop := LemmaB1_4 → SlopesUniq → ExteriorTwistWeilDeligne → BreakUnit
end ArtinGalois.AutomorphyLiftingGlobalData
