import AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part04
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part13.Part35

noncomputable section
namespace ProPGrothendieck.CurveTowers.W
open Filter IntermediateField ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G Multiplicative ProPGrothendieck.CurveTowers.T Topology
open ProPGrothendieck.CurveTowers.A.P (Su DistinguishedElements IsModelSubfield)
open ProPGrothendieck.CurveTowers.A.H (HasOrderAt₂ PlaceCondition PlacesInDistinctOrbits)
open ProPGrothendieck.CurveTowers.T.K (ClassKillsSubgroup EveryKillingClassIsNorm KillingClassForms)
open AbsoluteGrothendieck.L0 (Qb)
open scoped Pointwise
structure ValuationRadiusFamily {p : ℕ} [Fact p.Prime] {Y : Su p} (T : BranchedGaloisCover (Qb p) Y.Q) (v : AbsoluteValue T.KK ℝ) (D : Derivation (Qb p) T.KK T.KK) (ζ : ℕ → Qb p) {γ r : ℕ} (S : CuspidalExtension.ProPSurfaceGroup p γ (r + 1) Y.Q)
    (U : OpenNormalSubgroup Y.Q) (a : ℕ) (c : ℝ) (Xa : ℝ → Set T.KK) : Prop where
  m3 : ∀ m m' η η' R R', ∀ b ≤ a, HasLogFormClassOfLayer T v D ζ S U.toOpenSubgroup m R → HasLogFormClassOfLayer T v D ζ S U.toOpenSubgroup m' R' → HasLogFormClassOfLayer T v D ζ S U.toOpenSubgroup η ⊥ → HasLogFormClassOfLayer T v D ζ S U.toOpenSubgroup η' ⊥ →
    (∀ i q, (R' i q → i = 0) ∧ ¬ R 0 q) → b = 0 ∨ R ≠ ⊥ → (m' = η ∨ R' ≠ ⊥ → ∃ ξ ∈ Xa 1, v (ξ ^ p ^ (b + 1) - m ^ ((p ^ b - 1) * p) * m' ^ (p - 1) * η) < 1) ∧
      ∀ k ≥ 2, ∃ ξ, (ζ k - 1) • ξ ∈ Xa ‖ζ k - 1‖ ∧ v (ξ ^ p ^ (b + k) - m ^ ((p ^ b - 1) * p ^ k) * η ^ (p ^ k - 3) * (η * D η' - η' * D η)) < 1
  gp : ∀ (n : ℕ) (ξ : Fin (p ^ n) → T.KK) (ρ : Fin (p ^ n) → ℝ) (ρ' : ℝ), 0 < ρ' → ρ' ^ p ^ n = ∏ i, ρ i → (∀ i, c⁻¹ ≤ ρ i ∧ ρ i ≤ c ∧ ξ i ∈ Xa (ρ i)) → ∃ μ ∈ Xa ρ', v (μ ^ p ^ n - ∏ i, ξ i) < ∏ i, ρ i
  zr : ∀ ρ > 0, 0 ∈ Xa ρ
  sb : ∀ ρ > 0, ∀ ξ ∈ Xa ρ, ∀ ξ' ∈ Xa ρ, ξ - ξ' ∈ Xa ρ
variable {p : ℕ} [hp : Fact p.Prime] {Y : Su p} {T : BranchedGaloisCover (Qb p) Y.Q} {v : AbsoluteValue T.KK ℝ} {D : Derivation (Qb p) T.KK T.KK} {x : T.KK} {ζ : ℕ → Qb p} {γ r : ℕ} {S : CuspidalExtension.ProPSurfaceGroup p γ (r + 1) Y.Q}
  {V : Fin (r + 1) → ValuationSubring T.KK} {R : CurveTowers.S.CharPTower p} {ρ : Y.Q →* R.F} {C : Fin (r + 1) → ValuationSubring R.E} {G : Subring (T.KK × R.E)} (F : ResidueMapGraph T v D x ζ S V R ρ C G)
  {U : OpenNormalSubgroup Y.Q} {U' : Subgroup R.F} (hU : U.toSubgroup = U'.comap ρ) {a : ℕ} {c : ℝ} {Xa : ℝ → Set T.KK} (E : ValuationRadiusFamily T v D ζ S U a c Xa)
include F
include hU
include E
omit hU E
end ProPGrothendieck.CurveTowers.W
