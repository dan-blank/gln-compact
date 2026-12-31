import AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part03
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Lemmas
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part01.Part24
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part01.Part27
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasNineteen.Part08
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasNineteen.Part11
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasNineteen.Part12
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part02.Part15
import AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteProP.CubicSteps
import AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteProP.LocalFields.FrobeniusPower
import AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.TripodGaloisAction.Reflection
import AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteProP.Families.ProperSubgroupCharacter
import AnabelianGeometry.ProPGrothendieckConjecture.Birational.SubnormalStatements
import AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaFreeGroups.LineExample
import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.CommutingPowers.WeightsPermuted

noncomputable section
namespace ProPGrothendieck.CurveTowers.W
open Filter IntermediateField ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G Multiplicative ProPGrothendieck.CurveTowers.T Topology
open ProPGrothendieck.CurveTowers.A.P (Su DistinguishedElements IsModelSubfield)
open ProPGrothendieck.CurveTowers.A.H (HasOrderAt₂ PlaceCondition PlacesInDistinctOrbits)
open ProPGrothendieck.CurveTowers.T.K (ClassKillsSubgroup EveryKillingClassIsNorm KillingClassForms)
open AbsoluteGrothendieck.L0 (Qb)
open scoped Pointwise
structure ResidueMapGraph {p : ℕ} [Fact p.Prime] {Y : Su p} (T : BranchedGaloisCover (Qb p) Y.Q) (v : AbsoluteValue T.KK ℝ) (D : Derivation (Qb p) T.KK T.KK) (x : T.KK) (ζ : ℕ → Qb p) {γ r : ℕ} (S : CuspidalExtension.ProPSurfaceGroup p γ (r + 1) Y.Q)
    (V : Fin (r + 1) → ValuationSubring T.KK) (R : CurveTowers.S.CharPTower p) (ρ : Y.Q →* R.F) (C : Fin (r + 1) → ValuationSubring R.E) (G : Subring (T.KK × R.E)) : Prop where
  ok : R.IsUnramifiedOrdinary
  gv : X.HasTwoPoleForms R C
  rc : Continuous ρ
  rs : Function.Surjective ρ
  rk : ∀ d, ρ d = 1 ↔ d ∈ DistinguishedElements T v
  le : ∀ b y, (b, y) ∈ G → v b ≤ 1 ∧ (y ≠ 0 → v b = 1 ∧ (b⁻¹, y⁻¹) ∈ G) ∧ ∀ b', (b', y) ∈ G ↔ v (b' - b) < 1
  ac : ∀ b y d, (b, y) ∈ G → (T.af d b, ρ d • y) ∈ G
  dr : ∀ b y, (b, y) ∈ G → (∀ d ∈ DistinguishedElements T v, T.af d b = b) → (D b, R.d y) ∈ G ∧ ∀ d ∈ DistinguishedElements T v, T.af d (D b) = D b
  up : ∀ y, R.IsFixedBySubgroup₆ ⊤ y → ∃ b ∈ fx (Qb p) T.af ⊤, (b, y) ∈ G
  dn : ∀ b, v b ≤ 1 → (∀ d ∈ DistinguishedElements T v, T.af d b = b) → ∃ y, (b, y) ∈ G
  ct : ∀ c : R.k, ∃ c' : Qb p, (algebraMap _ _ c', algebraMap _ _ c) ∈ G
  pt : ∀ w, IsPlaceTrivialOnConstants R.k w → ∃ W, IsSpecialFibrePoint₂ p v W ∧ (∀ b y, (b, y) ∈ G → (b ∈ W ↔ y ∈ w)) ∧ (PlaceLiesInResidueDisc (fx (Qb p) T.af ⊤) x W (V 0) ↔ ∃ q, w = ρ q • C 0)
  lo : ∀ (U : OpenNormalSubgroup Y.Q) m, DistinguishedElements T v ⊆ U → m ∈ X.LogFormsWithPolesInOrbits R (U.toSubgroup.map ρ) C ⊤ → ∃ a, (a, m) ∈ G ∧ (∀ d ∈ DistinguishedElements T v, T.af d a = a) ∧ HasLogFormClassOfLayer T v D ζ S U.toOpenSubgroup a fun i q => ¬ X.IsRegularFormAt R (ρ q • C i) m
end ProPGrothendieck.CurveTowers.W
