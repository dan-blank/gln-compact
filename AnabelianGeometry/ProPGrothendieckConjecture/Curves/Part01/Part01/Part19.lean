import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Statements.Part01
import AnabelianGeometry.ProPGrothendieckConjecture.OrbifoldSurfaceGroups.StatementsCurveGroup
import AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.SurfaceGroups.UnitriangularGroup
import AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Assembly.FiniteOrderExponent
import AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.SurfaceGroups.UnitriangularMatrices
import AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Curves.SystemsOfRoots
import AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Assembly.AddedCuspUniqueness
import AnabelianGeometry.ProPGrothendieckConjecture.OrbifoldSurfaceGroups.StatementsOrderKernel

noncomputable section
namespace ProPGrothendieck.CurveTowers.A.P
open Multiplicative ProPGrothendieck.CuspidalExtension ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.OrbifoldSurfaceGroup
theorem transfer_eq_prod_of_section {G A : Type} [Group G] [CommGroup A] {H : Subgroup G} [H.FiniteIndex] [Fintype (G ⧸ H)] (φ : H →* A) (r : G ⧸ H → G) (hr : ∀ q, (r q : G ⧸ H) = q) (g : G) (m : ∀ q, (r q)⁻¹ * (g * r (g⁻¹ • q)) ∈ H) :
    φ.transfer g = ∏ q, φ ⟨_, m q⟩ := by
  rw [φ.transfer_def ⟨_, Subgroup.isComplement_range_left hr⟩, Subgroup.leftTransversals.diff]
  refine Finset.prod_congr (by congr!) fun q _ => congrArg φ (Subtype.ext ?_)
  simp only [Subgroup.smul_apply_eq_smul_apply_inv_smul, Subgroup.IsComplement.leftQuotientEquiv_apply hr, smul_eq_mul]
variable {p : ℕ} [hp : Fact p.Prime] {g n : ℕ} {P D : Type} [Group P] [TopologicalSpace P]
variable [Pf P]
variable [Group D] [TopologicalSpace D] [Pf D]
end ProPGrothendieck.CurveTowers.A.P
