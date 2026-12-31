import GaussianModel.FormsAsCovers.NearClass.Matrices.Module
import GaussianModel.FormsAsCovers.NearClass.Matrices.DirectSums
import GaussianModel.AllRanks.Variety.FreePolytopes

noncomputable section
namespace FormsAsCovers.Near.Cells
open GaussianFoundations.Laurent QuaternionForms Filter Topology Grand Grand.Variety
open GaussianFoundations.TestsBoundedBy (even odd)

variable {K F R G E : Type} [OpField K] [OpField F] [OpField R] [Consts K F] [AddCommGroup G] [PartialOrder G] [AddCommGroup E] [Module ℚ E] {d : ℕ}
  (C : Cells K F G) (X : Variety K E d) (φ : F →ₒ X.F) (deg : G → Val E → ℝ)

def IsTailTerm : Prop := ∀ ⦃w⦄, 0 ≤ w → w ≤ C.top → ∀ U ∈ X.sections (deg w), ∀ᶠ i in C.thin, ∀ ⦃n : ℕ⦄ (a : Fin n → K), n * ‖C.p i‖ ≤ 1 →
  (Set.range fun l => φ (emb K F (a l) * C.pad i w)) ∈ U

variable [IsOrderedAddMonoid G] {C X φ deg} {j : K →ₒ R} {O T : Set GaussianFoundations.Site} {σ : F →+* R} {ρ : X.Lim →+* R} {M : G → ℝ → R}

end FormsAsCovers.Near.Cells
