import ArtinConjecture.SolubleLayers.FittingIdeals.Complexes.CohenMacaulayCoefficients
import ArtinConjecture.SolubleLayers.FittingIdeals.CechComplexes.ThreeSystems
import ArtinConjecture.SolubleLayers.FittingIdeals.Comparison.StageComparison
import ArtinConjecture.SolubleLayers.FittingIdeals.StrictSystems

namespace ArtinSoluble.R
open IsLocalRing

variable {p : ℕ} [Fact p.Prime] {D : Setting p} {X : Slice D} [X.Principal] (C : X.LagrangianModules) (K : D.Cover X.toSliceRing 5)
  (ℭ : Type) [CommRing ℭ] [Algebra (Iwasawa X.Λ D.Γ) ℭ] [CA.IsBigCM (Iwasawa X.Λ D.Γ) ℭ]

theorem Setting.frame_isNormalPGroupFrame (D : Setting p) [D.Strict] (n : ℕ) (lam : ℤ_[p]ˣ) : (D.frame n lam).Ok p where
  normal L := (inferInstance : L.L.sub.Normal)
  finite L := @Subgroup.finiteIndex_of_finite_quotient _ _ L.L.sub (inferInstance : Finite L.L.Gal)
  le h := h.le
  pgroup {B L} _ := QuotientGroup.forall_mk.2 fun g => L.L.exists_pow_toGal_eq_one.imp fun k h =>
    (QuotientGroup.eq_one_iff (g ^ p ^ k)).2 (L.L.toGal_eq_one.1 ((map_pow _ _ _).trans (h g.1 (B.L.le_Kω g.2))))

end ArtinSoluble.R
