import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.Specialisation.Datum

noncomputable section

namespace PadicSections
namespace G
namespace ReductionCompatibility₂

open SpecialisationDatum GenusZeroSpecialisation HR

variable {K : Type} [Field K] {l n : ℕ} {a : Fin n → Option (HE.Cl K)} {u : ValuationSubring (HE.Cl K)}

theorem t_mem (D : Dat l a u) : tM l a ∈ D.w := by
  have h := (D.gauss Polynomial.X).2 (fun m => by
    rw [Polynomial.coeff_X]; split_ifs
    · exact u.one_mem
    · exact u.zero_mem)
  rw [RatFunc.algebraMap_X] at h
  have h2 : (RatFunc.X : RatFunc (HE.Cl K)) ∈ D.w.comap (algebraMap (RatFunc (HE.Cl K)) (MarkedLineTower l a)) := by
    rw [D.wOver]; exact h
  exact h2

theorem c_mem (D : Dat l a u) (c : HE.Cl K) (hc : c ∈ u) : cM l a c ∈ D.w := by
  have h := (D.gauss (Polynomial.C c)).2 (fun m => by
    rw [Polynomial.coeff_C]; split_ifs
    · exact hc
    · exact u.zero_mem)
  rw [RatFunc.algebraMap_C] at h
  have h2 : algebraMap (HE.Cl K) (RatFunc (HE.Cl K)) c ∈ D.w.comap (algebraMap (RatFunc (HE.Cl K)) (MarkedLineTower l a)) := by
    rw [D.wOver]; exact h
  exact h2

end ReductionCompatibility₂

open SpecialisationDatum GenusZeroSpecialisation HR ReductionCompatibility₂

end G
end PadicSections
