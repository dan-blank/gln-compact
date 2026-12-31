import ArtinConjecture.AllFields.PatchedComplexes.MovedPoints.Stalk
import ArtinConjecture.AllFields.PatchedComplexes.InitialPoints.Fibre
import ArtinConjecture.AllFields.PatchedComplexes.MovedPoints.RankStep
import ArtinConjecture.AllFields.Lifts.Deformations.Defs
import ArtinConjecture.AllFields.BaseChange.IntersectionLength.RegularIwasawaAlgebra
import ArtinConjecture.AllFields.Lifts.IwasawaQuotients.TangentVectors
import ArtinConjecture.AllFields.PatchedComplexes.Units.Basis
import ArtinConjecture.AllFields.Lifts.TamePrimeDefs
import ArtinConjecture.AllFields.RigidSpaces.Stalk
import ArtinConjecture.AllFields.RigidSpaces.RegularLocalRings
noncomputable section
namespace ArtinAllFields.GaloisLifts.DirectSummands.SmoothStalks
open ArtinSoluble ArtinSoluble.CA IsLocalRing Function
variable {p : ℕ} [hp : Fact p.Prime] {A R D D' k : Type} [CommRing A] [CommRing R] [CommRing D] [CommRing D'] [Field k] {r : R →+* k} {s : Set R} {I : Ideal R}

local instance completeNoetherianLocal_powerSeries (σ A : Type) [Finite σ] [CommRing A] [IsCNL A] : IsCNL (MvPowerSeries σ A) := {}

variable [IsCNL R]

theorem exists_series [IsCNL A] (c : A →+* R) (su : Surjective (r.comp c)) : ∃ (m : ℕ) (q : MvPowerSeries (Fin m) A →+* R), Surjective q ∧ (∀ a, q (.C a) = c a) ∧
    r.comp q = (r.comp c).comp MvPowerSeries.constantCoeff := by
  obtain ⟨m, y, e⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (IsNoetherian.noetherian (maximalIdeal R))
  obtain ⟨q, a, b, -, c⟩ := ArtinAllFields.Stalk.exists_surjective c r su y (fun i => (ker_eq_maximalIdeal r (Surjective.of_comp su)).ge (e.le (Ideal.subset_span ⟨i, rfl⟩))) (e.ge.trans le_sup_right)
  exact ⟨m, q, a, b, c⟩

variable [CharP k p] [IsAlgClosed k]

end ArtinAllFields.GaloisLifts.DirectSummands.SmoothStalks
