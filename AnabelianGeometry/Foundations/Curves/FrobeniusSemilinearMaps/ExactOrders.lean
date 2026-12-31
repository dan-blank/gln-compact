import Mathlib
import AnabelianGeometry.Foundations.ClassFieldTheory.TameDescent.TransportStatements
import AnabelianGeometry.Foundations.FundamentalGroups.PointsFromCrossedMaps.PointsStatement
import AnabelianGeometry.Foundations.Curves.WeilBound.Main
import AnabelianGeometry.Foundations.LFunctions.GeometricTower.PlaceFibres
import AnabelianGeometry.Foundations.Curves.WeightPushforward.FrobeniusOnConstants
import AnabelianGeometry.Foundations.GaloisRepresentations.GeometricTower.GeometricSubgroup
import AnabelianGeometry.Foundations.LFunctions.GeometricTower.FrobeniusExistence
import AnabelianGeometry.Foundations.Algebra.FrobeniusModels.PsiOperator
import AnabelianGeometry.Foundations.Valuations.FrobeniusBasis.FrobeniusSpace
import AnabelianGeometry.Foundations.FundamentalGroups.AffineTowerLinear.Defs

noncomputable section

namespace PadicSections
namespace G
namespace InverseFrobeniusLinearOrders

variable {k0 Kt : Type} [Field k0] [Field Kt] [Algebra k0 Kt] {y : Kt}

theorem exists_const_valuation_sub_lt_one_of_deg_one₂ {k F : Type} [Field k] [Field F] [Algebra k F] (V : B.HPlace k F) (hd : V.deg = 1)
    (u : F) (hu : u ∈ V.1) : ∃ c : k, V.1.valuation (u - algebraMap k F c) < 1 := by
  unfold B.HPlace.deg at hd
  set M := (V.max).comap V.ring.subtype with hM
  let one : V.ring := ⟨1, V.1.one_mem⟩
  have h1 : Submodule.Quotient.mk (p := M) one ≠ 0 := by
    rw [Ne, Submodule.Quotient.mk_eq_zero]
    intro h
    change V.1.valuation (1 : F) < 1 at h
    simp at h
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ h1).1 hd (Submodule.Quotient.mk ⟨u, hu⟩)
  refine ⟨c, ?_⟩
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq] at hc
  change V.1.valuation ((c • one - ⟨u, hu⟩ : V.ring) : F) < 1 at hc
  have e : ((c • one - ⟨u, hu⟩ : V.ring) : F) = -(u - algebraMap k F c) := by
    simp [one, Algebra.smul_def]
  rwa [e, Valuation.map_neg] at hc

end InverseFrobeniusLinearOrders
end G
end PadicSections
