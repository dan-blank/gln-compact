import AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.Weights.Statement
import AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.FreeProPGroups.Statement
import AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.Weights.TriangularTrace

namespace AbsoluteGrothendieck.FreeProPHodgeTateWeights

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt Matrix

noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem locallyConstant_char_sub_one_mem_crossedHomSubmodule {F : Type} [Group F] [TopologicalSpace F] (V : Subgroup F)
    (ψ : V →* ℂ_[p]ˣ) (hψ : IsLocallyConstant ψ) :
    (fun v => (ψ v : ℂ_[p]) - 1) ∈ crossedHomSubmodule p V ψ := by
  refine ⟨(Units.continuous_val.comp hψ.continuous).sub continuous_const, fun v w => ?_⟩
  simp only [map_mul, Units.val_mul]
  ring

end

end AbsoluteGrothendieck.FreeProPHodgeTateWeights
