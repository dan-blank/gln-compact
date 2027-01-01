import GaussianModel.FormsAsCovers.ShearedStability.Slopes
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Algebra.Polynomial.FieldDivision
import GaussianModel.FormsAsCovers.ShearedStability.PointCentralCharge
import GaussianModel.FormsAsCovers.ShearedStability.MapToLine
import GaussianModel.AllRanks.Complexes.StabilityConditions

noncomputable section
namespace FormsAsCovers.Shear
open CategoryTheory Limits Real Set RamanujanBound RamanujanBound.Slicing RamanujanBound.Axes

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜]
  {r : ℕ} {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] {s : Scale r} {σ : Stability (𝔸.Mod R)}

variable [NeZero r]

theorem isComplete_of_standard [Algebra ℚ R] (h : Standard s σ) : IsComplete σ :=
  have : Algebra (ZMod 0) R := Ring.toIntAlgebra R
  have := (Grand.GradedComplexes.exists_free R 𝔸).choose_spec.1.some.isRightAdjoint
  have : PreservesLimitsOfShape (Discrete ℕ) (𝔸.U R) := comp_preservesLimitsOfShape ..
  have k : KeepsSize (𝔸.U R) s.C := ⟨zero_le_one.trans s.one_le_C, esize_U_le s, esize_le_U s⟩
  (k.milnor (RamanujanBound.Lines.stab_milnor _) h.turns_U).complete.of_le σ.isNorm h.norm_le h.mass_le

end FormsAsCovers.Shear
