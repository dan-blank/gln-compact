import Mathlib
import AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.TowerPairs

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

section FWcut

variable {K k : Type} [Field K] [Field k] [Algebra K k] {𝒯 : T2 K k} {Ω : Type} [Field Ω] [Algebra k Ω]
  {l : ℕ} [Fact l.Prime]

def KummerKernelSubgroupOf (N : Subgroup 𝒯.Pg) (m : ℕ) : Subgroup N :=
  ⨅ (χ : N →* kˣ) (_ : ∃ x', IsKummerClass₂ l 𝒯.ρ' N χ x' ∧ χ ^ l ^ m = 1), χ.ker

instance KummerKernelSubgroupOf_normal (N : Subgroup 𝒯.Pg) (m : ℕ) : (KummerKernelSubgroupOf (l := l) N m).Normal := by
  constructor
  intro a ha g
  simp only [KummerKernelSubgroupOf, Subgroup.mem_iInf, MonoidHom.mem_ker] at ha ⊢
  intro χ hχ
  rw [map_mul, map_mul, ha χ hχ, mul_one, ← map_mul, mul_inv_cancel, map_one]

end FWcut

end PadicSections.G.Mv
