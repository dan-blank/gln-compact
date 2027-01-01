import ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.CohomologyClasses
import ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.Adeles
import ArtinConjecture.SolubleLayers.LinearMethod.LocalModel.WeightRepresentationProperties
noncomputable section
open Matrix Filter Topology NumberField IsDedekindDomain
namespace ArtinSoluble.L.Op.BoundaryVectorOperator
open ArtinGalois.Z (FiniteAdeles₈ FiniteAdelicGeneralLinear₂)
open Z.K (cob)
open Loc AdelicRules
local notation "sc" => GeneralLinearGroup.scalar
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {k : Type} [Field k] [NumberField k] {Q : Quad p k 𝔈}
  {K : IntermediateField ℚ Qb} [NumberField K] [Algebra k K] {P I : Type} [Fintype P] [DecidableEq P] [Fintype I] {𝒦 : P → PField p}
  [∀ v, FiniteDimensional ℚ_[p] (𝒦 v)] {N : ℕ} (X : Frame Q K 𝒦) {𝒱 : Weight N} {U : Subgroup (FiniteAdelicGeneralLinear₂ K N)} (ϰ : U →* ℂ_[p]ˣ)

def ideleOfLocalUnits (z : ∀ v, (𝒦 v)ˣ) : (FiniteAdeles₈ K)ˣ := ∏ v, X.inc v (z v)

theorem map_ideleOfLocalUnits (z v) : (ideleOfLocalUnits X z).map (X.π v).toMonoidHom = z v := Units.ext <| by
  refine (X.π_eq v _).trans ?_
  rw [← ev_apply, ideleOfLocalUnits, Units.coe_prod, map_prod, Fintype.prod_eq_single v, X.inc_eq, ev_idele]
  · exact (X.iso v).apply_symm_apply _
  · intro w h; rw [X.inc_eq, ev_idele_ne (X.pl.injective.ne h.symm)]

variable (𝒱) (c : I → ℂ_[p]) (y : I → (FiniteAdeles₈ K)ˣ)

variable {𝒱} {hU : IsNeat U}

end ArtinSoluble.L.Op.BoundaryVectorOperator
