import GaussianModel.MaassForms.RemoteFields.Defs
import GaussianModel.MaassForms.RichFields.PointCalculus
import GaussianModel.Foundations.Statement.Nullstellensatz.MeanField
import GaussianModel.MaassForms.RemoteFields.Point.JointDegeneration
import GaussianModel.MaassForms.RichFields.Stack
import GaussianModel.MaassForms.RichFields.UltraproductSubfields
import GaussianModel.MaassForms.RichFields.ExactIsomorphism
import GaussianModel.Foundations.Nullstellensatz.Flat.Main
import GaussianModel.Foundations.Nullstellensatz.Spins.Power

noncomputable section
namespace Maass.Remote
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Nullstellensatz Lin.Sub Equiv Set Filter Topology
variable {k K L Ω : Lin} [Tensor k] [Tensor K] [Tensor L] [Tensor Ω] {I ι κ : Type} [Finite ι] [Finite κ] {R : Set Site}
  {e : SitedFieldEmbedding K L} {j : SitedFieldEmbedding L Ω} (U : Spectator K R)

theorem FlatPair.comm_apply (A : FlatPair e) (X : K.Sub ι) : A.τ (A.F.j X) = A.M.j (e X) := congr($A.comm X)

abbrev FlatPair.uprod (𝒰 : Ultrafilter I) (A : I → FlatPair e) : FlatPair e where
  F := ⟨FieldUltraproduct 𝒰 fun i => (A i).F.Ω, .ulim 𝒰 fun i => (A i).F.j⟩
  M := ⟨FieldUltraproduct 𝒰 fun i => (A i).M.Ω, .ulim 𝒰 fun i => (A i).M.j⟩
  τ := .uprod 𝒰 fun i => (A i).τ
  flat := FlatTheory.ultra _ fun i => (A i).flat
  comm := SitedFieldEmbedding.ext fun _ _ X => by simp [FlatPair.comm_apply]

variable (j) in
structure Degen (A : FlatPair e) (X : Ω.Sub ι) (X' : A.F.Ω.Sub ι) : Prop where
  rk_eq : rk X' = rk X
  stack : U.Stacks A.F.j X'
  joint : Joint j A.M.j R X (A.τ X')

variable [Complete K] [IsRich K]

end Maass.Remote
