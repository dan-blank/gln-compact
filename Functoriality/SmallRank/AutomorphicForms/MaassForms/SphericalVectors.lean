import Functoriality.SmallRank.AutomorphicForms.MaassForms.AdelicLift
import Functoriality.SmallRank.PadicGroups.SmoothRepresentations.SchurLemmaHeisenberg
import Functoriality.SmallRank.AutomorphicForms.TemperedForms.IntermediateStatements
section
open NumberField IsDedekindDomain UpperHalfPlane Matrix MeasureTheory Topology CongruenceSubgroup
open scoped MatrixGroups TensorProduct
set_option linter.unusedSectionVars false
noncomputable section
namespace MaassForm
open SymplecticTransfer AdelicSymplecticBasics SymplecticTransfer.HeckeIntegralRelation
section
variable {F : Type} [Field F] [NumberField F] {p : ℕ} {v : Pl F}
abbrev β2 : Blocks 2 := ⟨2, id, monotone_id, Function.surjective_id⟩
instance β2u (i : Fin β2.r) : Unique (β2.B i) := ⟨⟨⟨i, rfl⟩⟩, fun a => Subtype.ext a.2⟩
end
end MaassForm
end
end
