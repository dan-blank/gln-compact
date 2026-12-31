import Functoriality.SmallRank.Statements.RamanujanSelbergGL2.Statement
open NumberField IsDedekindDomain Matrix Complex Filter Topology
open NumberField.InfinitePlace.Completion
open scoped Classical
noncomputable section
namespace TotallyRealEllipticStatement
open GT

variable {F : Type} [Field F] [NumberField F]

section curve
variable (E : WeierstrassCurve F) (v : HeightOneSpectrum (𝓞 F))

def minModel : WeierstrassCurve (v.adicCompletion F) :=
  (E.baseChange (v.adicCompletion F)).minimal (v.adicCompletionIntegers F)

instance : (minModel E v).IsMinimal (v.adicCompletionIntegers F) := by
  unfold minModel; infer_instance

end curve

def jAf : GL (Fin 2) (FiniteAdeleRing (𝓞 F) F) →* G F := emb
  { toFun := fun x => ((0, x) : InfiniteAdeleRing F × FiniteAdeleRing (𝓞 F) F)
    map_zero' := rfl
    map_add' := fun _ _ => Prod.ext (add_zero _).symm rfl
    map_mul' := fun _ _ => Prod.ext (mul_zero _).symm rfl }

variable (E : WeierstrassCurve F)

end TotallyRealEllipticStatement
