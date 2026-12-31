import GaussianModel.LanglandsGroup.Defs
import GaussianModel.LanglandsGroup.HardSubspaces.Defs
import GaussianModel.MaassForms.RichFields.Subfield

namespace LanglandsGroupTheory.Statement
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Filter Topology

def AreGerms {K Ω : Lin} [Sited K] [Sited Ω] (k : SubField K) (ϑ : ℝ → K.Sub Unit) (j : PartialFieldEmb k Ω) (germ : ℝ → Ω.Sub Unit) : Prop :=
  ∀ ⦃ι : Type⦄ [Finite ι] (e : Expr k.toClass (fun _ : Equiv.Perm Site × ℝ => Unit) ι),
    Tendsto (fun x => rk (e.eval (.id _) fun p => perm p.1 (ϑ (x + p.2)))) atTop (𝓝 (rk (e.eval j.toPHom fun p => perm p.1 (germ p.2))))

end LanglandsGroupTheory.Statement
