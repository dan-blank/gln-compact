import GaussianModel.MaassForms.Line.Values.Count
import GaussianModel.MaassForms.Descent.AlgebraicFamilies
import GaussianModel.MaassForms.RichFields.Stack
import GaussianModel.MaassForms.RichFields.SiteRelations

noncomputable section
namespace Maass.Legs.ReciprocityClassField.Degrees
open GaussianFoundations GaussianFoundations.Galois Filter Topology Set Line Descent MeasureTheory

variable {k k' : Lin} [Tensor k] [Complete k] [Tensor k'] [Complete k'] {G : HaarGroup} {P : Type} [MulAction G P] [Points G P]

variable (k) in
structure Spectator extends Label k ℝ where
  uniform : toLabel.IsUniform
  own : Set Site
  W : Set Site
  countable : (W ∪ own).Countable
  on : toLabel.In (On own)
  apart : Disjoint W own

def Spectator.map (u : Spectator k) (j : SitedFieldEmbedding k k') : Spectator k' :=
  ⟨u.image j.toEmb, u.uniform.image _, u.own, u.W, u.countable, fun _ => j.on (u.on _), u.apart⟩

variable {u : Spectator k} {T : Frame k G P} {M : Problem k G P} {m : Modulus G} {B : Set P} {r : ℝ → ℝ} {U : P → ℝ → k.Sub Unit} {N : ℝ → k.Sub Unit}
  {D D' ρ ρ' w : ℝ} {x : P}

end Maass.Legs.ReciprocityClassField.Degrees
