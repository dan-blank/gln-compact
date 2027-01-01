import GaussianModel.Foundations.Statement.Tripods
import GaussianModel.Foundations.Ultralimits.Sites

noncomputable section
namespace GaussianFoundations.Lines
open Galois

class PointFields where
  field {Ω : Lin} [Tensor Ω] [Complete Ω] (A : Flags Ω) [A.IsLine] : Field A.Point

attribute [reducible, instance] PointFields.field

variable {Ω : Lin} [Tensor Ω] [Complete Ω]

def IsUltrapower {Ω' : Lin} [Tensor Ω'] (j : SitedFieldEmbedding Ω Ω') : Prop :=
  ∃ Λ : Ultra (Filter.hyperfilter ℕ) (fun _ => Ω) Ω', Λ.Termwise ∧ j.toEmb = Λ.diag

def Space.HasRank (Q : Space Ω) (q : ℝ) : Prop := Q.IsSpectator ∧ (⊤ : Q.Sub).rank = .ofReal q

namespace Flags
variable (A A' : Flags Ω)

variable {A A'} in
def Map.IsStrict (g : Map A A') : Prop := g.S.HasRank A'.unit ∧ g.S'.HasRank A.unit

def StrictlyIsomorphic : Prop := ∃ (Ω' : Lin) (_ : Tensor Ω') (_ : Complete Ω') (j : SitedFieldEmbedding Ω Ω') (g : Iso (A.map j) (A'.map j)),
  IsUltrapower j ∧ (⊤ : SubField Ω').Rich ∧ g.IsStrict

variable [PointFields] [A.IsLine] [A'.IsLine]

structure Extension where
  Ω' : Lin
  [tensor : Tensor Ω']
  [complete : Complete Ω']
  j : SitedFieldEmbedding Ω Ω'
  rich : (⊤ : SubField Ω).Rich → (⊤ : SubField Ω').Rich
  [isLine : (A.map j).IsLine]
  incl : A.Point →+* (A.map j).Point
  step_incl (a c) : (incl a).step c = (a.step c).map j

attribute [instance] Extension.tensor Extension.complete Extension.isLine

end Flags

end GaussianFoundations.Lines
