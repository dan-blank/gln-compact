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

structure LinePointFieldStructure : Prop where
  zero : (0 : A.Point).step = A.x
  one : (1 : A.Point).step = A.m
  graph {b c : A.Point} (z w : A.Point) : b ≠ c → ((∃ L, IsGraph (A.about b.step c.step) A L ∧ Box L w.step z.step) ↔ w = (c - b) * z + b)
  subfield {Ω' : Lin} [Tensor Ω'] [Complete Ω'] (j : SitedFieldEmbedding Ω Ω') :
    ∃ (_ : (A.map j).IsLine) (f : A.Point →+* (A.map j).Point), ∀ a c, (f a).step c = (a.step c).map j
  affine (g : A.Symmetry) : ∃ a b : A.Point, a ≠ 0 ∧ ∀ z : A.Point, g.Takes z.step (a * z + b).step
  symmetry (a b : A.Point) : (⊤ : SubField Ω).Rich → a ≠ 0 → ∃ (E : A.Extension) (g : (A.map E.j).Symmetry),
    IsUltrapower E.j ∧ g.IsStrict ∧ ∀ z : (A.map E.j).Point, g.Takes z.step (E.incl a * z + E.incl b).step
  root (f : Polynomial A.Point) : 0 < f.degree → ∃ (E : A.Extension) (z : (A.map E.j).Point), f.eval₂ E.incl z = 0

end Flags

end GaussianFoundations.Lines
