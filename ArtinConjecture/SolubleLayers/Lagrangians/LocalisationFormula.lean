import ArtinConjecture.SolubleLayers.Lagrangians.ExteriorAlgebra
import ArtinConjecture.SolubleLayers.Lagrangians.Inert
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinSoluble.T
open Finset Weil TensorProduct Function
variable {R ι : Type} [CommRing R] [LinearOrder ι] {n b : ℕ}

variable (R n b) in
structure Vertex where
  (F W V E Ω Ω' : Type)
  [field : Field F] [star : StarRing F] [fin : Fintype F] [quad : Quad F]
  [w1 : AddCommGroup W] [w2 : Module F W] [w3 : Herm F W] [w4 : Fintype W]
  [v1 : AddCommGroup V] [v2 : Module F V] [v3 : Herm F V] [v4 : Fintype V]
  [e1 : AddCommGroup E] [e2 : Module F E] [e3 : Herm F E] [e4 : Fintype E]
  [o1 : AddCommGroup Ω] [o2 : Module R Ω] [o3 : AddCommGroup Ω'] [o4 : Module R Ω']
  hW : Module.finrank F W = 2 * b + 1
  hV : Module.finrank F V = 2 * b + 1
  T : Tens F W V E
  ψ : Psi F R
  ζ : unitary F
  order : orderOf ζ = n
  H : Heis E Ω ψ
  H' : Heis W Ω' ψ
  a : unitary F → Ω
  a' : unitary F → Ω'
  ha : Cocycle H.S a
  ha' : Cocycle H'.S a'
  k : ℕ
  r : Fin k → MaximalIsotropic F (V × F)
  reps : Weil.IsReps (Weil.refl V ζ) r
attribute [instance] Vertex.field Vertex.star Vertex.fin Vertex.quad Vertex.w1 Vertex.w2 Vertex.w3 Vertex.w4 Vertex.v1 Vertex.v2
  Vertex.v3 Vertex.v4 Vertex.e1 Vertex.e2 Vertex.e3 Vertex.e4 Vertex.o1 Vertex.o2 Vertex.o3 Vertex.o4

namespace Vertex
open scoped Classical
variable (D : Vertex R n b)
def h : D.Ω := hvec D.T D.H (∑ t, D.a t)
def act (first : Prop) [Decidable first] : Representation R (unitary D.F) (D.Ω ⊗[R] D.Ω') :=
  (D.H.tensor D.H').snd.S.comp (if first then .id _ else invMonoidHom)
end Vertex

variable {A : Type} [Ring A] {P₂ P₁ : Finset ι → A}
end ArtinSoluble.T
