import GaussianModel.MaassForms.Curve.Defs

noncomputable section
namespace Maass.Frame
open GaussianFoundations Finset Filter
variable {k : Lin} [Tensor k] {G G' : HaarGroup} {P P' : Type} [MulAction G P] [LocallyFree G P] [MulAction G' P'] [LocallyFree G' P']
  (T : Frame k G P) (T' : Frame k G' P') (α : Profile G) (α' : Profile G')

structure Interpolates (l : Filter P) (A : P → k.Sub Unit) (a δ : ℝ) (S : k.Sub Unit) : Prop where
  far : l ≤ far G P
  pos : 0 < T.width
  multiple : ∃ n : ℕ, T.width = n * α.mass
  le : S ≤ T.K 0
  le_rk : (a - δ) * (T.unit * T.width) ≤ rk S
  follows : ∀ᶠ x in l, On T.sitesᶜ (A x) ∧ rk (A x) = a ∧ exc S (T.K (α.about x) ⊔ A x) ≤ δ * (T.unit * α.mass)

end Maass.Frame
