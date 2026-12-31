import GaussianModel.SteinbergForms.Statement.Algebra
import GaussianModel.LanglandsGroup.AutomorphicForms.TensorProducts

namespace SteinbergForms.Statement
open NumberField IsDedekindDomain Filter
open SteinbergRankThree.Statement (charAt)
open LanglandsGroupTheory.Statement (tensor symmetric exterior)
open scoped AdeleRing

variable {F : Type} [Field F] [NumberField F]

inductive IsTensor : (HeightOneSpectrum (𝓞 F) → Multiset ℂ) → Prop
  | form {n} {D : Type} [DivisionRing D] [Algebra F D] {f : Eigenform n F D} : Admissible n F D → f.IsSteinberg → f.Ramanujan → IsTensor f.satake
  | character (χ) : IsTensor fun v => {charAt v χ}
  | tensor {α β} : IsTensor α → IsTensor β → IsTensor fun v => tensor (α v) (β v)
  | symmetric {α} (m : ℕ) : IsTensor α → IsTensor fun v => symmetric m (α v)
  | exterior {α} (m : ℕ) : IsTensor α → IsTensor fun v => exterior m (α v)
  | sum {α β} : IsTensor α → IsTensor β → IsTensor fun v => α v + β v
  | dual {α} : IsTensor α → IsTensor fun v => (α v).map (·⁻¹)

end SteinbergForms.Statement
