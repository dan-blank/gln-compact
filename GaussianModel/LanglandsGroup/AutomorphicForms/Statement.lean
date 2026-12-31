import GaussianModel.LanglandsGroup.AutomorphicForms.TensorProducts
import GaussianModel.Foundations.Statement.Representations
import GaussianModel.SteinbergRankThree.Automorphic.GL3.Statement

namespace LanglandsGroupTheory.Statement
open NumberField IsDedekindDomain Filter
open GaussianFoundations.SlidingFunctions (Qbar System Motive IsFrobAt)
open SteinbergRankThree.Statement (charAt IsRational)
open AutomorphicGLn.Statement (RationalCuspForms AllForms AllSatisfyClassicalTheorems)

variable {E : Type} [Field E] [NumberField E]

section
variable (α : HeightOneSpectrum (𝓞 E) → Multiset ℂ)

def IsCharacter : Prop := ∃ χ : IdeleClassGroup (𝓞 E) E →ₜ* Circle, α = fun v => {charAt v χ}

def IsCuspForm : Prop := ∃ f : RankTwoForms.Statement.Eigenform E, α = fun v => {f.α v, f.β v}

def IsSteinberg : Prop := IsTotallyReal E ∧ IsGalois ℚ E ∧ ∃ (D : Type) (_ : DivisionRing D) (_ : Algebra E D), Algebra.IsCentral E D ∧
  Module.finrank E D = 9 ∧ ∃ (f : SteinbergRankThree.Statement.Eigenform E D) (w : _), IsRational w ∧ f.Steinberg w ∧ ¬f.Degenerate ∧
    α = fun v => {f.α v 0, f.α v 1, f.α v 2}

end

end LanglandsGroupTheory.Statement
