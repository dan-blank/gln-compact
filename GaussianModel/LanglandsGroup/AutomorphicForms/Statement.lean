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

end

end LanglandsGroupTheory.Statement
