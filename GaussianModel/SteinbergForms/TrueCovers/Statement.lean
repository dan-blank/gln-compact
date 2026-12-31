import GaussianModel.SteinbergForms.TrueCovers.Statement.Exponents

noncomputable section
namespace SteinbergForms.Statement
open NumberField IsDedekindDomain Filter
open SteinbergRankThree.Statement (charAt)
open LanglandsGroupTheory.Statement (tensor symmetric exterior)
open FiniteCoverTheory.Statement (IsWeil IsCompatible)
variable {F : Type} [Field F] [NumberField F]

def OnAlgebra (α : HeightOneSpectrum (𝓞 F) → Multiset ℂ) : Prop := ∃ (n : ℕ) (D : Type) (_ : DivisionRing D) (_ : Algebra F D) (f : Eigenform n F D),
  Admissible n F D ∧ f.IsSteinberg ∧ f.Ramanujan ∧ α = f.satake

def CuspForm.IsSteinberg {n : ℕ} (f : CuspForm n) : Prop := 3 ≤ n ∧ ∃ ℓ, f.Steinberg ℓ

end SteinbergForms.Statement
