module
public import AbcConjecture.NumberFields.Foundations.Statement

@[expose] public section

noncomputable section
namespace AbcNumberFields.Superelliptic
open NumberField IsDedekindDomain Module Polynomial AbcVojtaHyperbolicity

section
variable {F : Type} [Field F] [NumberField F]

def coeffSum (f : F[X]) : ℝ := ∑ i ∈ f.support, ht (f.coeff i)

variable (F) in
def logRootDiscr : ℝ := Real.log |(discr F : ℝ)| / finrank ℚ F

end

def Hyperbolic (N m : ℕ) : Prop := N = 2 ∧ 5 ≤ m ∨ N = 3 ∧ 4 ≤ m ∨ 4 ≤ N ∧ 3 ≤ m

def FreeAt (m d : ℕ) (C : ℝ) : Prop := ∀ N, Hyperbolic N m →
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ f : F[X], Squarefree f → f.natDegree = m →
    ∀ x y : F, y ^ N = f.eval x → ht x ≤ 17 * logRootDiscr F + 200 * m ^ 2 * (coeffSum f + 1) + C

def Free : Prop := ∀ m d, ∃ C, FreeAt m d C
def Splitting : Prop := ∀ (F : Type) [Field F] [NumberField F] (f : F[X]), Squarefree f →
  ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra F L) (α : Fin f.natDegree → L),
    finrank ℚ L ≤ f.natDegree.factorial * finrank ℚ F ∧ Function.Injective α ∧
    f.map (algebraMap F L) = C (algebraMap F L f.leadingCoeff) * ∏ i, (X - C (α i)) ∧
    (∀ i, ht (α i) ≤ coeffSum f + 1) ∧ logRootDiscr L ≤ logRootDiscr F + f.natDegree ^ 2 * (coeffSum f + 2)
end AbcNumberFields.Superelliptic
