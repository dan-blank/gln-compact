module
public import AbcConjecture.NumberFields.Vojta.EffectiveSharp.Charts

@[expose] public section

noncomputable section
namespace AbcNumberFields.V.EffSharp.Adjunction
open AbcVojtaHyperbolicity NumberField MvPolynomial AbcNumberFields.V.EffectiveHeightInequalities
open Fintype (card)
variable (G G' : ℕ → ℕ)

def subst {π ι F : Type} [CommRing F] (p : π → F) (f : MvPolynomial (π ⊕ ι) ℤ) : MvPolynomial ι F :=
  aeval (Sum.elim (fun k => C (p k)) X) f

def RelativeLift : Prop := ∀ (K F π ι : Type) [Field K] [CharZero K] [Field F] [CharZero F] [Fintype ι] (z : Point K F)
  (p : π → K) (T : Finset ι) (ρ : ι → MvPolynomial (π ⊕ ι) ℤ) (x : ι → F), (∀ k, p k ∈ z.A) →
  Subfield.closure (z.A : Set K) = ⊤ → EtaleAt T (fun i => subst (z.val ∘ p) (ρ i)) x →
    ∃ (K' : Type) (_ : Field K') (_ : Algebra K K') (x' : ι → K') (z' : Point K' F), IsLocal z' ∧
      (∀ f ∈ z.A, algebraMap K K' f ∈ z'.A ∧ z'.val (algebraMap K K' f) = z.val f) ∧
      (∀ i, x' i ∈ z'.A ∧ z'.val (x' i) = x i) ∧ (∀ i ∉ T, aeval (Sum.elim (algebraMap K K' ∘ p) x') (ρ i) = 0) ∧
      (AlgebraicIndependent K fun t : T => x' t) ∧ IntermediateField.adjoin K (Set.range x') = ⊤

def KernelHeight : Prop := ∀ (g : ℕ) (F π μ ι : Type) [Field F] [NumberField F] [Fintype π] [Fintype ι] (p : π → F)
  (A : μ → ι → MvPolynomial π ℤ), card ι ≤ g → (∀ m l, Bounded g (A m l)) →
  (∃ a : ι → F, a ≠ 0 ∧ ∀ m, ∑ l, aeval p (A m l) * a l = 0) →
    ∃ a : ι → F, a ≠ 0 ∧ (∀ l, ht (a l) ≤ G g * (1 + ∑ k, ht (p k))) ∧ ∀ m, ∑ l, aeval p (A m l) * a l = 0

def EtaleRelative : Prop := ∀ (g : ℕ) (F π ι : Type) [Field F] [NumberField F] [Fintype π] [Fintype ι] (p : π → F)
  (T : Finset ι) (ρ : ι → MvPolynomial (π ⊕ ι) ℤ) (x : ι → F), card ι ≤ g → (∀ i, Bounded g (ρ i)) →
  EtaleAt T (fun i => subst p (ρ i)) x →
    ∀ l, HasRelation (G g) (G g * (1 + ∑ k, ht (p k))) fun o : Option T => o.elim (x l) fun t => x t

def KernelHeightOf : Prop := ∀ G G', Lift G G' → QuotHeight G → KernelHeight G'
def EtaleRelativeOf : Prop := ∀ G G', Lift G G' → KernelHeight G → EtaleRelative G'
end AbcNumberFields.V.EffSharp.Adjunction
