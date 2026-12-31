import Mathlib
import Functoriality.SmallRank.Statements.SatoTate.GaloisData
import Functoriality.SmallRank.Statements.SatoTate.Defs
import Functoriality.SmallRank.Algebra.LaurentPolynomials.DeepSets
import Functoriality.SmallRank.RepresentationTheory.BasedRings.IntegerGrading
section
open Filter Equiv Polynomial
open scoped Classical
noncomputable section
namespace SchurFunctorLifts
namespace AlgebraicExtensionEmbeddings
variable {R B : Type} [CommRing R] {D : Dat R B} {n : ℕ}

instance : CharZero (IntLaurentPolynomialRing n) := (ev (0 : T n)).charZero

end AlgebraicExtensionEmbeddings

end SchurFunctorLifts
end
end
section
open Filter Topology Polynomial
open scoped Classical
noncomputable section
namespace SchurFunctorLifts.FibreRecurrence₂
abbrev O := IntLaurentPolynomialRing 1
abbrev ShiftOperatorAlgebra (n : ℕ) := AddMonoidAlgebra O (W n)
def yy (a : ℤ) : O := laurentMonomial₃ fun _ => a
def ex (m : ℕ) : O →+* O := spec fun _ : Fin 1 => (m : ℤ)
def vl (h : ℂˣ) : O →+* ℂ := evC fun _ => h
def rv (X : ℝ) (f : O) : ℝ := f.coeff.sum fun w c => (c : ℝ) * X ^ w 0
section
variable {n : ℕ}
def tau (g : W n) : ShiftOperatorAlgebra n := AddMonoidAlgebra.single g 1
def cst : O →+* ShiftOperatorAlgebra n := AddMonoidAlgebra.singleZeroRingHom
def op (c : ShiftOperatorAlgebra n) (F : W n → O) (M : W n) : O := c.coeff.sum fun g a => a * F (M + g)
def OperatorAnnihilates (c : ShiftOperatorAlgebra n) (F : W n → O) : Prop := ∀ᶠ M in deep n, op c F M = 0
def pol (P : O[X]) (g : W n) : ShiftOperatorAlgebra n := P.eval₂ cst (tau g)
def IsRadiallyDominated (F : W n → O) : Prop := ∀ X : ℝ, 1 < X → ∃ C : ℝ, ∀ᶠ M in deep n, 0 < rv X (F M) ∧
  ∀ h : ℂˣ, ‖(h : ℂ)‖ = X → ‖vl h (F M)‖ ≤ C * rv X (F M)
def Inv (F : W n → O) : Prop := IsRadiallyDominated F ∧ (∃ l l' : O, mass l = n ∧ mass l' = n ∧
  OperatorAnnihilates (∑ q, tau (er q) - cst l) F ∧ OperatorAnnihilates (∑ q, tau (-er q) - cst l') F) ∧ ∀ r, ∃ P : O[X], P ≠ 0 ∧ OperatorAnnihilates (pol P (er r)) F
def exO (m : ℕ) (c : ShiftOperatorAlgebra n) : ShiftOperatorAlgebra n := c.coeff.sum fun g x => AddMonoidAlgebra.single g (ex m x)
def red (w : ℤ) (c : ShiftOperatorAlgebra (n + 1)) : ShiftOperatorAlgebra n := c.coeff.sum fun g x => AddMonoidAlgebra.single (Fin.tail g) (x * yy (w * g 0))
end
def pp (m : ℕ) (T : Multiset ℤ) : O[X] := (T.map fun w => X ^ m - C (yy w)).prod
def OperatorRules : Prop := ∀ (n : ℕ) (F : W n → O), (∀ (c c' : ShiftOperatorAlgebra n) M, op (c + c') F M = op c F M + op c' F M) ∧
  (∀ (c c' : ShiftOperatorAlgebra n) M, op (c - c') F M = op c F M - op c' F M) ∧ (∀ (c c' : ShiftOperatorAlgebra n) M, op (c * c') F M = op c (op c' F) M) ∧
  (∀ g a M, op (AddMonoidAlgebra.single g a) F M = a * F (M + g)) ∧ (∀ g M, op (tau g) F M = F (M + g)) ∧
  (∀ a M, op (cst a) F M = a * F M) ∧ (∀ M, op 0 F M = 0) ∧
  (∀ P g M, op (pol P g) F M = P.sum fun i a => a * F (M + i • g)) ∧
  (∀ c c' : ShiftOperatorAlgebra n, OperatorAnnihilates c F → OperatorAnnihilates (c' * c) F) ∧ (∀ c c' : ShiftOperatorAlgebra n, OperatorAnnihilates c F → OperatorAnnihilates c (op c' F)) ∧
  (∀ (a : O) c, a ≠ 0 → OperatorAnnihilates (cst a * c) F → OperatorAnnihilates c F) ∧ (∀ g c, OperatorAnnihilates (tau g * c) F → OperatorAnnihilates c F) ∧
  (∀ c (G : W n → O), (∀ᶠ M in deep n, F M = G M) → ∀ᶠ M in deep n, op c F M = op c G M) ∧
  ∀ m c M, op (exO m c) (fun M => ex m (F M)) M = ex m (op c F M)
def MonomialValueRules : Prop := (∀ a b, yy (a + b) = yy a * yy b) ∧ yy 0 = 1 ∧ (∀ (m : ℕ) a, ex m (yy a) = yy (m * a)) ∧
  (∀ m, 0 < m → Function.Injective (ex m)) ∧ (∀ m m' f, ex m (ex m' f) = ex (m * m') f) ∧
  (∀ m f h, vl h (ex m f) = vl (h ^ m) f) ∧ (∀ m f X, 0 < X → rv X (ex m f) = rv (X ^ m) f) ∧ (∀ m f, mass (ex m f) = mass f) ∧
  (∀ h a, vl h (yy a) = (h : ℂ) ^ a) ∧ (∀ (X : ℝ) (h : ℂˣ) f, (h : ℂ) = X → vl h f = rv X f) ∧
  (∀ X : ℝ, 0 < X → ∃ ρ : O →+* ℝ, ∀ f, ρ f = rv X f) ∧ (∀ X a, rv X (yy a) = X ^ a) ∧
  (∀ f, Tendsto (fun X => rv X f) (𝓝 1) (𝓝 (mass f))) ∧
  (∀ (X : ℝ) f, 0 < X → HasNonnegCoeffs f → (f ≠ 0 → 0 < rv X f) ∧ 0 ≤ rv X f ∧ ∀ h : ℂˣ, ‖(h : ℂ)‖ = X → ‖vl h f‖ ≤ rv X f) ∧
  (∀ (X : ℝ) f, 0 < X → (∀ h : ℂˣ, ‖(h : ℂ)‖ = X → vl h f = 0) → f = 0) ∧
  (∀ (X : ℝ) f, 0 < X → ∃ K, ∀ h : ℂˣ, ‖(h : ℂ)‖ = X → ‖vl h f‖ ≤ K) ∧
  ∀ P : O[X], P ≠ 0 → ∃ τ : ℕ, ∀ a : ℕ → O, Kills P a → ∃ τ' : ℕ, ∀ (j : ℕ) (X K : ℝ), 1 ≤ X →
    (∀ h : ℂˣ, ‖(h : ℂ)‖ = X → ‖vl h (a j)‖ ≤ K) → ∀ t : T 1, ‖ev t (a j)‖ ≤ X ^ (τ * j + τ') * K
def TopA : Prop := ∀ (T : Multiset ℤ) (w : ℤ) (X C : ℝ), (∀ x ∈ T, x ≤ w) → 1 < X → ∃ C' : ℝ, ∀ (g : ℤ → O) (f : O),
  (∀ᶠ j in atTop, 0 ≤ rv X (g j) ∧ ∀ h : ℂˣ, ‖(h : ℂ)‖ = X → ‖vl h (g j)‖ ≤ C * rv X (g j)) →
  (∀ᶠ j in atTop, ((pp 1 T).sum fun i a => a * g (j + i)) = yy (w * j) * f) →
  0 ≤ rv X f ∧ ∀ h : ℂˣ, ‖(h : ℂ)‖ = X → ‖vl h f‖ ≤ C' * rv X f
def Top : Prop := OperatorRules → MonomialValueRules → TopA → ∀ (n : ℕ) (G : W (n + 1) → O) (T : Multiset ℤ), Inv G → OperatorAnnihilates (pol (pp 1 T) (er 0)) G →
  ∃ (w : ℤ) (F : W n → O), Inv F ∧ ∀ c, OperatorAnnihilates c G → OperatorAnnihilates (red w c) F
end SchurFunctorLifts.FibreRecurrence₂
end
end
