import AbcConjecture.NumberFields.CurveHeightBound.Statement
import AbcConjecture.NumberFields.Foundations.UniformReduction

noncomputable section
namespace AbcNumberFields.D
open NumberField Polynomial AbcFoundations AbcFoundations.WittJets.WittPolynomials
open AbcFoundations.JetTheory (Kb)

section
variable {R : Type} [CommRing R]
def toRel (G : (MvPolynomial (Fin 2) R)[X]) : MvPolynomial (Fin 5) R :=
  G.eval₂ (MvPolynomial.rename ![(0 : Fin 5), 2]).toRingHom (MvPolynomial.X 1)
def rho (G : (MvPolynomial (Fin 2) R)[X]) (m0 : R) : Fin 2 → MvPolynomial (Fin 5) R :=
  ![toRel G, MvPolynomial.C m0 - MvPolynomial.X 3 * MvPolynomial.X 0 - MvPolynomial.X 4 * MvPolynomial.X 2]
end

structure IsMonicWeightedForm {R : Type} [CommRing R] (a N : ℕ) (G : (MvPolynomial (Fin 2) R)[X]) : Prop where
  monic : G.Monic
  deg : G.natDegree = N
  hom : ∀ i ≤ N, (G.coeff i).IsHomogeneous (a * (N - i))

structure IrreducibleCurveData {K : Type} [Field K] (a N : ℕ) (G : (BinaryFormRing K)[X]) (α β : K) (lam : BinaryFormRing K) : Prop where
  a1 : 1 ≤ a
  N2 : 2 ≤ N
  form : Form a N G
  lamIsHomogeneous : lam.IsHomogeneous (a - 1)
  irr : Irreducible G
  R : ∀ h : BinaryFormRing K, h ∣ res G (derivative G) → h ∣ res G (fD G α β lam) → h.totalDegree + 2 * N < a * N * (N - 1)

def TT (a N : ℕ) : ℕ := 8 * a * N ^ 2
def n0 (a N : ℕ) : ℕ := TT a N * (a * N + 2) + 2 * a * (N - 1)
def kP (a N : ℕ) : ℕ := n0 a N + 100 * a ^ 2 * N ^ 4 + 5
def kD (a N d : ℕ) : ℕ := 2 * (d + 1) * kP a N
def wt (a : ℕ) : Fin 5 → ℝ := ![1, a, 1, 1, 1]
def wittReduction {p : ℕ} [Fact p.Prime] {K : Type} [CommRing K] : WittVector p K →+* K := WittVector.constantCoeff

end AbcNumberFields.D
