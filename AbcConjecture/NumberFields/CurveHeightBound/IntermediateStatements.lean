import AbcConjecture.NumberFields.CurveHeightBound.Statement
import AbcConjecture.NumberFields.Foundations.NumberFieldDefs

noncomputable section
namespace AbcNumberFields.D
open NumberField Polynomial AbcFoundations AbcFoundations.WittJets.WittPolynomials
open AbcFoundations.JetTheory (Kb)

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

def wittReduction {p : ℕ} [Fact p.Prime] {K : Type} [CommRing K] : WittVector p K →+* K := WittVector.constantCoeff

end AbcNumberFields.D
