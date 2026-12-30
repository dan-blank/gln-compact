import AbcConjecture.NumberFields.CurveHeightBound.IntermediateStatements

noncomputable section
namespace AbcNumberFields.D
open Polynomial

section
variable {K : Type} [Field K]
def HasWeightedDegreeLE (a : ℕ) (n : ℤ) (u : K[X][X]) : Prop := ∀ i, u.coeff i ≠ 0 → ((u.coeff i).natDegree + a * i : ℤ) ≤ n
def dt (u : K[X][X]) : K[X][X] := u.sum fun i c => monomial i (derivative c)
abbrev tp (p : ℕ) : K[X][X] := C (X ^ (p - 1))

structure Aff (p a N : ℕ) (G b c : K[X][X]) (Δ : K[X]) : Prop where
  a1 : 1 ≤ a
  N2 : 2 ≤ N
  monic : G.Monic
  deg : G.natDegree = N
  wG : HasWeightedDegreeLE a (a * N) G
  irr : Irreducible G
  norm : Δ = Algebra.norm K[X] (AdjoinRoot.mk G (derivative G))
  dΔ : Δ.natDegree = a * N * (N - 1)
  wb : HasWeightedDegreeLE a (a * (N - 1) * (N - 1)) b
  hb : G ∣ C Δ - b * derivative G
  wc : HasWeightedDegreeLE a (p * a * N) c
  cs : derivative c = derivative G ^ p * X ^ (p - 1) - G ^ (p - 1) * derivative G
  ct : dt c = dt G ^ p * tp p - G ^ (p - 1) * dt G
  R : ∃ u v : K[X][X], ∀ h : K[X], h ∣ Δ → h ∣ Algebra.norm K[X] (AdjoinRoot.mk G (u * derivative G + v * dt G)) →
    h.natDegree + 2 * N < a * N * (N - 1)

end

def WeightLaws : Prop := ∀ (K : Type) [Field K] (a : ℕ),
  (∀ (n m : ℤ) (u v : K[X][X]), HasWeightedDegreeLE a n u → HasWeightedDegreeLE a m v → HasWeightedDegreeLE a (n + m) (u * v)) ∧
  (∀ (n : ℤ) (u v : K[X][X]), HasWeightedDegreeLE a n u → HasWeightedDegreeLE a n v → HasWeightedDegreeLE a n (u + v) ∧ HasWeightedDegreeLE a n (u - v)) ∧
  (∀ (n m : ℤ) (u : K[X][X]), n ≤ m → HasWeightedDegreeLE a n u → HasWeightedDegreeLE a m u) ∧
  (∀ (n : ℤ) (u : K[X][X]), HasWeightedDegreeLE a n u → HasWeightedDegreeLE a (n - 1) (dt u)) ∧
  (∀ (n : ℤ) (u : K[X][X]), HasWeightedDegreeLE a n u → HasWeightedDegreeLE a (n - a) (derivative u)) ∧
  (∀ (N : ℕ) (n : ℤ) (G u : K[X][X]), G.Monic → G.natDegree = N → HasWeightedDegreeLE a (a * N) G → HasWeightedDegreeLE a n u →
    HasWeightedDegreeLE a n (u %ₘ G) ∧ HasWeightedDegreeLE a (n - a * N) (u /ₘ G)) ∧
  (∀ (n : ℤ) (h : K[X]) (u : K[X][X]), h ≠ 0 → (HasWeightedDegreeLE a (n + h.natDegree) (C h * u) ↔ HasWeightedDegreeLE a n u)) ∧
  (∀ (j : ℕ) (e : ℕ), HasWeightedDegreeLE a (j + a * e : ℕ) (C (X ^ j) * X ^ e : K[X][X]))

def WeightOfFactor : Prop := ∀ (K : Type) [Field K] (a N : ℕ) (G G₁ G₂ : K[X][X]), G = G₁ * G₂ → G₁.Monic → G₂.Monic →
  G.natDegree = N → HasWeightedDegreeLE a (a * N : ℕ) G → HasWeightedDegreeLE a (a * G₁.natDegree : ℕ) G₁ ∧ HasWeightedDegreeLE a (a * G₂.natDegree : ℕ) G₂

end AbcNumberFields.D
