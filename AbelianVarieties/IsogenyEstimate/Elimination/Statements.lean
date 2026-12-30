import AbelianVarieties.IsogenyEstimate.Core
import AbelianVarieties.IsogenyEstimate.GeneralLemmas.Statements

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimate.E

open MvPolynomial IsogenyEstimate.G

noncomputable section

def below {n : ℕ} (j : Fin n) : Finset (Fin n) := Finset.univ.filter fun i => i ≤ j

def sVars (z : ℕ) : Finset (Fin 10) := Finset.univ.filter fun i => i.val < z

@[irreducible] def Theta (δ : ℕ) : ℕ := δ ^ 20000

def HasPurePowerLeadingTerm {R : Type*} [CommSemiring R] {n : ℕ} (j : Fin n) (m : MvPolynomial (Fin n) R) : Prop :=
  m.vars ⊆ below j ∧ m.coeff (Finsupp.single j m.totalDegree) ≠ 0

def Lead {R : Type*} [CommSemiring R] {n : ℕ} (j : Fin n) (m : MvPolynomial (Fin n) R) : Prop :=
  HasPurePowerLeadingTerm j m ∧ 0 < m.totalDegree

def shear {n : ℕ} (j : Fin n) (c : Fin n → ℕ) : Fin n → MvPolynomial (Fin n) ℤ :=
  fun i => if i < j then X i + C (c i : ℤ) * X j else X i

def shearInv {n : ℕ} (j : Fin n) (c : Fin n → ℕ) : Fin n → MvPolynomial (Fin n) ℤ :=
  fun i => if i < j then X i - C (c i : ℤ) * X j else X i

def Tri (z δ : ℕ) (m : Fin 10 → MvPolynomial (Fin 10) ℤ) : Prop :=
  ∀ j : Fin 10, z ≤ j.val → Lead j (m j) ∧ (m j).totalDegree ≤ δ ∧ mvNorm (m j) ≤ 2 ^ (δ ^ 2)

def LinPair (δ : ℕ) (lam mu : Fin 10 → MvPolynomial (Fin 10) ℤ) : Prop :=
  (∀ i, (lam i).IsHomogeneous 1 ∧ mvNorm (lam i) ≤ 2 ^ (δ ^ 2)) ∧
    (∀ i, (mu i).IsHomogeneous 1 ∧ mvNorm (mu i) ≤ 2 ^ (δ ^ 2)) ∧
    (∀ i, bind₁ lam (mu i) = X i) ∧ (∀ i, bind₁ mu (lam i) = X i)

def IsState {F : Type*} [Field F] (x : Fin 10 → F) (z δ : ℕ) (ξ : Fin 10 → F)
    (lam mu m : Fin 10 → MvPolynomial (Fin 10) ℤ) : Prop :=
  z ≤ 10 ∧ LinPair δ lam mu ∧ (∀ i, aeval ξ (lam i) = x i) ∧ Tri z δ m ∧
    ∀ j : Fin 10, z ≤ j.val → aeval ξ (m j) = 0 ∧ aeval ξ (pderiv j (m j)) ≠ 0

def Generic {F : Type*} [Field F] (z δ : ℕ) (ξ : Fin 10 → F) : Prop :=
  ∀ G : MvPolynomial (Fin 10) ℤ, G ≠ 0 → G.vars ⊆ sVars z → HasDegreeAndNormLe G (Theta δ) → aeval ξ G ≠ 0

def E1a : Prop :=
  ∀ (n : ℕ) (j : Fin n) (G : MvPolynomial (Fin n) ℤ), G ≠ 0 → G.vars ⊆ below j →
    ∀ (L : Type) [Field L] [CharZero L] (l0 : L) (l1 : Fin n → L),
      (l0 ≠ 0 ∨ ∃ i, i < j ∧ l1 i ≠ 0) →
        ∃ c : Fin n → ℕ, (∀ i, c i ≤ G.totalDegree + 1) ∧ (∀ i, j ≤ i → c i = 0) ∧
          l0 + ∑ i ∈ Finset.univ.filter (fun i => i < j), l1 i * (c i : L) ≠ 0 ∧
          HasPurePowerLeadingTerm j (bind₁ (shear j c) G)

def E1b : Prop :=
  ∀ (n : ℕ) (j : Fin n) (c : Fin n → ℕ) (b : ℕ), (∀ i, c i ≤ b) → ∀ H : MvPolynomial (Fin n) ℤ,
    (bind₁ (shear j c) H).totalDegree = H.totalDegree ∧
    (bind₁ (shearInv j c) H).totalDegree = H.totalDegree ∧
    mvNorm (bind₁ (shear j c) H) ≤ mvNorm H * (b + 1) ^ H.totalDegree ∧
    mvNorm (bind₁ (shearInv j c) H) ≤ mvNorm H * (b + 1) ^ H.totalDegree ∧
    bind₁ (shear j c) (bind₁ (shearInv j c) H) = H ∧
    bind₁ (shearInv j c) (bind₁ (shear j c) H) = H ∧
    ∀ j' : Fin n, j < j' →
      (HasPurePowerLeadingTerm j' H → HasPurePowerLeadingTerm j' (bind₁ (shear j c) H)) ∧
        pderiv j' (bind₁ (shear j c) H) = bind₁ (shear j c) (pderiv j' H)

def E2 : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (x : Fin 10 → F) (K : ℕ), 1024 ≤ K →
    ∃ z δ : ℕ, K ≤ δ ∧ δ ≤ K ^ (50000 ^ 10) ∧
      ∃ (ξ : Fin 10 → F) (lam mu m : Fin 10 → MvPolynomial (Fin 10) ℤ),
        IsState x z δ ξ lam mu m ∧ Generic z δ ξ ∧
          (∀ j : Fin 10, z ≤ j.val → mvNorm (m j) ≤ 2 ^ δ) ∧
          ∀ i, mvNorm (lam i) ≤ 2 ^ δ ∧ mvNorm (mu i) ≤ 2 ^ δ

end

end IsogenyEstimate.E
