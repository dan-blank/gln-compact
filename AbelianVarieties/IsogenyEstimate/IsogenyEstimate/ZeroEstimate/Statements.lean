import AbelianVarieties.IsogenyEstimate.IsogenyEstimate.Defs

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimate.TranscendenceArgument.Z

open IsogenyEstimate.TranscendenceArgument

noncomputable section

def WeierstrassPairSurjective : Prop :=
  ∀ (L : PeriodPair) (x y : ℂ), y ^ 2 = 4 * x ^ 3 - L.g₂ * x - L.g₃ →
    ∃ z : ℂ, z ∉ L.lattice ∧ PeriodPair.weierstrassP L z = x ∧ PeriodPair.derivWeierstrassP L z = y

section Objects

variable {l : ℂ} (Λ : Lat l)

def productCurveIdeal : Ideal Pol :=
  Ideal.span (Set.range fun i : Fin 4 => yv i ^ 2 - Polynomial.aeval (xv i) (Λ.fc i))

def IsOffLattices (z : Fin 4 → ℂ) : Prop := ∀ i, z i ∉ (Λ.blk i).lattice

def FiniteZeroSet (p : Ideal Pol) : Set (Fin 4 → ℂ) :=
  {z | IsOffLattices Λ z ∧ ∀ b ∈ p, MvPolynomial.aeval (Λ.psi z) b = 0}

theorem directionalDerivation_add₃ (v w : Fin 4 → ℂ) : Λ.dv (v + w) = Λ.dv v + Λ.dv w := by
  simp [Lat.dv, add_smul, Finset.sum_add_distrib]

theorem directionalDerivation_smul₂ (c : ℂ) (v : Fin 4 → ℂ) : Λ.dv (c • v) = c • Λ.dv v := by
  simp [Lat.dv, Finset.smul_sum, smul_smul]

theorem directionalDerivation_zero₃ : Λ.dv 0 = 0 := by
  simp [Lat.dv]

def Stab (p : Ideal Pol) : Submodule ℂ (Fin 4 → ℂ) where
  carrier := {v | ∀ b ∈ p, Λ.dv v b ∈ p}
  add_mem' := by
    intro v w hv hw b hb
    show Λ.dv (v + w) b ∈ p
    rw [directionalDerivation_add₃, Derivation.add_apply]
    exact p.add_mem (hv b hb) (hw b hb)
  zero_mem' := by
    intro b _
    rw [directionalDerivation_zero₃]
    simp
  smul_mem' := by
    intro c v hv b hb
    show Λ.dv (c • v) b ∈ p
    rw [directionalDerivation_smul₂, Derivation.smul_apply]
    exact Submodule.smul_of_tower_mem p c (hv b hb)

end Objects

def cS (J : Finset (Fin 4)) : Submodule ℂ (Fin 4 → ℂ) where
  carrier := {v | ∀ i, i ∉ J → v i = 0}
  add_mem' := by
    intro a b ha hb i hi
    simp [ha i hi, hb i hi]
  zero_mem' := by
    intro i _
    rfl
  smul_mem' := by
    intro c v hv i hi
    simp [hv i hi]

def proj {J : Finset (Fin 4)} {V : Submodule ℂ (Fin 4 → ℂ)} (h : IsCompl (cS J) V) :
    (Fin 4 → ℂ) →ₗ[ℂ] (Fin 4 → ℂ) :=
  (cS J).subtype ∘ₗ Submodule.projectionOnto (cS J) V h

def derivationWord {B : Type} [CommRing B] [Algebra ℂ B] {n : ℕ} (δ : Fin n → Derivation ℂ B B)
    (μ : Fin n →₀ ℕ) : B → B :=
  (List.finRange n).foldr (fun j g => (⇑(δ j))^[μ j] ∘ g) id

def derivationTaylorSeries₂ {B : Type} [CommRing B] [Algebra ℂ B] {n : ℕ} (δ : Fin n → Derivation ℂ B B)
    (α : B →+* ℂ) (b : B) : MvPowerSeries (Fin n) ℂ :=
  fun μ => (∏ j, ((μ j).factorial : ℂ))⁻¹ * α (derivationWord δ μ b)

section Objects3

variable {l : ℂ} (Λ : Lat l)

def Gen (p : Ideal Pol) (J : Finset (Fin 4)) (Γ : Finset (Fin 4 → ℂ)) (p1 : Fin 4 → ℂ) : Prop :=
  p1 ∈ cS J ∧ ∀ i ∈ J, (∀ γ ∈ Γ, 2 * (p1 i + γ i) ∉ (Λ.blk i).lattice) ∧
    ∀ c : ℂ, xv i - MvPolynomial.C c ∈ p →
      2 * p1 i ∉ (Λ.blk i).lattice ∧ Λ.xz i (p1 i) ≠ c ∧ Λ.xz i (2 * p1 i) ≠ c

def Adm (p : Ideal Pol) (J : Finset (Fin 4)) (Γ : Finset (Fin 4 → ℂ)) (p1 z : Fin 4 → ℂ) :
    Prop :=
  z ∈ FiniteZeroSet Λ p ∧ IsOffLattices Λ (z - p1) ∧
    ∀ γ ∈ Γ, IsOffLattices Λ (z + γ) ∧ ∀ i ∈ J, Λ.xz i (p1 i + γ i) ≠ Λ.xz i (z i - p1 i)

end Objects3

abbrev DoubledPolyRing : Type := MvPolynomial (Fin 8 ⊕ Fin 8) ℂ

def leftXVariable (i : Fin 4) : DoubledPolyRing := MvPolynomial.X (Sum.inl (Fin.castAdd 4 i))
def aX (i : Fin 4) : DoubledPolyRing := MvPolynomial.X (Sum.inr (Fin.castAdd 4 i))
def spec (a : Fin 8 → ℂ) : DoubledPolyRing →ₐ[ℂ] Pol :=
  MvPolynomial.aeval (Sum.elim MvPolynomial.X fun k => MvPolynomial.C (a k))

end

end IsogenyEstimate.TranscendenceArgument.Z
