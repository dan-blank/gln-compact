import AbelianVarieties.IsogenyEstimate.Statement
import AbelianVarieties.IsogenyEstimate.Defs

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimate.TranscendenceArgument

open scoped Polynomial

noncomputable section

def Reduced (L : PeriodPair) : Prop :=
  0 < (L.ω₂ / L.ω₁).im ∧ |(L.ω₂ / L.ω₁).re| ≤ 1 / 2 ∧ 1 ≤ ‖L.ω₂ / L.ω₁‖

def shiftedWeierstrassCubic (L : PeriodPair) (c : ℂ) : ℂ[X] :=
  (Polynomial.X + Polynomial.C (c / 3)) ^ 3 -
    Polynomial.C (L.g₂ / 4) * (Polynomial.X + Polynomial.C (c / 3)) - Polynomial.C (L.g₃ / 4)

structure Lat (l : ℂ) where
  L1 : PeriodPair
  L2 : PeriodPair
  M : Matrix (Fin 2) (Fin 2) ℤ
  red1 : Reduced L1
  red2 : Reduced L2
  hM0 : L1.ω₁ = (M 0 0 : ℂ) * L2.ω₁ + (M 0 1 : ℂ) * L2.ω₂
  hM1 : L1.ω₂ = (M 1 0 : ℂ) * L2.ω₁ + (M 1 1 : ℂ) * L2.ω₂
  prim : ∀ k : ℕ, (∀ i j, (k : ℤ) ∣ M i j) → k = 1
  legendre : shiftedWeierstrassCubic L1 (a2 l) = f l

namespace Lat

variable {l : ℂ} (Λ : Lat l)

def N : ℕ := Λ.M.det.natAbs

def blk (i : Fin 4) : PeriodPair := if (i : ℕ) < 2 then Λ.L1 else Λ.L2

def fc (i : Fin 4) : ℂ[X] := shiftedWeierstrassCubic (Λ.blk i) (a2 l)

def xz (i : Fin 4) (z : ℂ) : ℂ := PeriodPair.weierstrassP (Λ.blk i) z - a2 l / 3

def yz (i : Fin 4) (z : ℂ) : ℂ := PeriodPair.derivWeierstrassP (Λ.blk i) z / 2

def psi (z : Fin 4 → ℂ) : Fin 8 → ℂ :=
  Fin.addCases (m := 4) (n := 4) (fun i => Λ.xz i (z i)) (fun i => Λ.yz i (z i))

def varpi : Fin 4 → ℂ := ![Λ.L1.ω₁, Λ.L1.ω₂, Λ.L2.ω₁, Λ.L2.ω₂]

def p0 : Fin 8 → ℂ := Λ.psi fun i => Λ.varpi i / 2

def Lam : AddSubgroup (Fin 4 → ℂ) :=
  AddSubgroup.pi Set.univ fun i => (Λ.blk i).lattice.toAddSubgroup

def Mw : Matrix (Fin 4) (Fin 2) ℂ :=
  Matrix.of ![![(Λ.M 0 0 : ℂ), (Λ.M 0 1 : ℂ)], ![(Λ.M 1 0 : ℂ), (Λ.M 1 1 : ℂ)], ![1, 0], ![0, 1]]

def w1 : Fin 4 → ℂ := fun k => Λ.Mw k 0

def w2 : Fin 4 → ℂ := fun k => Λ.Mw k 1

end Lat

abbrev Pol : Type := MvPolynomial (Fin 8) ℂ

def xv (i : Fin 4) : Pol := MvPolynomial.X (Fin.castAdd 4 i)

def yv (i : Fin 4) : Pol := MvPolynomial.X (Fin.natAdd 4 i)

namespace Lat

variable {l : ℂ} (Λ : Lat l)

def dI (i : Fin 4) : Derivation ℂ Pol Pol :=
  (2 * yv i) • MvPolynomial.pderiv (Fin.castAdd 4 i) +
    (Polynomial.aeval (xv i) (Polynomial.derivative (Λ.fc i))) • MvPolynomial.pderiv (Fin.natAdd 4 i)

def dv (v : Fin 4 → ℂ) : Derivation ℂ Pol Pol := ∑ i, v i • Λ.dI i

end Lat

def DegreeParameter (ℓ : ℕ) : ℕ := ℓ ^ 14

def hvec {K1 : Type} [Field K1] (l1 : K1) (r : Fin 3 → K1) : Fin 9 → K1 :=
  ![1, l1, -(1 + l1), -(r 0 + r 1 + r 2), r 0 * r 1 + r 0 * r 2 + r 1 * r 2, -(r 0 * r 1 * r 2),
    r 0, r 1, r 2]

def h0 {K1 : Type} [Field K1] [CharZero K1] (l1 : K1) (N : ℕ) : ℝ :=
  3 * hgt l1 + 26 * Real.log (6 * (N : ℝ))

theorem zero_le (ℓ : ℕ) (hℓ : 144 ≤ ℓ) : (144 * DegreeParameter ℓ) ^ 6 ≤ ℓ ^ 90 := by
  unfold DegreeParameter
  calc (144 * ℓ ^ 14) ^ 6 = 144 ^ 6 * ℓ ^ 84 := by ring
    _ ≤ ℓ ^ 6 * ℓ ^ 84 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hℓ 6)
    _ = ℓ ^ 90 := by ring

end

end IsogenyEstimate.TranscendenceArgument
