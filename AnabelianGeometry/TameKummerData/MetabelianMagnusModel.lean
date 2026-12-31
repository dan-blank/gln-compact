import Mathlib

namespace TameKummerData

structure G5Data (R : Type) [CommRing R] where
  T0 : Rˣ
  T1 : Rˣ
  Aim : Subgroup Rˣ
  T0_mem : T0 ∈ Aim
  T1_mem : T1 ∈ Aim

namespace G5Data

variable {R : Type} [CommRing R] (D : G5Data R)

def e0 : R := (D.T0 : R) - 1
def e1 : R := (D.T1 : R) - 1
def e2 : R := (((D.T0 * D.T1)⁻¹ : Rˣ) : R) - 1

structure Coprime : Prop where
  e0_ne : D.e0 ≠ 0
  e1_ne : D.e1 ≠ 0
  e2_ne : D.e2 ≠ 0
  e2_e0 : ∀ r : R, D.e2 ∣ D.e0 * r → D.e2 ∣ r
  e1_e0 : ∀ r : R, D.e1 ∣ D.e0 * r → D.e1 ∣ r
  nn_unit : ∀ s : R, IsUnit (1 + D.e0 * D.e1 * D.e2 * s)

abbrev Pr (_D : G5Data R) : Type := Rˣ × (Fin 2 → R)

def dx : Fin 2 → R := Pi.single 0 1
def x : D.Pr := (D.T0, dx)
end G5Data

end TameKummerData
