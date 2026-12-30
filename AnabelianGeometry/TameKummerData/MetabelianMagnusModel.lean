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

def pa (m : Fin 2 → R) : R := D.e0 * m 0 + D.e1 * m 1

def Mem (g : D.Pr) : Prop := g.1 ∈ D.Aim ∧ D.pa g.2 = (g.1 : R) - 1

def mul (g h : D.Pr) : D.Pr := (g.1 * h.1, g.2 + (g.1 : R) • h.2)
def inv (g : D.Pr) : D.Pr := (g.1⁻¹, -(((g.1⁻¹ : Rˣ) : R) • g.2))
def one : D.Pr := (1, 0)

def dx : Fin 2 → R := Pi.single 0 1
def dy : Fin 2 → R := Pi.single 1 1
def x : D.Pr := (D.T0, dx)
def y : D.Pr := (D.T1, dy)
def xy : D.Pr := D.mul D.x D.y

def QuotientCoordinate₂ (m : Fin 2 → R) : R := m 0 - ((D.T0⁻¹ : Rˣ) : R) * m 1

def NN (r : R) : Prop := ∃ s : R, r = 1 + D.e0 * D.e1 * D.e2 * s

def lin (b : D.Pr × D.Pr) (m : Fin 2 → R) : Fin 2 → R :=
  m 0 • (dx + D.e0 • b.1.2) + m 1 • (dy + D.e1 • b.2.2)

def be (b : D.Pr × D.Pr) (g : D.Pr) : D.Pr := (g.1, D.lin b g.2)

def mu (b : D.Pr × D.Pr) : R := D.QuotientCoordinate₂ (D.lin b dx)

def Ix (g : D.Pr) : Prop := D.Mem g ∧ g.2 1 = 0

end G5Data

end TameKummerData
