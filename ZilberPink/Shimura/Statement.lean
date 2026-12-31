import Mathlib

noncomputable section
namespace ShimuraZilberPink
open Matrix Complex

structure LieLat (n : ℕ) where
  c : Fin n → Matrix (Fin n) (Fin n) ℤ
  alt : ∀ i j k, c i k j = - c j k i
  jac : ∀ i j, c i * c j - c j * c i = ∑ k, c i k j • c k

variable {n : ℕ} (L : LieLat n)

def ad (R : Type) [CommRing R] (x : Fin n → R) : Matrix (Fin n) (Fin n) R :=
  ∑ i, x i • (L.c i).map (Int.cast : ℤ → R)

def killingFormMatrix (R : Type) [CommRing R] : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => (((L.c i * L.c j).trace : ℤ) : R)

def pts : Set (Fin n → ℝ) :=
  {J | ad L ℝ J ^ 3 = - ad L ℝ J ∧ (-(killingFormMatrix L ℝ * (1 + (2 : ℝ) • ad L ℝ J ^ 2))).PosDef}

variable (J₀ : Fin n → ℝ)

def dom : Set (Fin n → ℝ) := connectedComponentIn (pts L) J₀

def complexDimension : ℕ := (ad L ℝ J₀).rank / 2

abbrev Fr := Fin n → Fin (complexDimension L J₀) → ℂ

def act (γ : GL (Fin n) ℤ) (J : Fin n → ℝ) : Fin n → ℝ := (γ.1.map (Int.cast : ℤ → ℝ)) *ᵥ J

def IsAut (γ : GL (Fin n) ℤ) : Prop :=
  (∀ x, γ.1 * ad L ℤ x = ad L ℤ (γ.1 *ᵥ x) * γ.1) ∧ act γ '' dom L J₀ = dom L J₀

variable (Γ : Subgroup (GL (Fin n) ℤ))

end ShimuraZilberPink
