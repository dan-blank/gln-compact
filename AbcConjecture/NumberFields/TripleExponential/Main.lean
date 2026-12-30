import AbcConjecture.NumberFields.TowerBound.Statements
import AbcConjecture.NumberFields.Effective.PolynomialLifts.Statement
import AbcConjecture.NumberFields.Elimination.Bounds

namespace AbcNumberFields.Three
open E UniformInequality Elimination
def lengthBound (n m : ℕ) : ℕ := (100 * m ^ 3) ^ (200 * LiftsP.scaleOrder n)
def machineBound (a k : ℕ) : ℕ := lengthBound a (2 * k * EffectiveCorrespondence.dictionaryNatBound (a ^ 2) a (20 * k ^ 4))
def templateSize (a k : ℕ) : ℕ := (2 * k + 2) ^ (20 * (a + 1) ^ 4)
def localBound (F : ℕ → ℕ → ℕ) (a k : ℕ) : ℕ := (F (5 * a ^ 2) (templateSize a k) + 1) * templateSize a k
def calcBound : ℕ → ℕ → ℕ := Tower.homogBound (localBound machineBound)
def size (d t : ℕ) : ℕ := integralCoordDegreeBound (kOf Cert.s0 Cert.mOf certificateDegree d t)
def fieldBound (B : ℕ → ℕ → ℕ) (d t : ℕ) : ℕ :=
  aN F.fieldStageConst d t (B (Tower.shape d t) (size d t)) ((B (Tower.shape d t) (size d t) + 1) * size d t)
end AbcNumberFields.Three

noncomputable section
namespace AbcNumberFields.Three
open E UniformInequality AbcFoundations Tower Elimination E.LiftsP

def LevelExists : Prop := ∀ {A : Arith} (d : Degree A), d.HeightLaws 2000 → ∀ (n : ℕ) (J t : ℝ) (𝔖 : Finset ℝ), 0 < n →
  10 ^ 6 * ((mW 2000 n : ℝ) + 1) ^ 3 ≤ t → t ^ scaleOrder n ≤ J → Real.log J ≤ t → (∀ z ∈ 𝔖, t ^ 2 ≤ z ∧ z ≤ 2 * J) →
  100 * (n : ℝ) * 𝔖.card ≤ t ^ 3 → ∃ S : Lev d n, Num S (liftOrder n) J t ∧
    Big n (liftOrder n) (liftOrder n * heightOrder n) S.c₀ J t ∧ S.sizes = 𝔖
def TowerBound : Prop := ∀ d t : ℕ, Three.fieldBound Three.calcBound d t < AbcVojtaHyperbolicity.tower 2 (5 * 10 ^ 5 * 2 ^ d * (t + 2) - 1)
end AbcNumberFields.Three
