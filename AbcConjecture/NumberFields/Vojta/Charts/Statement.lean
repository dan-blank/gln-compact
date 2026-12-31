module
public import AbcConjecture.NumberFields.Vojta.WeakDiscriminant.Statement

@[expose] public section

noncomputable section
namespace AbcNumberFields.V.Charts
open AbcVojtaHyperbolicity NumberField Height Real Module MvPolynomial

def onChart (P : Pair) (b : Fin (P.M + 1)) (p : MvPolynomial (Fin (P.M + 1)) ℤ) : P.K :=
  aeval (fun i => P.x i / P.x b) p

structure Cover (P : Pair) (m k : ℕ) {N : ℕ} (f : Fin N → P.K) where
  pieces : ℕ
  terms : ℕ
  chart : Fin pieces → Fin (P.M + 1)
  s : Fin pieces → MvPolynomial (Fin (P.M + 1)) ℤ
  r : Fin pieces → MvPolynomial (Fin (P.M + 1)) ℤ
  den : ℕ
  den_pos : 0 < den
  partition : ∀ b, ∑ t with chart t = b, onChart P b (r t * s t) = den
  c : Fin pieces → Fin N → Fin terms → MvPolynomial (Fin (P.M + 1)) ℤ
  u : Fin pieces → Fin terms → Fin m → Fin P.n → P.K
  expand : ∀ t i, onChart P (chart t) (s t) * (f i / P.x (chart t) ^ k) =
    ∑ a, onChart P (chart t) (c t i a) * ∏ l, P.logJacobian (u t a l)
  unit : ∀ t a l i, u t a l i ≠ 0 ∧ ∀ j, ∃ (n : ℕ) (p p' : MvPolynomial (Fin (P.M + 1)) ℤ),
    onChart P (chart t) (s t * P.g j ^ n) * u t a l i = onChart P (chart t) p ∧
    onChart P (chart t) (s t * P.g j ^ n) * (u t a l i)⁻¹ = onChart P (chart t) p'

structure Model {K : Type} [Field K] (P : Pair) (F : MvPolynomial (Fin (P.n + 2)) K) where
  ι : K →+* P.K
  z : Fin (P.n + 2) → P.K
  z_zero : z 0 = 1
  e : Fin (P.M + 1) → Fin (P.n + 2)
  γ : Fin (P.M + 1) → K
  e_zero : e 0 = 0
  x_eq : ∀ b, P.x b = ι (γ b) * z (e b)
  onto : ∀ i, ∃ b, e b = i
  const_mem : ∀ b c, ι c ∈ P.chart b
  empty : ∀ j, P.g j = 1
  generic : ∀ (d : ℕ) (p : MvPolynomial (Fin (P.n + 2)) K), p.IsHomogeneous d → (eval₂ ι z p = 0 ↔ F ∣ p)
  dual : ∀ i j : Fin P.n, P.der j (z i.succ.castSucc) = if i = j then 1 else 0

end AbcNumberFields.V.Charts
