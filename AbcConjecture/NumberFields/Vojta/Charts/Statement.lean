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

def logNorm {F : Type} [Field F] [NumberField F] (w : FinitePlace F) : ℝ :=
  log (Ideal.absNorm w.maximalIdeal.asIdeal)

def MeetsAt (P : Pair) {F : Type} [Field F] [NumberField F] (y : Fin (P.M + 1) → F) (w : FinitePlace F) : Prop :=
  ∀ j, ∃ b, w (aeval y (P.g j)) < w (y b) ^ P.deg j

structure LocalBounds {F B ι κ μ : Type} [Field F] [NumberField F] {m : ℕ} (k R : ℕ) (y : κ → F) (x : μ → F)
    (J : B → F) (U : B → ι → F) (bad : FinitePlace F → Prop) (atInf : Fin m → InfinitePlace F → B)
    (atFin : Fin m → FinitePlace F → B) : Prop where
  infinite : ∀ (w : InfinitePlace F) i, w (y i) ≤ R * (⨆ b, w (x b)) ^ k * ∏ l, w (J (atInf l w))
  finite : ∀ (w : FinitePlace F) i, w (R : F) * w (y i) ≤ (⨆ b, w (x b)) ^ k * ∏ l, w (J (atFin l w))
  unit : ∀ w : FinitePlace F, w (R : F) = 1 → ¬ bad w → ∀ l i, w (U (atFin l w) i) = 1

def SumOverPlaces : Prop := ∀ (F B ι κ μ : Type) [Field F] [NumberField F] [Fintype B] [Fintype ι] [Fintype κ]
  [Fintype μ] (m k R : ℕ) (y : κ → F) (x : μ → F) (J : B → F) (U : B → ι → F) (bad : FinitePlace F → Prop)
  (atInf : Fin m → InfinitePlace F → B) (atFin : Fin m → FinitePlace F → B), 0 < R → y ≠ 0 → x ≠ 0 →
  (∀ a, J a ≠ 0) → (∀ a i, U a i ≠ 0) → {w | bad w}.Finite → LocalBounds k R y x J U bad atInf atFin →
  logHeight y ≤ k * logHeight x + ∑ l, frameSum J U (atInf l) (atFin l) + m * (∑ᶠ (w) (_ : bad w), logNorm w) +
    (m + 2) * finrank ℚ F * log R

def CountOverPlaces : Prop := ∀ (P : Pair) (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F),
  P.truncCount y = (∑ᶠ (w) (_ : MeetsAt P y w), logNorm w) / finrank ℚ F ∧ 0 ≤ P.truncCount y ∧
    ((∃ j, aeval y (P.g j) ≠ 0) → {w | MeetsAt P y w}.Finite)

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
