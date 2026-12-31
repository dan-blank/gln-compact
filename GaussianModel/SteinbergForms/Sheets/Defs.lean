import GaussianModel.SteinbergForms.Sheets.IntegralOperatorLimits
import GaussianModel.SteinbergForms.Sheets.Reduction
import GaussianModel.SteinbergForms.Leaf.RootsOfUnity
import GaussianModel.SteinbergRankThree.Labels.SlowlyVaryingFunctions
import GaussianModel.SteinbergRankThree.Adic.OrdinaryOperatorLaws
import GaussianModel.MaassForms.RichFields.IteratedUltraproduct

noncomputable section

namespace SteinbergForms.Sheets
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass RankTwoForms ValuedField Filter Topology SteinbergRankThree Polynomial
open SteinbergRankThree.Half (Cl Coef)
open SteinbergForms.Leaf (Roots)

variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] {k : ℕ} {ι : Type} [Finite ι]

def disc (k : ℕ) : Set Cl := {z | ‖z - 1‖ ^ (4 * ℓ ^ k) ≤ (ℓ : ℝ)⁻¹}

structure IsSlowPoly (k : ℕ) {α : σ → Type} [∀ i, Fintype (α i)] (m : ∀ i, Matrix (α i) (α i) Cl[X]) : Prop where
  coef : ∃ 𝕜 : Coef, ∀ i u v n, (m i u v).coeff n ∈ 𝕜
  degree : ∃ C : ℕ, ∀ᶠ i in σ.𝒰, ∀ u v, (m i u v).natDegree ≤ C * σ.N i
  integral : ∀ᶠ i in σ.𝒰, ∀ z ∈ disc k, ∀ u v, ‖(m i u v).eval z‖ ≤ 1
  slow : ∀ ε > 0, ∀ᶠ η in 𝓝[>] 0, ∀ z ∈ disc k, ordRank (onJets η z fun y i => (m i).map (eval y) - (m i).map (eval z)) ≤ ε

section
variable [AdicField σ K]

variable (K) in
def holo (k : ℕ) : Subring (Cl → Bop K) := .closure {a | (∃ c : Bop K, ‖c‖ ≤ 1 ∧ a = fun _ => c) ∨
  ∃ (α : σ → Type) (_ : ∀ i, Fintype (α i)) (R : Chart α) (m : _), IsSlowPoly k m ∧ a = fun z => ordOp K R fun i => (m i).map (eval z)}

variable (K) in
abbrev Form := ∀ k, holo K k

end

variable (K) in
structure Power (𝒦 : Ultrafilter ℕ) where
  free : (𝒦 : Filter ℕ) ≤ atTop
  J : Type
  inner : ℕ → Ultrafilter J
  V : ValuedPow (uiter 𝒦 inner) 1 K

variable {𝒦 : Ultrafilter ℕ} {P P' : Power K 𝒦}

def Power.Spread (P : Power K 𝒦) (y : ℕ × P.J → Roots Cl) (r : ℝ) : Prop := ∀ k x, ∀ᶠ j in P.inner k, r ≤ ‖y (k, j) - x‖

structure Fibre (P : Power K 𝒦) where
  pt : ℕ × P.J → Roots Cl
  small (i) : ‖pt i‖ ^ 2 ≤ (ℓ : ℝ)⁻¹
  spread : ∃ r > 0, P.Spread pt r

variable [AdicField σ K] {L : Lin} [World L] {Θ : Integers.Theta L} {Z : GaussianFoundations.Flow}

end SteinbergForms.Sheets
