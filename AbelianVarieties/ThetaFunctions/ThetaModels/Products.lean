import AbelianVarieties.ThetaFunctions.AlgebraicTheta.Defs
import AbelianVarieties.ThetaFunctions.Computability.Primes
import AbelianVarieties.ThetaFunctions.GeometricPoints.Defs
import AbelianVarieties.ThetaFunctions.ThetaSeries.GaussianMajorant

namespace ConjugateThetaModels

open Five ThetaAlgebraization AnalyticThetaSeries.K Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ι → Type} [∀ i, Fintype (n i)]
  [∀ i, DecidableEq (n i)]

def prj (i : ι) : RationalVectorPair (Σ i, n i) →ₗ[ℚ] RationalVectorPair (n i) :=
  (LinearMap.funLeft ℚ ℚ (Sigma.mk i)).prodMap (LinearMap.funLeft ℚ ℚ (Sigma.mk i))

def glue (a : ∀ i, RationalVectorPair (n i)) : RationalVectorPair (Σ i, n i) := (fun x => (a x.1).1 x.2, fun x => (a x.1).2 x.2)

theorem theta_char_sum_eq_prod {k κ : Type} [Field k] {m : Type} [Fintype m] [DecidableEq m] {r : ℕ} {E : ℚ → k}
    {θ : RationalVectorPair m → k} (h : ThetaRelations₂ r E θ) (s : Finset κ) (t : κ → ℚ) :
    E (∑ i ∈ s, t i) = ∏ i ∈ s, E (t i) := by
  have h0 : E 0 = 1 := by
    have := h.add 0 1
    rw [zero_add, h.one] at this
    linear_combination this
  classical
  induction s using Finset.induction_on with
  | empty => simpa
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, h.add, ih]

omit [Fintype ι] [DecidableEq ι] [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)] in
theorem ext_of_prj_eq {a b : RationalVectorPair (Σ i, n i)} (h : ∀ i, prj i a = prj i b) : a = b :=
  congrArg glue (funext h)

def sigmaSumMap (U : ∀ i, RationalVectorPair (n i) →ₗ[ℚ] RationalVectorPair (n i)) : RationalVectorPair (Σ i, n i) →ₗ[ℚ] RationalVectorPair (Σ i, n i) where
  toFun a := glue fun i => U i (prj i a)
  map_add' a b := ext_of_prj_eq fun i => by rw [map_add]; exact (U i ∘ₗ prj i).map_add a b
  map_smul' c a := ext_of_prj_eq fun i => by rw [map_smul]; exact (U i ∘ₗ prj i).map_smul c a

end ConjugateThetaModels
