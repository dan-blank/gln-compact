import ArtinConjecture.GaloisFields.LFunctions.LocalContinuation.RootContinuity
set_option autoImplicit false
open NumberField Filter Complex
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.LocalFactorLogarithmicSeries
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open ArtinGalois.AutomorphicHeckeAnalysis.FamilyMeanLocalValue

variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}

theorem mem_atoms (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) {m : ℕ} (π : Fin m → (base T).Form) (w : RamanujanSelberg.Pl k)
    (x : ℂ × Bool × Fin m) (hx : x ∈ atoms T π w) :
    ∃ f : (base T).Form, (f = (base T).star (π x.2.2) ∨ f = π x.2.2) ∧ x.1 ∈ roots f.out.1 w := by
  unfold atoms at hx
  rcases Multiset.mem_add.1 hx with h | h
  · obtain ⟨j, -, hj⟩ := Multiset.mem_bind.1 h
    obtain ⟨β, hβ, rfl⟩ := Multiset.mem_map.1 hj
    exact ⟨_, Or.inl rfl, hβ⟩
  · obtain ⟨j, -, hj⟩ := Multiset.mem_bind.1 h
    obtain ⟨β, hβ, rfl⟩ := Multiset.mem_map.1 hj
    exact ⟨_, Or.inr rfl, hβ⟩

def HasProductRepresentation {B : Base} (W : TowerWithFamilies B) (ϑ : ℝ) (v : B.V) {m : ℕ} (π : Fin m → B.Form) (M : ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (cF : (Fin m → ℝ) → ι → ℂ) (κ : ι → ℂ) (σ : ι → Bool),
    (∀ t u, |u.re| < ϑ / 8 → LocalExponentialFactor v (DualShiftDifference W π t u) = SignedFactorProduct (cF t) κ σ u) ∧ (∀ k, σ k = false → κ k ≠ 0) ∧
    (∀ t (u : ℂ), |u.re| < ϑ / 8 → DenominatorFactorProduct (cF t) κ σ u ≠ 0) ∧ (∀ t, NumeratorFactorProduct (cF t) κ σ M ≠ 0 ∧ DenominatorFactorProduct (cF t) κ σ M ≠ 0) ∧
    (∀ k, Continuous fun t => cF t k)

theorem rep_S (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (Tw : Tower2 k) (n : ℕ) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (ϑ M : ℝ) {m : ℕ}
    (π : Fin m → (base T).Form) (v : (base T).V) (hvS : v ∈ (W0 T Tw n gc).S) :
    HasProductRepresentation (W0 T Tw n gc) ϑ v π M := by
  refine ⟨PEmpty, inferInstance, fun _ k => k.elim, fun k => k.elim, fun k => k.elim, ?_, fun k => k.elim, ?_, ?_,
    fun k => k.elim⟩
  · intro t u _; rw [localExponentialFactor_Ju_eq_one_of_mem_S T Tw n gc π t u v hvS]; simp [SignedFactorProduct]
  · intro t u _; simp [DenominatorFactorProduct]
  · intro t; simp [NumeratorFactorProduct, DenominatorFactorProduct]

theorem one_le_exp_log_mul_sub (Q : ℕ) (hQ : 1 < Q) (M ϑ : ℝ) (h : ϑ ≤ M) : 1 ≤ Real.exp (Real.log Q * (M - ϑ)) := by
  have hL : 0 < Real.log Q := Real.log_pos (by exact_mod_cast hQ)
  exact Real.one_le_exp (by nlinarith)

end ArtinGaloisProofs.LocalFactorLogarithmicSeries
