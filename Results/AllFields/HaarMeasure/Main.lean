import AutomorphicForms.GeneralLinear.EveryPlace.Statement
import GaussianModel.ArthurParameters.Arithmetic.Completion

set_option autoImplicit false
namespace SectionsAndComplements.Close.SpecialLinearHaarMeasure
open NumberField IsDedekindDomain MeasureTheory Matrix

def Has (n : ℕ) (k : Type) [Field k] [TopologicalSpace k] : Prop :=
  ∃ ν : Measure (GeneralLinearGroup.det : GL (Fin n) k →* kˣ).ker, ν.IsHaarMeasure

def Result : Prop := ∀ n : ℕ,
  (∀ (F : Type) [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)), Has n (v.adicCompletion F)) ∧ Has n ℝ ∧ Has n ℂ

theorem has (n : ℕ) (k : Type) [Field k] [TopologicalSpace k] [IsTopologicalRing k] [T2Space k] [LocallyCompactSpace k] : Has n k := by
  have : LocallyCompactSpace (Matrix (Fin n) (Fin n) k) := inferInstanceAs (LocallyCompactSpace (Fin n → Fin n → k))
  have closed : IsClosed ((GeneralLinearGroup.det : GL (Fin n) k →* kˣ).ker : Set (GL (Fin n) k)) := by
    have : ((GeneralLinearGroup.det : GL (Fin n) k →* kˣ).ker : Set (GL (Fin n) k)) = {g | g.1.det = 1} :=
      Set.ext fun g => Units.ext_iff
    rw [this]
    exact isClosed_eq Units.continuous_val.matrix_det continuous_const
  have : LocallyCompactSpace (GeneralLinearGroup.det : GL (Fin n) k →* kˣ).ker := closed.locallyCompactSpace
  have : BorelSpace (GeneralLinearGroup.det : GL (Fin n) k →* kˣ).ker := ⟨rfl⟩
  exact ⟨Measure.haar, inferInstance⟩

theorem result : Result := fun n => ⟨fun _ _ _ _ => has n _, has n ℝ, has n ℂ⟩

end SectionsAndComplements.Close.SpecialLinearHaarMeasure
