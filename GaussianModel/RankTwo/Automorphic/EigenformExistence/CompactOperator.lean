import GaussianModel.RankTwo.Automorphic.Vectors.Spectral.Smoothing

noncomputable section
namespace Automorphic.Existence
open NumberField MeasureTheory Topology GaussianFoundations.Ideles RankTwoForms.Statement ComplexConjugate Vectors
open Matrix.GeneralLinearGroup (map upperRightHom continuous_upperRightHom)
open scoped ContDiff Matrix.Norms.Operator Classical
variable {F : Type} [Field F] [NumberField F] {𝔫 : Ideal (𝓞 F)} {φ φ' : Fn F}

structure IsCusp (𝔫 : Ideal (𝓞 F)) (φ : Fn F) : Prop where
  left (γ : GL (Fin 2) F) (g) : φ (rationalToAdelicGL2 γ * g) = φ g
  central (z : Idele F) (g) : φ (diagonalGL z z * g) = φ g
  cuspidal (g) : constTerm φ g = 0
  right (g) {k} : k ∈ congruence 𝔫 → φ (g * k) = φ g

structure Keeps (𝔫 : Ideal (𝓞 F)) (T : Fn F →L[ℂ] Fn F) : Prop where
  cusp (φ : Fn F) : IsCusp 𝔫 φ → IsCusp 𝔫 (T φ)
  finite (v : Place F) (k : GAt v) (φ : Fn F) : T (rightBy (localGL v k) φ) = rightBy (localGL v k) (T φ)

theorem Keeps.comp {S T} (s : Keeps 𝔫 S) (t : Keeps 𝔫 T) : Keeps 𝔫 (S ∘L T) := ⟨fun _ e => s.1 _ (t.1 _ e), by simp [s.2, t.2]⟩

end Automorphic.Existence
