import AnabelianGeometry.Foundations.Curves.FrobeniusSlopes.Model
import AnabelianGeometry.Foundations.GaloisRepresentations.UnitRoots.Part03
import AnabelianGeometry.Foundations.Statements.UnitRootCharacters.Part06

noncomputable section
open scoped Classical
namespace PadicSections
namespace G
namespace FrobeniusSlopes
open FunctionFieldLFunctionRoots FunctionFieldLFunctionRoots₂

def E1 : Prop := ∀ (I R : Type) [CommRing R] (dg : I → ℕ) (α β u v : I → R), EulerProductAndPowerSums.Adm dg → ∀ (S : ((I →₀ ℕ) → R) → PowerSeries R) (T : (I → R) → (ℕ → R) → PowerSeries R),
  (∀ F n, PowerSeries.coeff n (S F) = ∑ᶠ D ∈ {D : I →₀ ℕ | (D.sum fun i m => m * dg i) = n}, (D.prod fun i m => AffineCurveCorrespondences.hs (α i + β i) (α i * β i) m) * F D) →
  (∀ w a n, PowerSeries.coeff n (T w a) = ∑ᶠ (i : I) (_ : 0 < n ∧ dg i ∣ n), a (n / dg i) * (α i ^ (n / dg i) + β i ^ (n / dg i)) * w i) →
  (S fun D => D.sum fun i m => m * u i) = S 1 * T u 1 ∧ (S fun D => (D.sum fun i m => m * u i) * D.sum fun i m => m * v i) = S 1 * (T u 1 * T v 1 + T (u * v) Nat.cast)
end FrobeniusSlopes
end G
end PadicSections
