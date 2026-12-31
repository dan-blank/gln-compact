import AnabelianGeometry.Foundations.LFunctions.FunctionalEquation.HeckeStatements

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots
namespace LevelLFunctionRoots

class Lvl where
  Zs : ∀ (K : Type) [Field K], Set (ValuationSubring K)
  H : ∀ {l : ℕ} [Fact l.Prime] {ka K : Type} [Field ka] [Field K] [Algebra ka K], Finset (B.HPlace ka K) → (Ide ka K →* (PadicAlgCl l)ˣ) → Prop
  fz : ∀ {ka K : Type} [Field ka] [Field K] [Algebra ka K], Finset (B.HPlace ka K) → B.HDiv ka K
  gs : ∀ {l : ℕ} [Fact l.Prime] {ka K : Type} [Field ka] [Field K] [Algebra ka K], AddChar ka (PadicAlgCl l) → ((B.HPlace ka K → K) →ₗ[ka] ka) →
    (B.HPlace ka K → Kˣ) → B.HDiv ka K → (Ide ka K →* (PadicAlgCl l)ˣ) → Finset (B.HPlace ka K) → PadicAlgCl l
  sub : ∀ {l : ℕ} [Fact l.Prime] {ka K : Type} [Field ka] [Field K] [Algebra ka K] (M : Finset (B.HPlace ka K)) (ch : Ide ka K →* (PadicAlgCl l)ˣ), H M ch → ∀ v ∈ Zs K, ∃ x ∈ M, x.1 = v
  three : ∀ {l : ℕ} [Fact l.Prime] {ka K : Type} [Field ka] [Field K] [Algebra ka K] (M : Finset (B.HPlace ka K)) (ch : Ide ka K →* (PadicAlgCl l)ˣ), H M ch → 3 ≤ M.card
  cond : ∀ {l : ℕ} [Fact l.Prime] {ka K : Type} [Field ka] [Field K] [Algebra ka K] (M : Finset (B.HPlace ka K)) (ch : Ide ka K →* (PadicAlgCl l)ˣ), H M ch → H (HeckeConductorPlaces M ch) ch
  inv : ∀ {l : ℕ} [Fact l.Prime] {ka K : Type} [Field ka] [Field K] [Algebra ka K] (M : Finset (B.HPlace ka K)) (ch : Ide ka K →* (PadicAlgCl l)ˣ), H M ch → H M ch⁻¹
  pow : ∀ {l : ℕ} [Fact l.Prime] {ka K : Type} [Field ka] [Field K] [Algebra ka K] (M : Finset (B.HPlace ka K)) (ch : Ide ka K →* (PadicAlgCl l)ˣ), H M ch → ∀ k : ℕ, H M (ch ^ l ^ k)

variable [Lvl]

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

end LevelLFunctionRoots
end FunctionFieldLFunctionRoots
end G
end PadicSections
