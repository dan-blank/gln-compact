import AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Statements.FilledCusp

noncomputable section
namespace ProPGrothendieck.CuspidalExtension
open Multiplicative NumberField ProPGrothendieck.MeasureValuedCocycles
def AddedCusp.Z {p : ℕ} [Fact p.Prime] {g n : ℕ} {B F E B' P E' : Type} [Group B] [TopologicalSpace B] [Group F] [TopologicalSpace F] [Group E] [TopologicalSpace E]
    [Group B'] [TopologicalSpace B'] [Group P] [TopologicalSpace P] [Group E'] [TopologicalSpace E'] {χ : B →* ℤ_[p]ˣ} {M : ProPGrothendieck.CuspidalExtension.Mx χ g n F E} {r : B' →* E}
    (A : AddedCusp M r P E') : Set B' := {x | r x = 1 ∧ ∃ e, A.N.π e = x ∧ A.f e = 1 ∧ ∀ q, Commute e (A.N.j q)}
def CuspDescentAlongSurjection : Prop := ∀ (p : ℕ) [Fact p.Prime] (g n : ℕ) (B F E B' P E' : Type) [Group B] [TopologicalSpace B] [Pf B] [Group F] [TopologicalSpace F] [Pf F] [Group E] [TopologicalSpace E] [Pf E]
  [Group B'] [TopologicalSpace B'] [Pf B'] [Group P] [TopologicalSpace P] [Pf P] [Group E'] [TopologicalSpace E'] [Pf E'] (χ : B →* ℤ_[p]ˣ) (M : Mx χ g n F E) (r : B' →* E) (A : AddedCusp M r P E'),
  2 < 2 * g + n → Continuous r → Function.Surjective r → (∀ x, r x = 1 → x ∈ A.Z) → ∃ (E'' : Type) (_ : Group E'') (_ : TopologicalSpace E'') (_ : Pf E''), Nonempty (AddedCusp M (MonoidHom.id E) P E'')
def KernelActsThroughProPGroup : Prop := ∀ (p : ℕ) [Fact p.Prime] (g n : ℕ) (B F E B' P E' : Type) [Group B] [TopologicalSpace B] [Pf B] [Group F] [TopologicalSpace F] [Pf F] [Group E] [TopologicalSpace E] [Pf E]
  [Group B'] [TopologicalSpace B'] [Pf B'] [Group P] [TopologicalSpace P] [Pf P] [Group E'] [TopologicalSpace E'] [Pf E'] (χ : B →* ℤ_[p]ˣ) (M : Mx χ g n F E) (r : B' →* E) (A : AddedCusp M r P E'),
  2 < 2 * g + n → Continuous χ → Continuous r → (∃ Z : Subgroup B', (Z : Set B') = A.Z ∧ Z.Normal ∧ IsClosed A.Z ∧
    ∀ V : Subgroup B', IsOpen (V : Set B') → Z ≤ V → ∃ a, V.relIndex r.ker = p ^ a) ∧
  ∀ x y, r x = 1 → ¬ IsOfFinOrder (χ (M.π (r y))) → (∀ (V : Subgroup B') (a : ℕ), IsOpen (V : Set B') → V.Normal → x ^ p ^ a ∈ V →
    y * x * y⁻¹ * (x ^ (PadicInt.toZModPow a (χ (M.π (r y)) : ℤ_[p])).val)⁻¹ ∈ V) → x ∈ A.Z
end ProPGrothendieck.CuspidalExtension
