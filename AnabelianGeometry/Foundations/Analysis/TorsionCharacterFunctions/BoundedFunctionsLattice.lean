import Mathlib

noncomputable section
namespace PadicSections
namespace G
namespace Kal
variable (l : ℕ) [Fact l.Prime]
abbrev Kb : Type := PadicAlgCl l
abbrev Tor (T : Type) [AddCommGroup T] : Type := CommGroup.primaryComponent (AddChar T (Kb l)) l
variable {l} {T T' : Type} [AddCommGroup T] [AddCommGroup T']
def Bd (L : IntermediateField ℚ_[l] (Kb l)) (c : ℝ) (f : Tor l T → Kb l) : Prop :=
  ∀ m : ℕ, ∃ P : T →₀ Kb l, (∀ a, P a ∈ L ∧ ‖P a‖ ≤ c) ∧ ∀ t : Tor l T, t ^ l ^ m = 1 → f t = P.sum fun a x => x * t.1 a
def pb (φ : T →+ T') (ψ : Tor l T) (t : Tor l T') : Tor l T := ψ * ⟨t.1.compAddMonoidHom φ, by
    obtain ⟨k, hk⟩ := CommGroup.mem_primaryComponent.1 t.2
    exact CommGroup.mem_primaryComponent.2 ⟨k, by ext a; simpa using DFunLike.congr_fun hk (φ a)⟩⟩
def IsWeilNumberOfWeight (x : Kb l) (p : ℕ) (w : ℤ) : Prop := IsAlgebraic ℚ x ∧ ∀ z ∈ (minpoly ℚ x).rootSet ℂ, ‖z‖ ^ 2 = (p : ℝ) ^ w
def CharactersDeterminedByWeight (l : ℕ) [Fact l.Prime] {G : Type} [Group G] [TopologicalSpace G] (Fr : G → ℕ → Prop) : Prop :=
  (∀ g p, Fr g p → p.Prime) ∧ ∀ G' : Subgroup G, IsOpen (G' : Set G) → (∃ g ∈ G', ∃ p, Fr g p) ∧ ∃ (g₀ : G') (q : ℕ), 2 ≤ q ∧
    ∀ (ψ : G' →* Kb l) (L : IntermediateField ℚ_[l] (Kb l)), FiniteDimensional ℚ_[l] L → Continuous ψ → (∀ g, ψ g ∈ L) →
    ∀ w : ℤ, (∀ (g : G') p, Fr g p → IsWeilNumberOfWeight (ψ g) p w) → ∃ M : ℕ, 1 ≤ M ∧ ψ g₀ ^ (2 * M) = (q : Kb l) ^ (w * M)

end Kal
end G
end PadicSections
