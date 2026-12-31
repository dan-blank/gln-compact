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
variable (l T) in
def BoundedTorsionFunctionSet : Set (Tor l T → Kb l) := {f | ∃ (L : IntermediateField ℚ_[l] (Kb l)) (c : ℝ), FiniteDimensional ℚ_[l] L ∧ Bd L c f}
variable (l T) in
def BoundedTorsionFunctionAlgebra : Subalgebra (Kb l) (Tor l T → Kb l) := Algebra.adjoin (Kb l) (BoundedTorsionFunctionSet l T)
def pb (φ : T →+ T') (ψ : Tor l T) (t : Tor l T') : Tor l T := ψ * ⟨t.1.compAddMonoidHom φ, by
    obtain ⟨k, hk⟩ := CommGroup.mem_primaryComponent.1 t.2
    exact CommGroup.mem_primaryComponent.2 ⟨k, by ext a; simpa using DFunLike.congr_fun hk (φ a)⟩⟩
def Ser (f : Tor l ℤ_[l] → Kb l) (F : PowerSeries (Kb l)) : Prop :=
  (∃ c : ℝ, ∀ n, ‖PowerSeries.coeff n F‖ ≤ c) ∧ ∀ t, HasSum (fun n => PowerSeries.coeff n F * (t.1 1 - 1) ^ n) (f t)
open Classical in
def cf (f : Tor l T → Kb l) (t : Tor l T) (e : T →+ ℤ_[l]) : PowerSeries (Kb l) :=
  if h : ∃ F, Ser (f ∘ pb e t) F then h.choose else 0
def cnt (Z : Set (Tor l T)) (m : ℕ) : ℕ := {t | t ∈ Z ∧ t ^ l ^ m = 1}.ncard
def Hyp (y : T) (z : Kb l) : Prop := (∃ e : T →+ ℤ_[l], e y = 1) ∧ ∃ m : ℕ, z ^ l ^ m = 1
def IsWeilNumberOfWeight (x : Kb l) (p : ℕ) (w : ℤ) : Prop := IsAlgebraic ℚ x ∧ ∀ z ∈ (minpoly ℚ x).rootSet ℂ, ‖z‖ ^ 2 = (p : ℝ) ^ w
def CharactersDeterminedByWeight (l : ℕ) [Fact l.Prime] {G : Type} [Group G] [TopologicalSpace G] (Fr : G → ℕ → Prop) : Prop :=
  (∀ g p, Fr g p → p.Prime) ∧ ∀ G' : Subgroup G, IsOpen (G' : Set G) → (∃ g ∈ G', ∃ p, Fr g p) ∧ ∃ (g₀ : G') (q : ℕ), 2 ≤ q ∧
    ∀ (ψ : G' →* Kb l) (L : IntermediateField ℚ_[l] (Kb l)), FiniteDimensional ℚ_[l] L → Continuous ψ → (∀ g, ψ g ∈ L) →
    ∀ w : ℤ, (∀ (g : G') p, Fr g p → IsWeilNumberOfWeight (ψ g) p w) → ∃ M : ℕ, 1 ≤ M ∧ ψ g₀ ^ (2 * M) = (q : Kb l) ^ (w * M)

def Up {l : ℕ} [Fact l.Prime] {T : Type} [AddCommGroup T] (P : Polynomial (BoundedTorsionFunctionAlgebra l T)) (t : Tor l (T × ℤ_[l])) : Kb l :=
  P.sum fun n a => a.1 (pb (AddMonoidHom.inl T ℤ_[l]) 1 t) * (t.1 (0, 1) - 1) ^ n
end Kal
end G
end PadicSections
