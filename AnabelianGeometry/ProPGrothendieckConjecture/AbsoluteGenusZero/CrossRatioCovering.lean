import AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CuspSteps

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero
open Multiplicative
open ProPGrothendieck.MeasureValuedCocycles (Pf)
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {r : ℕ} {P : Type} [Group P] [TopologicalSpace P] {S : CuspidalExtension.ProPSurfaceGroup p 0 r P} {O : Subgroup P} {a b c d a' b' : Cusp₂ S} {κ α : CuspidalAut S} {e : Cusp₂ S → ℤ_[p]} {ψ : P → ℤ_[p]}
variable (S) in
def AllLayersGenusZero : Prop := ∀ O, IsLayer₂ S O → IsGenusZeroSubgroup S O ∧ LayerProperties S O ∧ (∀ (a b : Cusp₂ S) n, ¬ SameCuspClass O a b → ∀ y ∈ sb O a b n, ps O a b y = p ^ n * ps (sb O a b n) a b y) ∧ ∀ κ : CuspidalAut S, IsLayer₂ S (CuspidalAut.mp κ O) ∧
  ∀ a b, (SameCuspClass (CuspidalAut.mp κ O) (κ.1.2.2 a) (κ.1.2.2 b) ↔ SameCuspClass O a b) ∧ (∀ y ∈ O, ps (CuspidalAut.mp κ O) (κ.1.2.2 a) (κ.1.2.2 b) (κ.1.1 y) = κ.1.2.1 * ps O a b y) ∧ ∀ n, CuspidalAut.mp κ (sb O a b n) = sb (CuspidalAut.mp κ O) (κ.1.2.2 a) (κ.1.2.2 b) n
theorem SameCuspClass.symm : SameCuspClass O a b → SameCuspClass O b a := fun ⟨y, m, e⟩ => ⟨y⁻¹, inv_mem m, by rw [e, inv_smul_smul]⟩
theorem SameCuspClass.trans : SameCuspClass O a b → SameCuspClass O b c → SameCuspClass O a c := fun ⟨y, m, e⟩ ⟨z, n, f⟩ => ⟨y * z, mul_mem m n, by rw [e, f, mul_smul]⟩
theorem SameCuspClass.mono {N : Subgroup P} (l : N ≤ O) : SameCuspClass N a b → SameCuspClass O a b := fun ⟨y, m, e⟩ => ⟨y, l m, e⟩
theorem ThreeDistinctCuspClasses.mono {N : Subgroup P} (l : N ≤ O) (h : ThreeDistinctCuspClasses O a b c) : ThreeDistinctCuspClasses N a b c := ⟨mt (.mono l) h.1, mt (.mono l) h.2.1, mt (.mono l) h.2.2⟩
theorem IsCuspCharacter.one (h : IsCuspCharacter O e ψ) : ψ 1 = 0 := by simpa using h.2.1 1 O.one_mem 1 O.one_mem
theorem IsCuspCharacter.inv (h : IsCuspCharacter O e ψ) {y} (m : y ∈ O) : ψ y⁻¹ = -ψ y := eq_neg_of_add_eq_zero_left (by rw [← h.2.1 _ (inv_mem m) _ m, inv_mul_cancel, h.one])
section
variable (k : LayerProperties S O)
include k
theorem LayerProperties.gm (a : Cusp₂ S) : gn O a ∈ O := by obtain ⟨n, h, m, -⟩ := k.cusp a; exact h ▸ (m _).2 dvd_rfl
end
variable (H : AllLayersGenusZero S) (l : IsLayer₂ S O) {k : Type} [Field k] {u : Subgroup P → Cusp₂ S → k} {ζ : ℕ → k}
include H
include l
end ProPGrothendieck.AbsoluteGenusZero
