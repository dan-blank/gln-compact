import AnabelianGeometry.Foundations.Statements.Tripod.Main

namespace PadicSections
namespace G
namespace PuncturedLineSections

open B Polynomial

def IsBaseFieldConstant (k : Type) {Ω : Type} [Field k] [Field Ω] [Algebra k Ω] (x : Ω) : Prop := x ∈ (algebraMap k Ω).range
def Ind (k : Type) {Ω : Type} [Field k] [Field Ω] [Algebra k Ω] (g h : Ω) : Prop := g ≠ 0 ∧ h ≠ 0 ∧ ∀ a b : ℤ, IsBaseFieldConstant k (g ^ a * h ^ b) → a = 0 ∧ b = 0
structure Pos (l : ℕ) [Fact l.Prime] (k Ω M V : Type) [Field k] [Field Ω] [Algebra k Ω] [Field M] [Algebra Ω M] [AddCommGroup V] [Module ℚ_[l] V] where
  U : Set M
  cl : M → V
  grp : (0 : M) ∉ U ∧ (∀ c : Ω, c ≠ 0 → algebraMap Ω M c ∈ U) ∧ ∀ x ∈ U, x⁻¹ ∈ U ∧ ∀ y ∈ U, x * y ∈ U ∧ cl (x * y) = cl x + cl y
  con : ∀ c : Ω, c ≠ 0 → IsBaseFieldConstant k c → cl (algebraMap Ω M c) = 0
  ind : ∀ (n : ℕ) (f : Fin n → Ω) (a : Fin n → ℚ_[l]) (lam : ℚ_[l] →ₗ[ℚ] ℚ) (m : Fin n → ℤ), (∀ i, f i ≠ 0 ∧ lam (a i) = (m i : ℚ)) →
    ∑ i, a i • cl (algebraMap Ω M (f i)) = 0 → IsBaseFieldConstant k (∏ i, f i ^ m i)
  rt : ∀ y ∈ U, ∀ e : ℕ, (∃ y' ∈ U, y' ^ l ^ e = y) ∧ ∀ c : Ω, y ^ l ^ e - algebraMap Ω M c ^ l ^ e ∈ U → y - algebraMap Ω M c ∈ U
section
variable {l : ℕ} [Fact l.Prime] {k Ω M V : Type} [Field k] [Field Ω] [Algebra k Ω] [Field M] [Algebra Ω M] [AddCommGroup V] [Module ℚ_[l] V] (D : Pos l k Ω M V)
def Pos.br (c : Ω) : V := D.cl (algebraMap Ω M c)
def Pos.G (y : M) (ρ : ℤ_[l]ˣ) (h : Ω) : Prop := ¬ IsBaseFieldConstant k h ∧ ∀ (e : ℕ) (y' : M), y' ^ l ^ e = y → ∃ H : Ω, H ^ l ^ e = h ∧ D.cl y' = ((ρ : ℤ_[l]) : ℚ_[l]) • D.br H ∧
  ∀ η : Ω, η ^ l ^ e = 1 → D.cl (y' - algebraMap Ω M (η ^ (ρ : ℤ_[l]).appr e)) = ((ρ : ℤ_[l]) : ℚ_[l]) • D.br (H - η)
def Pos.be (z : M) (t : Ω) : V := D.cl (z - algebraMap Ω M t)
end
end PuncturedLineSections
end G
end PadicSections
