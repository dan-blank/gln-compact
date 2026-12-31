import GaussianModel.FormsAsCovers.Correspondence.Hermite.NoSmallElements
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.GroupTheory.Index
import GaussianModel.Foundations.Main
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.Analysis.CStarAlgebra.Matrix

namespace FormsAsCovers.Close.Hermite
open GaussianFoundations Filter Topology FormsAsCovers.Close.Span
open GaussianFoundations.Ideles (DegOne)
open scoped Pointwise

variable {F : Type} [Field F] [NumberField F] {Y Z : Flow} {R : Recurrence F} {Fr : DegOne F → Z} {ε : ℝ} {A B : Set Z}

def ker (π : Z.Hom Y) : Subgroup Z := π.1.1.ker

@[simp] theorem mem_ker {π : Z.Hom Y} {z} : z ∈ ker π ↔ π z = 1 := .rfl

instance (π : Z.Hom Y) : (ker π).Normal := π.1.1.normal_ker

theorem pos_of_ker {π : Z.Hom Y} {z} (h : z ∈ ker π) : Z.pos z = 0 := by rw [← π.pos_map, mem_ker.1 h, Y.pos_one]

variable (R Fr) in
def Tight (A : Set Z) : Prop := ∀ ε > 0, ∃ s : Set Z, s.Finite ∧ ∀ x ∈ A, ∃ a ∈ s, a⁻¹ * x ∈ small R Fr ε

namespace Tight

theorem mono (h : Tight R Fr A) (s : B ⊆ A) : Tight R Fr B := fun ε p => (h ε p).imp fun _ => .imp_right fun h x m => h x (s m)

theorem mul (h : Tight R Fr A) (k : Tight R Fr B) : Tight R Fr (A * B) := fun ε p => by
  obtain ⟨s, f, h⟩ := h _ (half_pos p)
  obtain ⟨t, g, k⟩ := k _ (half_pos p)
  refine ⟨_, f.mul g, ?_⟩
  rintro _ ⟨x, m, y, n, rfl⟩
  obtain ⟨a, m, h⟩ := h x m
  obtain ⟨b, n, k⟩ := k y n
  exact ⟨_, Set.mul_mem_mul m n, by simpa [mul_assoc] using mul_small (conj_small h b⁻¹) k⟩

theorem inv (h : Tight R Fr A) : Tight R Fr A⁻¹ := fun ε p =>
  have ⟨_, f, h⟩ := h ε p
  ⟨_, f.inv, fun x m => have ⟨a, m, h⟩ := h x⁻¹ m; ⟨a⁻¹, by simpa, by simpa [mul_assoc] using conj_small (inv_small h) a⟩⟩

theorem finite (h : Tight R Fr A) {T : Subgroup Z} (sub : A ⊆ T) (p : 0 < ε) (gap : ∀ t ∈ T, t ∈ small R Fr ε → t ∈ fixingSubgroup₂ R Fr) :
    (QuotientGroup.mk' (fixingSubgroup₂ R Fr) '' A).Finite := by
  obtain ⟨s, f, h⟩ := h _ (half_pos p)
  refine (f.biUnion (t := fun a => QuotientGroup.mk' (fixingSubgroup₂ R Fr) '' {x ∈ A | a⁻¹ * x ∈ small R Fr (ε / 2)}) fun a _ => Set.Subsingleton.finite ?_).subset ?_
  · rintro _ ⟨x, m, rfl⟩ _ ⟨y, n, rfl⟩
    exact QuotientGroup.eq.2 (gap _ (mul_mem (inv_mem (sub m.1)) (sub n.1)) (by simpa [mul_assoc] using inv_mul_small R m.2 n.2))
  · rintro _ ⟨x, m, rfl⟩
    obtain ⟨a, n, k⟩ := h x m
    exact Set.mem_biUnion n ⟨x, ⟨m, k⟩, rfl⟩

theorem eventually (h : Tight R Fr A) (p : 0 < ε) : ∀ᶠ x in 𝓝 1, x ∈ A → x ∈ small R Fr ε := by
  obtain ⟨s, f, h⟩ := h _ (half_pos p)
  have (a : Z) : ∀ᶠ x in 𝓝 1, a⁻¹ * 1 ∉ small R Fr (ε / 2) → a⁻¹ * x ∉ small R Fr (ε / 2) := eventually_imp_distrib_left.2
    ((isCompact_small R).isClosed.isOpen_compl.preimage (continuous_const_mul a⁻¹)).eventually_mem
  filter_upwards [f.eventually_all.2 fun a _ => this a] with x k m
  obtain ⟨a, m, h⟩ := h x m
  simpa using inv_mul_small R (not_imp_not.1 (k a m) h) h

end Tight

variable (R) (c : IsChebotarev Fr)
include c

end FormsAsCovers.Close.Hermite
