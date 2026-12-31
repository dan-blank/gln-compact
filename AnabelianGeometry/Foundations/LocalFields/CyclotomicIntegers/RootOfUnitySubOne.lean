import Mathlib
import AnabelianGeometry.Foundations.LocalFields.CyclotomicIntegers.LocalRing

noncomputable section

namespace PadicSections
namespace G
namespace CyclotomicUniformizerCandidate

open VirtualEigenvalueFunctions₂ CyclotomicIntegersNorm CyclotomicIntegersUnits CyclotomicIntegersLocal

variable (l : ℕ) [Fact l.Prime]

theorem frob {R : Type*} [CommRing R] (hl : (l : R) = 0) (f : ℕ) :
    ∃ F : R →+* R, ∀ x, F x = x ^ (l ^ f) := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact ⟨RingHom.id R, fun x => Subsingleton.elim _ _⟩
  · have : CharP R l := (CharP.charP_iff_prime_eq_zero (Fact.out : l.Prime)).2 hl
    exact ⟨iterateFrobenius R l f, fun x => rfl⟩

def Dvd (N : ℕ) (p z : PadicAlgCl l) : Prop := ∃ y ∈ PadicCyclotomicIntegers l N, z = p * y

theorem natCast_mem (N n : ℕ) : (n : PadicAlgCl l) ∈ PadicCyclotomicIntegers l N := _root_.natCast_mem (PadicCyclotomicIntegers l N) n

theorem root_mem {N : ℕ} {x : PadicAlgCl l} (hx : x ^ N = 1) : x ∈ PadicCyclotomicIntegers l N :=
  Subring.subset_closure (Or.inr hx)

theorem norm_l_lt : ‖(l : PadicAlgCl l)‖ < 1 := by
  have h : ((l : ℚ_[l]) : PadicAlgCl l) = (l : PadicAlgCl l) := map_natCast _ l
  rw [← h, PadicAlgCl.norm_extends, Padic.norm_p]
  have : (1 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).one_lt
  exact inv_lt_one_of_one_lt₀ this

end CyclotomicUniformizerCandidate
end G
end PadicSections
