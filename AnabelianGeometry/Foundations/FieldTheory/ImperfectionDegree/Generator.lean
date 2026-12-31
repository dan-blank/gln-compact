import Mathlib
import AnabelianGeometry.Foundations.FieldTheory.ImperfectionDegree.Part01
noncomputable section
open Classical Polynomial
namespace PadicSections.G.MvA3
namespace PthPowerFieldGenerator
open ImperfectionDegreePart01

variable {E : Type} [Field E] (p : ℕ) [hp : Fact p.Prime] [CharP E p]

theorem fd (K : Subfield E) (b : E) (hbK : b ∈ K)
    (hb : ∀ a ∈ K, a ∈ IntermediateField.adjoin (Kp p K) ({b} : Set E)) [FiniteDimensional K E] :
    FiniteDimensional (Pw (E := E) p) E := by
  set Q := Kp p K
  have hbp : b ^ p ∈ Q := ⟨⟨b, hbK⟩, by simp [frobenius_def]⟩
  obtain ⟨-, hfm⟩ := rk_small p Q b hbp
  let P' : IntermediateField Q E := (Pw p).toIntermediateField (fun x => imperfectionDegree_lemma1 p K x.2)
  let K' : IntermediateField Q E := K.toIntermediateField (fun x => kp_le p K x.2)
  have hK' : K' = IntermediateField.adjoin Q ({b} : Set E) := by
    apply le_antisymm
    · intro a ha; exact hb a ha
    · rw [IntermediateField.adjoin_le_iff]; intro x hx; rw [Set.mem_singleton_iff.1 hx]; exact hbK
  have h1 : FiniteDimensional Q K' := by rw [hK']; exact hfm
  have h2 : FiniteDimensional K' E := ‹FiniteDimensional K E›
  have h3 : FiniteDimensional Q E := FiniteDimensional.trans Q K' E
  have h4 : FiniteDimensional P' E := FiniteDimensional.right Q P' E
  exact h4

end PthPowerFieldGenerator
end PadicSections.G.MvA3
