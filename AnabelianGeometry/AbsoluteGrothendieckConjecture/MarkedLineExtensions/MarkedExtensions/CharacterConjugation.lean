import AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.Statement
import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter

namespace AbsoluteGrothendieck.LocalLinesDensityOne.MarkedExtensions
noncomputable section

section A
variable {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] {F : Subgroup E} {M : ℕ+}
  {l : E → ZMod M}

theorem isCharacterModOn_comp_conj [hn : F.Normal] (hl : IsCharacterModOn F M l) (e : E) : IsCharacterModOn F M (fun u => l (e * u * e⁻¹)) := by
  refine ⟨?_, fun u hu v hv => ?_⟩
  · have hc : Continuous (fun u : F => (⟨e * u * e⁻¹, hn.conj_mem _ u.2 e⟩ : F)) := by fun_prop
    exact hl.1.comp_continuous hc
  · rw [← hl.2 _ (hn.conj_mem _ hu e) _ (hn.conj_mem _ hv e)]
    group

end A

variable {k : Type} [Field k] {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {pr : E →* AbsGaloisGroup₂ k}

end
end AbsoluteGrothendieck.LocalLinesDensityOne.MarkedExtensions
