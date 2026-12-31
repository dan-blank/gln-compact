import AnabelianGeometry.Foundations.FinitenessOfRationalPoints.RankThreeCocycle.BracketWeights

namespace PadicSections
namespace B
namespace DigitInduction

open scoped commutatorElement

section Grp
variable {p w₁ r : ℕ} {Λ : WeightedWordData p w₁} {F : Type} [Group F] (Φ : WordSymbolFiltration Λ r F)

variable {δ : WordDerivationPair Λ r} {v j : ℕ} {G : Type} [Group G] {α : G →* MulAut F}

theorem conj (s : PencilAction Φ δ v j G α) (c : G → F) (g : G) (m N : ℕ) (hNm : m + v = N)
    (hm : w₁ ≤ m) (f : F) (hf : f ∈ Φ.S m) (hc : c g ∈ Φ.S N) :
    tw α c f g ∈ Φ.S N ∧ Φ.sg N (tw α c f g) -
      (Φ.sg N (c g) + δ.D v j (s.u g) (s.a g) (Φ.sg m f)) ∈ Fil p Λ.wt (N + r) := by
  subst hNm
  have hN : w₁ ≤ m + v := by omega
  set x := c g with hx
  have hz : ⁅x⁻¹, f⁻¹⁆ ∈ Φ.S (m + v + r) := by
    have h0 := Φ.comm (m + v) (Subgroup.commutator_mem_commutator (Subgroup.mem_top f⁻¹)
      (Subgroup.inv_mem _ hc))
    rw [← commutatorElement_inv]
    exact Subgroup.inv_mem _ h0
  have hzN : ⁅x⁻¹, f⁻¹⁆ ∈ Φ.S (m + v) := Φ.anti (by omega) hz
  obtain ⟨hd, hdD⟩ := s.act g m hm f hf
  have htw : tw α c f g = x * ⁅x⁻¹, f⁻¹⁆ * dev α g f := by
    simp only [tw, dev, commutatorElement_def, hx]; group
  have hxz : x * ⁅x⁻¹, f⁻¹⁆ ∈ Φ.S (m + v) := Subgroup.mul_mem _ hc hzN
  refine ⟨by rw [htw]; exact Subgroup.mul_mem _ hxz hd, ?_⟩
  rw [htw]
  have e1 := Φ.symbolMul (m + v) hN _ hxz _ hd
  have e2 := Φ.symbolMul (m + v) hN _ hc _ hzN
  have e3 := (Φ.auxiliary_compat (m + v) (m + v + r) hN (by omega) le_rfl _ hzN).2 hz
  have := AddSubgroup.add_mem _ (AddSubgroup.add_mem _ (AddSubgroup.add_mem _ e1 e2) e3) hdD
  convert this using 1
  abel

end Grp

end DigitInduction
end B
end PadicSections
