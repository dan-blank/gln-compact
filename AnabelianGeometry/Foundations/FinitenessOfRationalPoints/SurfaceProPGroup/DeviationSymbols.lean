import AnabelianGeometry.Foundations.FilteredGroupCocycles.ProPPresentation
import AnabelianGeometry.Foundations.FinitenessOfRationalPoints.RankThreeCocycle.LeadingPartWeightBound

set_option linter.unusedSectionVars false

namespace PadicSections
namespace B
namespace DeviationSymbols

section Sym
variable {p : ℕ} [Fact p.Prime] {w r : ℕ} {Λ : WeightedWordData p w} {F : Type} [Group F]
  (Φ : WordSymbolFiltration Λ r F)

theorem mem_w (f : F) : f ∈ Φ.S w := by rw [Φ.top]; exact Subgroup.mem_top _

theorem sg_mem_Fil_of_mem_deeper_level {m m' : ℕ} (hm : w ≤ m) (hm' : m + r ≤ m') {y : F} (hy : y ∈ Φ.S m') :
    Φ.sg m y ∈ Fil p Λ.wt (m + r) :=
  (Φ.auxiliary_compat m (m + r) hm (Nat.le_add_right m r) le_rfl y (Φ.anti (by omega) hy)).2
    (Φ.anti hm' hy)

theorem symbol_one_mem_fil {m : ℕ} (hm : w ≤ m) : Φ.sg m 1 ∈ Fil p Λ.wt (m + r) :=
  sg_mem_Fil_of_mem_deeper_level Φ hm le_rfl (Subgroup.one_mem _)

theorem symbol_inv_add_mem_fil {m : ℕ} (hm : w ≤ m) {y : F} (hy : y ∈ Φ.S m) :
    Φ.sg m y⁻¹ + Φ.sg m y ∈ Fil p Λ.wt (m + r) := by
  have h := Φ.symbolMul m hm y hy y⁻¹ (inv_mem hy)
  rw [mul_inv_cancel] at h
  have := AddSubgroup.sub_mem _ (symbol_one_mem_fil Φ hm) h
  convert this using 1; abel

end Sym

section D
variable {p : ℕ} [Fact p.Prime] {w : ℕ} {Λ : WeightedWordData p w}

noncomputable def LeadingPartOperator (der : Matrix Λ.E Λ.E ℤ → WordCombination₃ Λ.E →+ WordCombination₃ Λ.E) (v j : ℕ)
    (M : Matrix Λ.E Λ.E ℤ) (u : Fin 3 → ℤ) (f : WordCombination₃ Λ.E) : WordCombination₃ Λ.E :=
  (p : ℤ) ^ v • der M f + (p : ℤ) ^ j • wordBracket₂ Λ.x u f

variable (der : Matrix Λ.E Λ.E ℤ → WordCombination₃ Λ.E →+ WordCombination₃ Λ.E)

theorem der_zero (hsmul : ∀ (c : ℤ) M f, der (c • M) f = c • der M f) (f : WordCombination₃ Λ.E) :
    der 0 f = 0 := by
  have := hsmul 0 0 f
  rwa [zero_smul, zero_smul] at this

end D


section QPs
variable {p : ℕ} [Fact p.Prime] {w r : ℕ} {Λ : WeightedWordData p w} {F : Type} [Group F]
  (Φ : WordSymbolFiltration Λ r F) (gen : Λ.E → F) (der : Matrix Λ.E Λ.E ℤ → WordCombination₃ Λ.E →+ WordCombination₃ Λ.E)

def HasLeadingPart (v j : ℕ) (φ : MulAut F) (u : Fin 3 → ℤ) (M : Matrix Λ.E Λ.E ℤ) : Prop :=
  ∀ a, (gen a)⁻¹ * φ (gen a) ∈ Φ.S (w + v) ∧
    Φ.sg (w + v) ((gen a)⁻¹ * φ (gen a)) - LeadingPartOperator der v j M u (Finsupp.single [a] 1) ∈
      Fil p Λ.wt (w + v + r)

def ActCl [TopologicalSpace F] : Prop :=
  ∀ φ : MulAut F, Continuous φ → ∀ (v j : ℕ) (u : Fin 3 → ℤ) (M : Matrix Λ.E Λ.E ℤ),
    r ≤ v → v ≤ w + j → HasLeadingPart Φ gen der v j φ u M →
    ∀ m, w ≤ m → ∀ f ∈ Φ.S m, f⁻¹ * φ f ∈ Φ.S (m + v) ∧
      Φ.sg (m + v) (f⁻¹ * φ f) - LeadingPartOperator der v j M u (Φ.sg m f) ∈ Fil p Λ.wt (m + v + r)

end QPs

end DeviationSymbols
end B
end PadicSections
