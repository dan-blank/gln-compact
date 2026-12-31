import Mathlib
import AnabelianGeometry.Foundations.Curves.ConverseTheorem.SUnits
import AnabelianGeometry.Foundations.FundamentalGroups.GenusZeroTame.Statement
import AnabelianGeometry.Foundations.GaloisRepresentations.Unipotence.InertiaFrobenius
import AnabelianGeometry.Foundations.FundamentalGroups.AdditiveRelation.InfiniteConstants
import AnabelianGeometry.Foundations.ClassFieldTheory.Reciprocity.PrincipalDivisorDegree
import AnabelianGeometry.Foundations.GaloisRepresentations.Unipotence.ConjugacyOfPlaces
import AnabelianGeometry.Foundations.FieldTheory.FrobeniusLimit.FinitelyManyZeros

noncomputable section

namespace PadicSections
namespace G
namespace CapGL1AConvA

theorem top_of_comap_top {F L : Type} [Field F] [Field L] [Algebra F L] [Algebra.IsAlgebraic F L]
    (A : ValuationSubring L) (h : A.comap (algebraMap F L) = ⊤) : A = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have hF : ∀ c : F, algebraMap F L c ∈ A := fun c => by
    have : c ∈ A.comap (algebraMap F L) := by rw [h]; exact ValuationSubring.mem_top _
    exact this
  have hx : IsIntegral F x := (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  let _ : Algebra F A := ((algebraMap F L).codRestrict A.toSubring hF).toAlgebra
  have : IsScalarTower F A L := IsScalarTower.of_algebraMap_eq (fun c => rfl)
  have hxA : IsIntegral A x := hx.tower_top
  obtain ⟨y, hy⟩ := (IsIntegrallyClosed.isIntegral_iff (R := A) (K := L)).1 hxA
  rw [← hy]
  exact y.2

theorem below_ne_top {C : Type} [Field C] (w : ValuationSubring (HE.Cl C)) (hw : w ≠ ⊤) :
    HE.below w ≠ ⊤ := fun h => hw (top_of_comap_top w h)

theorem const_mem {ka K : Type} [Field ka] [Finite ka] [Field K] [Algebra ka K]
    (s : ValuationSubring K) (c : ka) : algebraMap ka K c ∈ s := by
  let _ : Fintype ka := Fintype.ofFinite ka
  set x := algebraMap ka K c
  have hx : x ^ Fintype.card ka = x := by
    simp only [x, ← map_pow, FiniteField.pow_card]
  by_cases h0 : x = 0
  · rw [h0]; exact s.zero_mem
  have hn : 1 ≤ Fintype.card ka - 1 := by
    have := Fintype.one_lt_card (α := ka); omega
  have hx1 : x ^ (Fintype.card ka - 1) = 1 := by
    have hc : Fintype.card ka = (Fintype.card ka - 1) + 1 := by omega
    rw [hc, pow_succ] at hx
    exact (mul_eq_right₀ h0).1 hx
  rcases s.mem_or_inv_mem x with h | h
  · exact h
  · have : x = (x⁻¹) ^ (Fintype.card ka - 1 - 1) := by
      have hc : Fintype.card ka - 1 = (Fintype.card ka - 1 - 1) + 1 := by omega
      rw [inv_pow]
      have : x ^ (Fintype.card ka - 1 - 1) * x = 1 := by rw [← pow_succ, ← hc, hx1]
      field_simp
      linear_combination this
    rw [this]; exact s.pow_mem h _

theorem exists_frob {p : ℕ} (hp : p.Prime) {ka K : Type} [Field ka] [Finite ka] [CharP ka p] [Field K]
    [Algebra ka K] (hK : B.IsFunField ka K) (w : ValuationSubring (HE.Cl K)) (hw : w ≠ ⊤) :
    ∃ F : HE.GK K, HE.FrobAt F w := by
  let x : B.HPlace ka K := ⟨HE.below w, fun c => const_mem _ c, below_ne_top w hw⟩
  obtain ⟨w0, hb0, hF0⟩ := FunctionFieldLFunctionRoots.isFrobeniusOverPlace_chosenFrobenius (ka := ka) hp hK x
  obtain ⟨g, hg⟩ := InfinitelyManyPlacesLemmas.conj w0 w hb0
  exact ⟨g * FunctionFieldLFunctionRoots.frX x * g⁻¹, hg ▸ PuncturedLineFrobeniusOrbits.frobAt_conj₂ g hF0⟩

end CapGL1AConvA
end G
end PadicSections
