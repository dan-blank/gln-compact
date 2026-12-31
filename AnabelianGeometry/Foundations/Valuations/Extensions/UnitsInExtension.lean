import Mathlib
import AnabelianGeometry.Foundations.Assembly.FrobeniusModels.ModelExistence
import AnabelianGeometry.Foundations.Statements.DigitWordLemma.Defs

noncomputable section

namespace PadicSections
namespace G
namespace UnitValuationExtension

open KummerReductionSourceData

theorem comap_ne_top {K L : Type} [Field K] [Field L] [Algebra K L] [Algebra.IsIntegral K L]
    (v : ValuationSubring L) (hv : v ≠ ⊤) : v.comap (algebraMap K L) ≠ ⊤ := by
  intro h
  apply hv
  have hK : ∀ a : K, algebraMap K L a ∈ v := fun a => by
    rw [← ValuationSubring.mem_comap, h]; exact ValuationSubring.mem_top a
  refine eq_top_iff.mpr fun x _ => ?_
  let φ : K →+* v := (algebraMap K L).codRestrict v hK
  obtain ⟨p, hm, hp⟩ := Algebra.IsIntegral.isIntegral (R := K) x
  have hc : (algebraMap v L).comp φ = algebraMap K L := by ext; rfl
  have hi : IsIntegral v x := ⟨p.map φ, hm.map φ, by rw [Polynomial.eval₂_map, hc]; exact hp⟩
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi
  rw [← hy]; exact y.2

end UnitValuationExtension
end G
end PadicSections
