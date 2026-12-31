import AnabelianGeometry.Foundations.Adeles.FunctionFieldIdeles.HeckeCharacters
import AnabelianGeometry.Foundations.Valuations.ConstantExtensionPlaces.ResidueFieldEmbeddings
import AnabelianGeometry.Foundations.Adeles.NonabelianHondaTate.GroupData
import AnabelianGeometry.Foundations.FundamentalGroups.ProSigmaLevels.IntermediateConstants
import AnabelianGeometry.Foundations.Valuations.TowerPlaces.ValuationExtension

namespace PadicSections
namespace G

open Classical B ProSigmaTower FunctionFieldLFunctionRoots

section
variable {K K' : Type} [Field K] [Field K'] [Algebra K K']

def valuationSubringMapOver (O : ValuationSubring K) (O' : ValuationSubring K')
    (h : O'.comap (algebraMap K K') = O) : O →+* O' :=
  ((algebraMap K K').comp O.subtype).codRestrict O' fun a =>
    ValuationSubring.mem_comap.mp (show (a : K) ∈ O'.comap (algebraMap K K') by rw [h]; exact a.2)

theorem valuationSubringMapOver_val (O : ValuationSubring K) (O' : ValuationSubring K')
    (h : O'.comap (algebraMap K K') = O) (a : O) :
    ((valuationSubringMapOver O O' h a : O') : K') = algebraMap K K' a := rfl

instance valuationSubringMapOver_loc (O : ValuationSubring K) (O' : ValuationSubring K')
    (h : O'.comap (algebraMap K K') = O) : IsLocalHom (valuationSubringMapOver O O' h) := by
  refine ⟨fun a ha => ?_⟩
  rw [ValuationSubring.valuation_eq_one_iff, valuationSubringMapOver_val] at ha
  have a0 : (a : K) ≠ 0 := by
    intro h0; rw [h0, map_zero, map_zero] at ha; exact zero_ne_one ha
  have h2 : (a : K)⁻¹ ∈ O'.comap (algebraMap K K') := by
    rw [ValuationSubring.mem_comap, ← ValuationSubring.valuation_le_one_iff, map_inv₀,
      map_inv₀, ha, inv_one]
  have h1 : (a : K)⁻¹ ∈ O := h ▸ h2
  refine ⟨⟨a, ⟨(a : K)⁻¹, h1⟩, Subtype.ext (mul_inv_cancel₀ a0), Subtype.ext (inv_mul_cancel₀ a0)⟩, rfl⟩

noncomputable def residueFieldMapOver₂ (O : ValuationSubring K) (O' : ValuationSubring K')
    (h : O'.comap (algebraMap K K') = O) :
    IsLocalRing.ResidueField O →+* IsLocalRing.ResidueField O' :=
  IsLocalRing.ResidueField.map (valuationSubringMapOver O O' h)

noncomputable def residueDegreeOver (O : ValuationSubring K) (O' : ValuationSubring K')
    (h : O'.comap (algebraMap K K') = O) : ℕ :=
  letI := (residueFieldMapOver₂ O O' h).toAlgebra
  Module.finrank (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField O')

end

end G
end PadicSections
