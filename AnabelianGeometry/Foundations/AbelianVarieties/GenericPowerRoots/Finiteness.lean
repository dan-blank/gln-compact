import Mathlib
import AnabelianGeometry.Foundations.AbelianVarieties.GenericPowerRoots.StatementModuloLattice
import AnabelianGeometry.Foundations.Assembly.ThetaFunctions.Products

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem galois_smul_nsmul_comm {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (T : ThetaVarietyData K Ω) (σ : Ω ≃ₐ[K] Ω)
    (n : ℕ) (x : T.M) : σ • (n • x) = n • (σ • x) := by
  simpa using map_nsmul (DistribSMul.toAddMonoidHom T.M σ) n x

theorem morphismAlongMultiple_holds : MorphismAlongMultiple := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC h T hT π hπ n V y hy
  have h0 : π V = ZarhinThetaJacobians.cl T (Quotient.out (π V)) := (Quotient.out_eq' (π V)).symm
  set y₀ := Quotient.out (π V) with hy₀
  have hl : y - n • y₀ ∈ T.Λ := by
    have : ZarhinThetaJacobians.cl T y = ZarhinThetaJacobians.cl T (n • y₀) := by
      rw [← hy]
      show n • π V = _
      rw [h0]
      rfl
    exact QuotientAddGroup.eq_iff_sub_mem.1 this
  obtain ⟨hfl, hσ, hred⟩ := hπ V y₀ h0
  refine ⟨?_, ?_, ?_⟩
  · have e : y = n • y₀ + (y - n • y₀) := by abel
    calc T.fl y = T.fl (n • y₀ + (y - n • y₀)) := by rw [← e]
      _ ≤ T.fl (n • y₀) ⊔ T.fl (y - n • y₀) := PointFieldGenericSum.pointField_add_le hT _ _
      _ ≤ C.ptF (k0 K k Ω) V := sup_le ((PointFieldGenericSum.pointField_nsmul_le₂ hT y₀ n).trans hfl)
          (by rw [hT.o5c _ hl]; exact bot_le)
  · intro σ hσk
    show n • π (C.gp σ V) = _
    rw [hσ σ hσk]
    show ZarhinThetaJacobians.cl T (n • (σ • y₀)) = _
    apply QuotientAddGroup.eq_iff_sub_mem.2
    have hσl := (hT.o4 σ).1 _ hl
    have : n • σ • y₀ - σ • y = -(σ • (y - n • y₀)) := by
      rw [smul_sub, galois_smul_nsmul_comm]; abel
    rw [this]
    exact T.Λ.neg_mem hσl
  · intro s u rd rp hs hRj
    show n • π (rp V) = _
    rw [hred s u rd rp hs hRj]
    show ZarhinThetaJacobians.cl T (n • T.red s y₀) = _
    apply QuotientAddGroup.eq_iff_sub_mem.2
    have hrl := (hT.o8 s hs).1 _ hl
    have : n • T.red s y₀ - T.red s y = -(T.red s (y - n • y₀)) := by
      rw [map_sub, map_nsmul]; abel
    rw [this]
    exact T.Λ.neg_mem hrl

end PadicSections.G.Mv
