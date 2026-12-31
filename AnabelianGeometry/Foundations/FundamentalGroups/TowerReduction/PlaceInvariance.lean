import Mathlib
import AnabelianGeometry.Foundations.Valuations.GaussRing.OfSpecialisationDatum

noncomputable section

namespace PadicSections
namespace G
namespace GaussRingStability

open SpecialisationDatum GenusZeroSpecialisation HR ReductionCompatibility₂ SpecialisationGaussRingMembership

variable {K : Type} [Field K] {l n : ℕ} {a : Fin n → Option (HE.Cl K)} {u : ValuationSubring (HE.Cl K)}

theorem gh_poly (gh : MarkedLineTower l a ≃+* MarkedLineTower l a) (g : HE.GK K) (hT : gh (tM l a) = tM l a)
    (hC : ∀ y, gh (cM l a y) = cM l a (g y)) (P : Polynomial (HE.Cl K)) :
    gh (algebraMap (RatFunc (HE.Cl K)) (MarkedLineTower l a) (algebraMap (Polynomial (HE.Cl K)) (RatFunc (HE.Cl K)) P)) =
      algebraMap (RatFunc (HE.Cl K)) (MarkedLineTower l a)
        (algebraMap (Polynomial (HE.Cl K)) (RatFunc (HE.Cl K)) (P.map (g : HE.Cl K →+* HE.Cl K))) := by
  have h := Polynomial.ringHom_ext
    (f := gh.toRingHom.comp ((algebraMap (RatFunc (HE.Cl K)) (MarkedLineTower l a)).comp
      (algebraMap (Polynomial (HE.Cl K)) (RatFunc (HE.Cl K)))))
    (g := ((algebraMap (RatFunc (HE.Cl K)) (MarkedLineTower l a)).comp
      (algebraMap (Polynomial (HE.Cl K)) (RatFunc (HE.Cl K)))).comp (Polynomial.mapRingHom (g : HE.Cl K →+* HE.Cl K)))
    (fun c => by
      have := hC c
      simp only [cM] at this
      simp only [RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_C, RatFunc.algebraMap_C,
        RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
      exact this)
    (by
      have := hT
      simp only [tM] at this
      simp [RatFunc.algebraMap_X, this])
  exact congrArg (fun φ => φ P) h

theorem gh_rat (gh : MarkedLineTower l a ≃+* MarkedLineTower l a) (g : HE.GK K) (hT : gh (tM l a) = tM l a)
    (hC : ∀ y, gh (cM l a y) = cM l a (g y)) (P Q : Polynomial (HE.Cl K)) :
    gh (algebraMap (RatFunc (HE.Cl K)) (MarkedLineTower l a) (algebraMap (Polynomial (HE.Cl K)) (RatFunc (HE.Cl K)) P /
      algebraMap (Polynomial (HE.Cl K)) (RatFunc (HE.Cl K)) Q)) =
      algebraMap (RatFunc (HE.Cl K)) (MarkedLineTower l a)
        (algebraMap (Polynomial (HE.Cl K)) (RatFunc (HE.Cl K)) (P.map (g : HE.Cl K →+* HE.Cl K)) /
          algebraMap (Polynomial (HE.Cl K)) (RatFunc (HE.Cl K)) (Q.map (g : HE.Cl K →+* HE.Cl K))) := by
  rw [map_div₀, map_div₀, gh_poly gh g hT hC, gh_poly gh g hT hC, map_div₀]

end GaussRingStability
end G
end PadicSections

namespace PadicSections
namespace G
namespace GaussRingStability

open SpecialisationDatum GenusZeroSpecialisation HR ReductionCompatibility₂ SpecialisationGaussRingMembership

variable {K : Type} [Field K] {l n : ℕ} {a : Fin n → Option (HE.Cl K)} {u : ValuationSubring (HE.Cl K)}

theorem key (D : Dat l a u) (gh : MarkedLineTower l a ≃+* MarkedLineTower l a) (g : HE.GK K) (hT : gh (tM l a) = tM l a)
    (hC : ∀ y, gh (cM l a y) = cM l a (g y)) (hu : ∀ c, g c ∈ u ↔ c ∈ u)
    (f : RatFunc (HE.Cl K)) (hf : f ∈ D.Ot) : gh (algebraMap (RatFunc (HE.Cl K)) (MarkedLineTower l a) f) ∈ D.w := by
  obtain ⟨F, G, ⟨i, hGi⟩, rfl⟩ := (mem_iff D f).1 hf
  rw [gh_rat gh g hT hC]
  apply algebraMap_mem_datum_of_mem_gaussRing D
  obtain ⟨F2, hF2⟩ := lift ((F.map u.subtype).map (g : HE.Cl K →+* HE.Cl K))
    (fun m => by simp only [Polynomial.coeff_map]; exact (hu _).2 (F.coeff m).2)
  obtain ⟨G2, hG2⟩ := lift ((G.map u.subtype).map (g : HE.Cl K →+* HE.Cl K))
    (fun m => by simp only [Polynomial.coeff_map]; exact (hu _).2 (G.coeff m).2)
  have hu2 : IsUnit (G2.coeff i) := by
    obtain ⟨v, hv⟩ := hGi
    have hc : ((G2.coeff i : u) : HE.Cl K) = g ((G.coeff i : u) : HE.Cl K) := by
      have := congrArg (fun q => q.coeff i) hG2
      simpa [Polynomial.coeff_map] using this
    have hm : g (((↑v⁻¹ : u) : HE.Cl K)) ∈ u := (hu _).2 (↑v⁻¹ : u).2
    refine IsUnit.of_mul_eq_one (⟨_, hm⟩ : u) (Subtype.ext ?_)
    show ((G2.coeff i : u) : HE.Cl K) * g (((↑v⁻¹ : u) : HE.Cl K)) = ((1 : u) : HE.Cl K)
    rw [hc, ← hv, ← map_mul, ← MulMemClass.coe_mul, Units.mul_inv]
    simp
  exact (mem_iff D _).2 ⟨F2, G2, ⟨i, hu2⟩, by rw [hF2, hG2]⟩

end GaussRingStability

open SpecialisationDatum GenusZeroSpecialisation HR ReductionCompatibility₂ SpecialisationGaussRingMembership GaussRingStability

end G
end PadicSections
