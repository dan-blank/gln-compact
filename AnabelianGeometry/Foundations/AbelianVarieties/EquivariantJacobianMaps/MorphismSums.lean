import Mathlib
import ForMathlib.Compatibility.MemLp
import AnabelianGeometry.Foundations.AbelianVarieties.EquivariantJacobianMaps.Part01
import AnabelianGeometry.Foundations.AbelianVarieties.FamilyOfTwoForms.GenericPointData

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

section S

variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]

theorem hasThetaPullbackDatum_zero_map (hKtf : Ktf) {p : ℕ} (hp : p.Prime) (hU : IsUniversalDomain p k k Ω) {C : Cv k Ω} (hC : C.IsCurveModel)
    {h : ℕ} {T : ThetaVarietyData k Ω} (hT : T.IsThetaVariety p k h) (a : T.M) : HasThetaPullbackDatum C T (fun _ => 0) a 0 :=
  hKtf p k k Ω hp hU C hC h T hT _ (morphism_zero hT C) a (Or.inr ⟨0, fun _ => rfl⟩)

theorem pullbackClass_zsmul (hKtf : Ktf) {p : ℕ} (hp : p.Prime) (hU : IsUniversalDomain p k k Ω) {C : Cv k Ω} (hC : C.IsCurveModel)
    {h : ℕ} {T : ThetaVarietyData k Ω} (hT : T.IsThetaVariety p k h) {ψ : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T} (hψ : Mor k C T ψ) {a : T.M} {D : C.Dv}
    (hK : HasThetaPullbackDatum C T ψ a D) (m : ℤ) : HasThetaPullbackDatum C T (fun V => m • ψ V) a (m • D) := by
  rcases m with (_ | n) | n
  · have e : (fun V => ((Int.ofNat 0 : ℤ)) • ψ V) = fun _ => 0 := funext fun V => by simp
    rw [e]; simpa using hasThetaPullbackDatum_zero_map hKtf hp hU hC hT a
  · have := hasThetaPullbackDatum_nsmul₂ hp hU hC hT hψ hK (n + 1) (by omega)
    have e : (fun V => ((Int.ofNat (n + 1) : ℤ)) • ψ V) = fun V => (n + 1) • ψ V :=
      funext fun V => by
        simp only [Int.ofNat_eq_natCast]
        rw [natCast_zsmul]
    rw [e]; convert this using 1; skip
  · have := hasThetaPullbackDatum_neg_nsmul hp hU hC hT hψ hK (n + 1) (by omega)
    have e : (fun V => (Int.negSucc n) • ψ V) = fun V => (-((n + 1 : ℕ) : ℤ)) • ψ V :=
      funext fun V => by rw [Int.negSucc_eq]; push_cast; ring_nf
    rw [e]; convert this using 1
    rw [Int.negSucc_eq, neg_smul, ← natCast_zsmul]; push_cast; ring_nf

end S

end PadicSections.G.Mv
