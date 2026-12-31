import ArtinConjecture.GaloisFields.Families.FamilyBaseChange.PullbackOfPoint
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology
noncomputable section
namespace ArtinGaloisProofs.F9_one
open ArtinGalois.Fam

set_option maxHeartbeats 800000 in
theorem weightPoint_comp_pullback {B : Base} {D D' : Datum B} {c : Coef B} (L : DatumLiesOver D D') {χ : Arith D} {χ' : Arith D'}
    (hrel : ∀ g, (χ'.μ g.1 : DworkFamily.St.Ql B.p) * χ'.δ g.2 = χ.μ (L.ν g).1 * χ.δ (L.ν g).2)
    {fS : WeightDiamondIwasawaAlgebra D c →+* DworkFamily.St.Ql B.p} (h : EvSr χ fS) : EvSr χ' (fS.comp (L.sm c)) := by
  let φ : (WeightGroup D' × Dg D') →ₜ* (WeightGroup D × Dg D) := ⟨L.ν, L.cont⟩
  have hsm : ∀ x, L.sm c x = ArtinSoluble.Iwasawa.push c.O φ (ArtinSoluble.Iwasawa.mapCoeff _ (RingHom.id c.O) x) := fun _ => rfl
  obtain ⟨hh1, hh2, hh3⟩ := h
  refine ⟨fun o => ?_, fun g => ?_, fun k => ?_⟩
  · show fS (L.sm c (algebraMap c.O _ o)) = o
    rw [hsm, ArtinSoluble.Iwasawa.mapCoeff_id, AlgHom.commutes]
    exact hh1 o
  · show fS (L.sm c (ArtinSoluble.Iwasawa.of c.O g)) = _
    rw [hsm, ArtinSoluble.Iwasawa.mapCoeff_of, ArtinSoluble.Iwasawa.push_of, hrel g]
    exact hh2 (L.ν g)
  · have hk := hh3 k
    have hV := hk.choose_spec
    refine ⟨hk.choose.comap φ.toMonoidHom φ.continuous, fun x hx => ?_⟩
    have e1 : L.sm c x = ArtinSoluble.Iwasawa.push c.O φ x :=
      (hsm x).trans (congrArg (ArtinSoluble.Iwasawa.push c.O φ) (ArtinSoluble.Iwasawa.mapCoeff_id x))
    have e2 := ArtinSoluble.Iwasawa.proj_push (A := c.O) φ (hk.choose.comap φ.toMonoidHom φ.continuous) hk.choose
      (ArtinSoluble.Iwasawa.mem_of_mem_comap φ _) x
    have e3 := congrArg (ArtinSoluble.Iwasawa.levelMap c.O φ (hk.choose.comap φ.toMonoidHom φ.continuous) hk.choose
      (ArtinSoluble.Iwasawa.mem_of_mem_comap φ _)) hx
    have h1 : ArtinSoluble.Iwasawa.proj hk.choose (L.sm c x) = 0 :=
      (congrArg (ArtinSoluble.Iwasawa.proj (A := c.O) hk.choose) e1).trans <| (e2.trans e3).trans (ArtinSoluble.Iwasawa.levelMap c.O φ (hk.choose.comap φ.toMonoidHom φ.continuous) hk.choose
        (ArtinSoluble.Iwasawa.mem_of_mem_comap φ _)).map_zero
    exact hV _ h1

end ArtinGaloisProofs.F9_one
