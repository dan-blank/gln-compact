import ArtinConjecture.SolubleLayers.Main.LayerFamilies
import ArtinConjecture.SolubleLayers.Main.AxisData
import ArtinConjecture.SolubleLayers.Lagrangians.KatzSeries.Reciprocity
import ArtinConjecture.SolubleLayers.Lagrangians.KatzSeries.TorusData
import ArtinConjecture.SolubleLayers.Lagrangians.KatzSeries.Measures
import ArtinConjecture.SolubleLayers.Lagrangians.KuriharaNumbers.AnticyclotomicTorus
import ArtinConjecture.SolubleLayers.LinearMethod.Families.Hypotheses.Tame
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.ZetaForm.Frames
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace ArtinSoluble.Main.LayerFamilies
open Filter Polynomial NumberField
open ArtinGalois.Fam (Coef Datum Lies DatumLiesOver DatumOf WeightDiamondIwasawaAlgebra SrW Off IsCuspidalBaseChange₃ IsFamilyBaseChangeMap PowRoots)
open DworkFamily.St (Gal)
open PadicHodge (Qp)
variable {B : ArtinGalois.Fam.Base} {Δ : Data B} {c : Coef B} {G G' G'' : Ground Δ c} {Bz : Z.Base B.p} {K K' : LimitField B.p}
variable {S S' : R.Setting B.p}

theorem c_eq (b2 : PartB2 Δ) (h : G.Fits S) (h' : G'.Fits S') (l : DatumLiesOver G.D G'.D) : S'.c * S.c⁻¹ ∈ S.K := by
  rw [h.K, map_mul, map_inv, G.datumOf.2.1]
  refine (b2.inOmega G).mem_K.2 ⟨mul_mem (FrobeniusInertiaGalois₂.Gal_anti l.hF ((h'.F _).1 S'.c_mem_F)) (inv_mem ((h.F _).1 S.c_mem_F)),
    mul_mem h'.c_L (inv_mem h.c_L), ?_, ?_⟩ <;> rw [map_mul, map_inv, mul_inv_eq_one]
  · exact ((Int.units_eq_one_or _).resolve_left fun e => S'.c_notMem_E ((h'.E _).2 (Δ.base.2.2.2.2 ▸ R.Construct.quadChar_eq_one.1 e))).trans
      ((Int.units_eq_one_or _).resolve_left fun e => S.c_notMem_E ((h.E _).2 (Δ.base.2.2.2.2 ▸ R.Construct.quadChar_eq_one.1 e))).symm
  exact Units.ext (congrArg (fun u : ℤ_[B.p]ˣ => PadicInt.toZMod u.1) (S'.eps_c.trans S.eps_c.symm))

theorem isLocalHom_of_finite {A T : Type} [CommRing A] [CommRing T] [IsLocalRing A] [IsLocalRing T] [Finite (IsLocalRing.ResidueField T)]
    (f : A →+* T) : IsLocalHom f := by
  let g := (IsLocalRing.residue T).comp f
  have := RingHom.ker_isPrime g
  have := Finite.of_injective _ g.kerLift_injective
  have := IsLocalRing.eq_maximalIdeal (Ideal.Quotient.maximal_of_isField (RingHom.ker g) (Finite.isField_of_domain _))
  exact ⟨fun a u => by_contra fun n => (u.map (IsLocalRing.residue T)).ne_zero (this.ge n)⟩

variable {D : D.Fields B.p} {F : Z.Flip Bz} {𝒞 : Z.Coeffs Bz} {Y : ArtinSoluble.D.Data D} (k : Link G Y.toFam) {X₀ : Z.Family Bz D.K G.fam.HeckeRingScalarExtension} {L : D.TotallyRealLayer}

end ArtinSoluble.Main.LayerFamilies
