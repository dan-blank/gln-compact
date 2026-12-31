import ArtinConjecture.SolubleLayers.Main.LayerFamilies.BaseChange
import ArtinConjecture.SolubleLayers.Main.LayerFamilies.Weights
import ArtinConjecture.GaloisFields.Families.SystemOverGroundFields.CoherentFamilies
import ArtinConjecture.SolubleLayers.LinearMethod.FixedPrimes.FamilyExistence
import ArtinConjecture.SolubleLayers.Main.LayerFamilies.LayerLemmas
import ArtinConjecture.SolubleLayers.Main.LayerFamilies.ExtensionOfScalars
import ArtinConjecture.SolubleLayers.ZetaCocycles.BoundaryAssembly
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace ArtinSoluble.Main.LayerFamilies
open Filter Polynomial NumberField
open ArtinGalois.Fam (Coef Datum Lies DatumLiesOver DatumOf WeightDiamondIwasawaAlgebra SrW Off IsCuspidalBaseChange₃ IsFamilyBaseChangeMap PowRoots)
open DworkFamily.St (Gal)
open PadicHodge (Qp)
variable {B : ArtinGalois.Fam.Base} {Δ : Data B} {c : Coef B} {G G' G'' : Ground Δ c} {Bz : Z.Base B.p} {K K' : LimitField B.p}
variable {D : D.Fields B.p} {F : Z.Flip Bz} {𝒞 : Z.Coeffs Bz} (hF : FamilyTheorems) (hM : AuxiliaryFamilyStatements)

theorem exists_rep (K : LimitField B.p) (w : Place B.p) : ∃ v, ∃ g ∈ K, w = g • Place.ofSeq B.p v := by
  obtain ⟨v, g, a, b⟩ := Z.exists_ofSeq_mem_prime K w
  exact ⟨v, g⁻¹, inv_mem a, eq_inv_smul_iff.2 b⟩

theorem smul_mem_iff {S} (h : IsLevel K S) {g} (hg : g ∈ K) {w : Place B.p} : g • w ∈ S ↔ w ∈ S :=
  ⟨fun k => inv_smul_smul g w ▸ h.stable _ (inv_mem hg) _ k, h.stable g hg w⟩

theorem level_eq {X : Z.Family Bz K G.fam.HeckeRingScalarExtension} {X' : Z.Family Bz K' G'.fam.HeckeRingScalarExtension} (l : DatumLiesOver G.D G'.D) (le : K' ≤ K) (hX : X.IsClassicalPointFamily G.fam) (hX' : X'.IsClassicalPointFamily G'.fam) : X'.S₀ = X.S₀ := by
  ext w
  obtain ⟨v, g, hg, rfl⟩ := exists_rep K' w
  rw [smul_mem_iff X'.level hg, smul_mem_iff X.level (le hg), ← not_iff_not, (hX.level v (fun n => pl _ (v n)) fun _ => rfl).1,
    (hX'.level v (fun n => pl _ (v n)) fun _ => rfl).1, off_iff l]

def famAt (M : G.Model Bz) (e : M.S.K = K) : Z.Family Bz K G.fam.HeckeRingScalarExtension :=
  { M.X with le_E := (by subst e; exact M.X.le_E), level := (by subst e; exact M.X.level), field := (by subst e; exact M.X.field), H_smul := (by subst e; exact M.X.H_smul) }

variable (G F 𝒞) in
structure Floor (L : D.TotallyRealLayer) where
  G' : Ground Δ c
  M : G'.Model Bz
  K_eq : M.S.K = L.K
  F_eq : M.S.F = L.F
  free : Free F G'.D
  l : DatumLiesOver G.D G'.D
  f : G'.fam.TT →+* G.fam.TT
  bc : IsFamilyBaseChangeMap G'.fam G.fam l f
  j : G'.fam.HeckeRingScalarExtension →+* G.fam.HeckeRingScalarExtension
  overW : IsLinearExtensionOverW G G' f j
  map_familySection : ∀ s, j (G'.fam.sW s) = G.fam.sW (ArtinGalois.Fam.iwasawaAlgebraMap (.id _) l.ν l.cont s)
  Θ : Z.Flipped (famAt M K_eq) 𝒞 F (weights B)
  β : Θ.Boundary
  e : ℕ → G'.fam.TT
  e_eq : ∀ i, G'.fam.toW (e i) = Θ.e i
  z : ℕ → G'.fam.TT
  z_eq : ∀ n, G'.fam.toW (z n) = β.z n

variable {Y : ArtinSoluble.D.Data D} (k : Link G Y.toFam) {X₀ : Z.Family Bz D.K G.fam.HeckeRingScalarExtension}

namespace Floor
variable {L : D.TotallyRealLayer} (a : Floor G F 𝒞 L)
abbrev fam := famAt a.M a.K_eq
include hF hM

end Floor

end ArtinSoluble.Main.LayerFamilies
