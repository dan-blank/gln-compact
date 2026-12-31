import Functoriality.SmallRank.GaloisRepresentations.SerreFontaineMazur.Defs
import Functoriality.SmallRank.GaloisRepresentations.Patching.PowerSeriesQuotients
import Functoriality.SmallRank.AutomorphicForms.DworkAutomorphy.CharactersOverTowers
import Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.CrystallineTensorProducts
import Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.TameRelation
section
open scoped Matrix Pointwise Classical TensorProduct
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing NumberField
open PolarisedDeformation (integralCyclotomicChar V van IsGeometricallyIrreducibleSet quotientKrullDim Pt)
noncomputable section
namespace TotallyRealModularity.OrdinaryLocalFamily
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {F : Fld} {P : Ideal Zb}

theorem cris_c1 (fd : FiniteDimensional ℚ F) (hP : P.IsMaximal) (hl : (l : Zb) ∈ P) {ψ : G → (Ol l)ˣ}
    (r : IsRep (loc F P) (PolarisedDeformation.c1 ψ)) (u : ∀ g ∈ Ine P ⊓ Gal F, ψ g = 1) :
    PadicHodge.D.cris 1 l F P (PolarisedDeformation.c1 ψ) ∧ PadicHodge.D.dR 1 l F P (PolarisedDeformation.c1 ψ) fun _ => {0} := by
  have hL := PadicHodge.local_admissibility_laws l
  have hT := PadicHodge.trans l
  have key : ∀ j, PadicHodge.Ind j P → PadicHodge.Crys (PadicHodge.localGaloisComap j F P) (PadicHodge.localPullbackRep j (PolarisedDeformation.c1 ψ)) ∧
      ∀ γ, PadicHodge.HasHT (PadicHodge.localGaloisComap j F P) (PadicHodge.localPullbackRep j (PolarisedDeformation.c1 ψ)) γ (Multiset.replicate 1 0) := fun j hj =>
    hL.unr 1 _ _ ((hT.rep 1 P j F _ hj fd).1 r) fun g hg d => by
      have m : PadicHodge.res j g ∈ Ine P ⊓ Gal F := ⟨(hT.ine P j g hj).2 d, (Subgroup.mem_inf.1 hg).2⟩
      show gen (PolarisedDeformation.c1 ψ) (PadicHodge.res j g) = 1
      have : PolarisedDeformation.c1 ψ (PadicHodge.res j g) = 1 := Units.ext (by
        rw [TensorProductLifting.diagonalCharacters_val₂, u _ m]; simp)
      rw [gen, this, map_one]
  exact ⟨⟨⟨fd, hP, hl, r⟩, fun j hj => (key j hj).1⟩, ⟨⟨fd, hP, hl, r⟩, fun j hj =>
    ⟨hL.cris_dR _ _ _ (key j hj).1, by simpa using (key j hj).2 1⟩⟩⟩

theorem box_twist (t : At l F P) {σ σ' : Rep 2 (Ol l)} {ψ : G → (Ol l)ˣ} (i1 : IsRep (loc F P) σ)
    (i2 : IsRep (loc F P) σ') (i3 : IsRep (loc F P) (PolarisedDeformation.c1 ψ)) (u : ∀ g ∈ Ine P ⊓ Gal F, ψ g = 1)
    (h : ∀ g ∈ loc F P, (gen σ g).val = ((ψ g : Ol l) : Ql l) • (gen σ' g).val)
    (hb : TameTaylorWilesSystems.Box 2 1 F P σ') : TameTaylorWilesSystems.Box 2 1 F P σ := by
  obtain ⟨c, d⟩ := cris_c1 t.1 t.2.1 t.2.2 i3 u
  obtain ⟨c₁, M, dM, bd⟩ := hb
  have ht : ∀ g ∈ loc F P, TensorProductLifting.tw σ' ψ g = σ g := fun g hg => Units.ext (by
    ext a b
    have h1 := congrFun (congrFun (h g hg) a) b
    rw [tw_val]
    exact h1.symm)
  have i4 : IsRep (loc F P) (TensorProductLifting.tw σ' ψ) :=
    ⟨fun a ha b hb => by rw [ht _ ((loc F P).mul_mem ha hb), ht a ha, ht b hb, i1.1 a ha b hb],
      i1.2.congr fun g hg => by simp only [gen, ht g hg]⟩
  have b' : TameTaylorWilesSystems.Box 2 1 F P (TensorProductLifting.tw σ' ψ) := ⟨DworkFamily.ClearedFamilyPolarisation.cris_tw PolarisedDeformation.K.sim t i2 i3 c₁ c, _, DworkFamily.ClearedFamilyPolarisation.deRham_twist_weights_sum PolarisedDeformation.K.sim t i2 i3 dM d,
    fun j hj a ha => bd j hj a (by simpa [PolarisedDeformation.multisetSumset] using ha)⟩
  exact PolarisedDeformation.th3.box_iso t i4 i1 ⟨1, fun g hg => by rw [one_mul, inv_one, mul_one, gen, gen, ht g hg]⟩ b'

theorem emb_fin (fK : FiniteDimensional ℚ F) (P : Ideal Zb) : (PerfectRingCohomology.Emb l F P).Finite := by
  have : Finite (F →+* Ql l) := Finite.of_equiv _ (RingHom.equivRatAlgHom (R := F) (S := Ql l)).symm
  exact Set.toFinite _

theorem deg_pos (fK : FiniteDimensional ℚ F) (hP : P.IsMaximal) (hl : (l : Zb) ∈ P) : 1 ≤ PerfectRingCohomology.deg l F P := by
  obtain ⟨j, hj⟩ := (PadicHodge.trans l).ex P hP hl
  exact (Set.ncard_pos (emb_fin fK P)).2 ⟨j.comp (algebraMap F Qb), j, hj, fun _ => rfl⟩

end TotallyRealModularity.OrdinaryLocalFamily
end
end
