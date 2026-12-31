import Reciprocity.RegularWeight.ModuliSpaces.PELModuli.ObjectsAtPoints
import Reciprocity.RegularWeight.AbelianVarieties.IsogenyKernels.AdjointComputation
import Reciprocity.RegularWeight.AbelianVarieties.IsogenyKernels.KernelPointCounts
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
namespace UnitaryCusps.PlaceIdealPointEquiv
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS _root_.IwahoriModel _root_.IwahoriModel.OrderActionQuasiInverse _root_.IwahoriModel.ModuliPoints.IsogenyQuotientAtPlace _root_.UnitaryVanishing
variable {O : Type} [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] {W : Type} [Fintype W]
  {L : SplitPlaceIdempotents O W} {g : ℕ} {κ : Type} [Field κ] [IsAlgClosed κ] {w : W} {t : ℕ} {X : AbelianSchemeWithAction O κ g} {c : Cl.Pic X.X.A}
theorem at_of (C : IsogenyChainAtPlace L w t X c jA) {a : ℕ} (ha : a ≤ 2 * Rank.r) : L.AtW w 1 c (C.y a).c (C.y a).f :=
  (C.typ a (Finset.mem_range.2 (by omega))).2.toAtW
theorem kernel_mono_at_place (K : LocalIsogenyCalculus) (C : IsogenyChainAtPlace L w t X c jA) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ 2 * Rank.r) {x : X.X.P κ}
    (hx : L.IsPrimaryPoint X w x) (h : Hom.app (C.y a).f _ x = 0) : Hom.app (C.y b).f _ x = 0 := by
  have D := C.dv a (Finset.mem_range.2 (by omega)) b (Finset.mem_range.2 (by omega)) hab
  exact ((divides_iff_kernel_le L K (IwahoriModel.IsogenyAtPlaceCancellation.isQuasiInvertible_of_isogenyAtPlace (at_of C (by omega))) (at_of C hb).lin).1 D κ x ⟨h, hx⟩).1
theorem kernel_antitone_at_conjugate_place (K : LocalIsogenyCalculus) (hA : ConjugatePlaceDvdReversal) (ht : ¬ L.l ∣ t) (C : IsogenyChainAtPlace L w t X c jA) {a b : ℕ} (hab : a ≤ b)
    (hb : b ≤ 2 * Rank.r) {x : X.X.P κ} (hx : L.IsPrimaryPoint X (L.c w) x) (h : Hom.app (C.y b).f _ x = 0) :
    Hom.app (C.y a).f _ x = 0 := by
  have D := C.dv a (Finset.mem_range.2 (by omega)) b (Finset.mem_range.2 (by omega)) hab
  have D' := ((hA O W L g κ w t X c (C.y a) (C.y b) ht C.pol (at_of C (by omega)) (at_of C hb)).1).1 D
  exact ((divides_iff_kernel_le L K (IwahoriModel.IsogenyAtPlaceCancellation.isQuasiInvertible_of_isogenyAtPlace (at_of C hb)) (at_of C (by omega)).lin).1 D' κ x ⟨h, hx⟩).1
theorem eqv_pts (K : LocalIsogenyCalculus) (hA : ConjugatePlaceDvdReversal) (ht : ¬ L.l ∣ t) (C C' : IsogenyChainAtPlace L w t X c jA) {a : ℕ} (ha : a ≤ 2 * Rank.r)
    (E : L.Eqv w (C.y a).f (C'.y a).f) (x : X.X.P κ) (hx : L.IsPrimaryPoint X w x ∨ L.IsPrimaryPoint X (L.c w) x) :
    Hom.app (C.y a).f _ x = 0 ↔ Hom.app (C'.y a).f _ x = 0 := by
  have q := IwahoriModel.IsogenyAtPlaceCancellation.isQuasiInvertible_of_isogenyAtPlace (at_of C ha)
  have q' := IwahoriModel.IsogenyAtPlaceCancellation.isQuasiInvertible_of_isogenyAtPlace (at_of C' ha)
  rcases hx with hx | hx
  · exact ⟨fun h => ((divides_iff_kernel_le L K q q'.1).1 E.1 κ x ⟨h, hx⟩).1, fun h => ((divides_iff_kernel_le L K q' q.1).1 E.2 κ x ⟨h, hx⟩).1⟩
  · have A1 := ((hA O W L g κ w t X c (C.y a) (C'.y a) ht C.pol (at_of C ha) (at_of C' ha)).1).1 E.1
    have A2 := ((hA O W L g κ w t X c (C'.y a) (C.y a) ht C.pol (at_of C' ha) (at_of C ha)).1).1 E.2
    exact ⟨fun h => ((divides_iff_kernel_le L K q q'.1).1 A2 κ x ⟨h, hx⟩).1, fun h => ((divides_iff_kernel_le L K q' q.1).1 A1 κ x ⟨h, hx⟩).1⟩
theorem not_etale_and_dualEtale_of_rank (hl : (L.l : κ) = 0) (hT : StepTypeClassification) (ht : ¬ L.l ∣ t) (hR : L.HasHeightAndDimension X) (C : IsogenyChainAtPlace L w t X c jA) {a : ℕ}
    (ha : a + 1 ≤ 2 * Rank.r) : ¬ (C.StE κ a (a + 1) ∧ C.StM κ a (a + 1)) :=
  ((hT O W L g κ hl (residueEmbeddings L κ hl) w t X c jA C ht hR).1 a (Finset.mem_range.2 (by omega))
    (Finset.mem_range.2 (by omega))).1
end UnitaryCusps.PlaceIdealPointEquiv
namespace UnitaryVanishing
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS IwahoriModel
theorem chnRig_of (K : IwahoriModel.LocalIsogenyCalculus) (hF : IwahoriModel.OrdinaryIsogenyDeterminedByPoints) (hT : StepTypeClassification) (hA : ConjugatePlaceDvdReversal) : OrdinaryBlockMiddleRigidity := by
  intro O _ _ _ _ _ W _ L g κ _ _ hl w t i X c C C' ht hR hO hO' hi E0 E2 hty
  have h1 : i + 1 ≤ 2 * Rank.r := by omega
  have dg : ∀ D : IsogenyChainAtPlace L w t X c jA, L.HasKernelDegreeAtPlace w (D.y (i + 1)).f (i + 1) := fun D => by
    have := (D.typ (i + 1) (Finset.mem_range.2 (by omega))).2.dg
    rwa [Nat.sub_sub_self h1] at this
  refine hF O W L g κ hl w 1 t X _ _ c _ _ _ _ (i + 1) ht hR C.pol (C.y (i + 1)).pol (C'.y (i + 1)).pol
    (UnitaryCusps.PlaceIdealPointEquiv.at_of C h1) (UnitaryCusps.PlaceIdealPointEquiv.at_of C' h1) hO hO' (dg C) (dg C') fun x hx => ?_
  have P0 := UnitaryCusps.PlaceIdealPointEquiv.eqv_pts K hA ht C C' (by omega) E0 x hx
  have P2 := UnitaryCusps.PlaceIdealPointEquiv.eqv_pts K hA ht C C' hi E2 x hx
  rcases hty with ⟨e1, m1, e1', m1'⟩ | ⟨m1, e1, m1', e1'⟩
  · rcases hx with hx | hx
    · have S : ∀ D : IsogenyChainAtPlace L w t X c jA, D.StM κ (i + 1) (i + 2) →
          (Hom.app (D.y (i + 1)).f _ x = 0 ↔ Hom.app (D.y (i + 2)).f _ x = 0) := fun D m =>
        ⟨UnitaryCusps.PlaceIdealPointEquiv.kernel_mono_at_place K D (by omega) hi hx, fun h => by
          by_contra hn
          exact UnitaryCusps.PlaceIdealPointEquiv.not_etale_and_dualEtale_of_rank (a := i + 1) hl hT ht hR D (by omega) ⟨⟨x, hx, h, hn⟩, m⟩⟩
      rw [S C m1, S C' m1']
      exact P2
    · have S : ∀ D : IsogenyChainAtPlace L w t X c jA, D.StE κ i (i + 1) →
          (Hom.app (D.y (i + 1)).f _ x = 0 ↔ Hom.app (D.y i).f _ x = 0) := fun D e =>
        ⟨UnitaryCusps.PlaceIdealPointEquiv.kernel_antitone_at_conjugate_place K hA ht D (by omega) h1 hx, fun h => by
          by_contra hn
          exact UnitaryCusps.PlaceIdealPointEquiv.not_etale_and_dualEtale_of_rank hl hT ht hR D h1 ⟨e, ⟨x, hx, h, hn⟩⟩⟩
      rw [S C e1, S C' e1']
      exact P0
  · rcases hx with hx | hx
    · have S : ∀ D : IsogenyChainAtPlace L w t X c jA, D.StM κ i (i + 1) →
          (Hom.app (D.y (i + 1)).f _ x = 0 ↔ Hom.app (D.y i).f _ x = 0) := fun D m =>
        ⟨fun h => by
          by_contra hn
          exact UnitaryCusps.PlaceIdealPointEquiv.not_etale_and_dualEtale_of_rank hl hT ht hR D h1 ⟨⟨x, hx, h, hn⟩, m⟩, UnitaryCusps.PlaceIdealPointEquiv.kernel_mono_at_place K D (by omega) h1 hx⟩
      rw [S C m1, S C' m1']
      exact P0
    · have S : ∀ D : IsogenyChainAtPlace L w t X c jA, D.StE κ (i + 1) (i + 2) →
          (Hom.app (D.y (i + 1)).f _ x = 0 ↔ Hom.app (D.y (i + 2)).f _ x = 0) := fun D e =>
        ⟨fun h => by
          by_contra hn
          exact UnitaryCusps.PlaceIdealPointEquiv.not_etale_and_dualEtale_of_rank (a := i + 1) hl hT ht hR D (by omega) ⟨e, ⟨x, hx, h, hn⟩⟩,
          UnitaryCusps.PlaceIdealPointEquiv.kernel_antitone_at_conjugate_place K hA ht D (by omega) hi hx⟩
      rw [S C e1, S C' e1']
      exact P2
end UnitaryVanishing
end
end
