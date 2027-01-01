import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.PolarisedDescent.IsoOverProductRing
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.Flatness.LocalizationCoverFaithfullyFlat
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.PolarisedDescent.IsoLocalizationCoverDescent
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.PolarisedAbelianScheme.PullbackComposition
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.PolarisedAbelianScheme.IsoBaseChange
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.PolarisedAbelianScheme.IsoEquivalence
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.PolarisedAbelianScheme.PullbackIdentity
namespace FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_iso_of_forall_isPullback_iso_of_three_le


open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.PolarisedAbelianScheme

theorem solution
    {g d n : ℕ} (hn : 3 ≤ n) {S : Type} [CommRing S] (hn' : IsUnit ((n : ℕ) : S))
    {k : ℕ} (r : Fin k → S) (hr : Ideal.span (Set.range r) = ⊤)
    (B : Fin k → Type) [∀ i, CommRing (B i)] [∀ i, Algebra S (B i)] [∀ i, IsLocalization.Away (r i) (B i)]
    (u₀ u₀' : PolarisedAbelianScheme g d n S)
    (h : ∀ (i : Fin k) (v v' : PolarisedAbelianScheme g d n (B i)),
      PolarisedAbelianScheme.IsPullback (algebraMap S (B i)) u₀ v →
      PolarisedAbelianScheme.IsPullback (algebraMap S (B i)) u₀' v' →
      PolarisedAbelianScheme.Iso v v') :
    PolarisedAbelianScheme.Iso u₀ u₀' := by
  classical
  have : Module.FaithfullyFlat S (∀ i : Fin k, Localization.Away (r i)) := Module.faithfullyFlat_pi_localizationAway_of_span_eq_top r hr
  have RST := fun (T : Type) (_ : CommRing T) => AlgebraicGeometry.PolarisedAbelianScheme.Iso.refl_symm_trans (g := g) (d := d) (n := n) (S := T)

  obtain ⟨w, hw⟩ := AlgebraicGeometry.PolarisedAbelianScheme.exists_isPullback (algebraMap S (∀ i : Fin k, Localization.Away (r i))) u₀
  obtain ⟨w', hw'⟩ := AlgebraicGeometry.PolarisedAbelianScheme.exists_isPullback (algebraMap S (∀ i : Fin k, Localization.Away (r i))) u₀'
  choose v hv using fun i => AlgebraicGeometry.PolarisedAbelianScheme.exists_isPullback (Pi.evalRingHom (fun i : Fin k => Localization.Away (r i)) i) w
  choose v' hv' using fun i => AlgebraicGeometry.PolarisedAbelianScheme.exists_isPullback (Pi.evalRingHom (fun i : Fin k => Localization.Away (r i)) i) w'
  have hcomp : ∀ i, (Pi.evalRingHom (fun i : Fin k => Localization.Away (r i)) i).comp
      (algebraMap S (∀ i : Fin k, Localization.Away (r i))) = algebraMap S (Localization.Away (r i)) :=
    fun i => RingHom.ext fun s => rfl
  have hv₀ : ∀ i, PolarisedAbelianScheme.IsPullback (algebraMap S (Localization.Away (r i))) u₀ (v i) := fun i => by
    rw [← hcomp i]; exact AlgebraicGeometry.PolarisedAbelianScheme.IsPullback.trans _ _ u₀ w (v i) hw (hv i)
  have hv₀' : ∀ i, PolarisedAbelianScheme.IsPullback (algebraMap S (Localization.Away (r i))) u₀' (v' i) := fun i => by
    rw [← hcomp i]; exact AlgebraicGeometry.PolarisedAbelianScheme.IsPullback.trans _ _ u₀' w' (v' i) hw' (hv' i)

  have hiso : ∀ i, PolarisedAbelianScheme.Iso (v i) (v' i) := by
    intro i
    let e : Localization.Away (r i) ≃ₐ[S] B i := Localization.algEquiv (Submonoid.powers (r i)) (B i)
    let ef : Localization.Away (r i) →+* B i := e.toAlgHom.toRingHom
    let eb : B i →+* Localization.Away (r i) := e.symm.toAlgHom.toRingHom
    have hef : ef.comp (algebraMap S (Localization.Away (r i))) = algebraMap S (B i) := e.toAlgHom.comp_algebraMap
    have hbe : eb.comp ef = RingHom.id _ := by
      ext x; exact e.symm_apply_apply x
    obtain ⟨vB, hvB⟩ := AlgebraicGeometry.PolarisedAbelianScheme.exists_isPullback ef (v i)
    obtain ⟨vB', hvB'⟩ := AlgebraicGeometry.PolarisedAbelianScheme.exists_isPullback ef (v' i)
    have h1 : PolarisedAbelianScheme.IsPullback (algebraMap S (B i)) u₀ vB := by
      rw [← hef]; exact AlgebraicGeometry.PolarisedAbelianScheme.IsPullback.trans _ _ u₀ (v i) vB (hv₀ i) hvB
    have h1' : PolarisedAbelianScheme.IsPullback (algebraMap S (B i)) u₀' vB' := by
      rw [← hef]; exact AlgebraicGeometry.PolarisedAbelianScheme.IsPullback.trans _ _ u₀' (v' i) vB' (hv₀' i) hvB'
    have hB : PolarisedAbelianScheme.Iso vB vB' := h i vB vB' h1 h1'

    obtain ⟨x, hx⟩ := AlgebraicGeometry.PolarisedAbelianScheme.exists_isPullback eb vB
    obtain ⟨x', hx'⟩ := AlgebraicGeometry.PolarisedAbelianScheme.exists_isPullback eb vB'
    have hxx' : PolarisedAbelianScheme.Iso x x' := AlgebraicGeometry.PolarisedAbelianScheme.Iso.baseChange eb vB vB' x x' hB hx hx'
    have hidx : PolarisedAbelianScheme.IsPullback (RingHom.id _) (v i) x := by
      rw [← hbe]; exact AlgebraicGeometry.PolarisedAbelianScheme.IsPullback.trans _ _ (v i) vB x hvB hx
    have hidx' : PolarisedAbelianScheme.IsPullback (RingHom.id _) (v' i) x' := by
      rw [← hbe]; exact AlgebraicGeometry.PolarisedAbelianScheme.IsPullback.trans _ _ (v' i) vB' x' hvB' hx'
    have CI := AlgebraicGeometry.PolarisedAbelianScheme.IsPullback.congr_and_id (g := g) (d := d) (n := n) (S := Localization.Away (r i)) (S' := Localization.Away (r i))
    have ivx : PolarisedAbelianScheme.Iso (v i) x :=
      AlgebraicGeometry.PolarisedAbelianScheme.Iso.baseChange (RingHom.id _) (v i) (v i) (v i) x ((RST _ _).1 (v i)) (CI.2 (v i)) hidx
    have ivx' : PolarisedAbelianScheme.Iso (v' i) x' :=
      AlgebraicGeometry.PolarisedAbelianScheme.Iso.baseChange (RingHom.id _) (v' i) (v' i) (v' i) x' ((RST _ _).1 (v' i)) (CI.2 (v' i)) hidx'
    exact (RST _ _).2.2 _ _ _ ivx ((RST _ _).2.2 _ _ _ hxx' ((RST _ _).2.1 _ _ ivx'))
  have hww' : PolarisedAbelianScheme.Iso w w' := AlgebraicGeometry.PolarisedAbelianScheme.iso_of_forall_iso_of_isPullback_evalRingHom _ w w' v v' hv hv' hiso
  exact AlgebraicGeometry.PolarisedAbelianScheme.iso_of_iso_of_isPullback_pi_localizationAway_of_three_le hn hn' r hr u₀ u₀' w w' hw hw' hww'
end S_AlgebraicGeometry_PolarisedAbelianScheme_iso_of_forall_isPullback_iso_of_three_le
end FermatProofs
section


open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.PolarisedAbelianScheme

theorem AlgebraicGeometry.PolarisedAbelianScheme.iso_of_forall_isPullback_iso_of_three_le
    {g d n : ℕ} (hn : 3 ≤ n) {S : Type} [CommRing S] (hn' : IsUnit ((n : ℕ) : S))
    {k : ℕ} (r : Fin k → S) (hr : Ideal.span (Set.range r) = ⊤)
    (B : Fin k → Type) [∀ i, CommRing (B i)] [∀ i, Algebra S (B i)] [∀ i, IsLocalization.Away (r i) (B i)]
    (u₀ u₀' : PolarisedAbelianScheme g d n S)
    (h : ∀ (i : Fin k) (v v' : PolarisedAbelianScheme g d n (B i)),
      PolarisedAbelianScheme.IsPullback (algebraMap S (B i)) u₀ v →
      PolarisedAbelianScheme.IsPullback (algebraMap S (B i)) u₀' v' →
      PolarisedAbelianScheme.Iso v v') :
    PolarisedAbelianScheme.Iso u₀ u₀' := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_iso_of_forall_isPullback_iso_of_three_le.solution
end
