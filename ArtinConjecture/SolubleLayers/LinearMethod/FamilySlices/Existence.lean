import ArtinConjecture.SolubleLayers.LinearMethod.FamilySlices.Construction
import ArtinConjecture.SolubleLayers.AutomorphicForms.InducedAxis.SliceAxis
import ArtinConjecture.SolubleLayers.LinearMethod.FamilySlices.HeckeRoots
import ArtinConjecture.SolubleLayers.LinearMethod.FamilySlices.Density
import ArtinConjecture.SolubleLayers.Main.LayerFamilies.ScalarConstants
namespace ArtinSoluble.L.Cut
open Polynomial IsLocalRing Main.LayerFamilies Filter
variable {J : ArtinGalois.Fam.Base} {Δ : Main.Data J} {c : ArtinGalois.Fam.Coef J} {G : Main.Ground Δ c} {B : Base J.p} {Bz : Z.Base J.p} (M : G.Model Bz) (hF : Main.FamilyTheorems) (hM : AuxiliaryFamilyStatements)

theorem Block.of {T T' : Type} [CommRing T] [IsLocalRing T] [CommRing T'] (e : T ≃+* T') {P : T[X]} {n} {Q : ℤ[X]} {Q'}
    (z : (P.map e.toRingHom).coeff 0 = 1) (d : (P.map e.toRingHom).natDegree = n) (s : ∀ i, ¬ IsUnit ((P.map e.toRingHom - Q' ^ n).coeff i))
    (q : (Q.map (Int.castRingHom T)).map e.toRingHom = Q') : Block P n Q := by
  refine ⟨by simpa using z, ((natDegree_map_eq_of_injective e.injective P).symm.trans d).le, sub_eq_zero.1 (Polynomial.ext fun i => ?_)⟩
  replace s := s i
  rw [← RingHom.eq_intCast' ((residue T).comp (Int.castRingHom T)), ← Polynomial.map_map]
  subst q
  rw [← Polynomial.map_pow, ← Polynomial.map_sub, coeff_map] at s ⊢
  exact (residue_eq_zero_iff _).2 fun u => s (u.map _)

theorem map_of_mul_algebraMap_pow_eq_one {O W H H' Λ : Type} [CommRing O] [CommRing W] [CommRing Λ] [CommGroup H] [Group H'] [TopologicalSpace H] (f : Iwasawa W H →+* Λ)
    (j : H' →* H) (i : O →+* W) {u : Oˣ} {n : ℕ} (h : u ^ n = 1) : f (Iwasawa.of W (j 1) * algebraMap W _ (i u)) ^ n = 1 := by
  simp only [map_one, one_mul, ← map_pow, ← Units.val_pow_eq_pow_val, h, Units.val_one]

include hF hM

theorem tLaws (hH : R.Hecke M.Y) : SliceHeckeHypotheses M.Y := by
  refine ⟨hH, dual_H M hF hM, fun q a b => ?_, ArtinSoluble.X.J.pro_p M hM⟩
  obtain ⟨_, _, _, _, -, -, h, _, _, _, _, L, -⟩ := M.blocks q a b
  have z := blk_zero hF hM h L
  rw [show J.p / 2 = J.b by have := J.hp; omega]
  exact ⟨.of M.e z.1 h.1 h.2.2.1 (by simp), .of M.e z.2 h.2.1 h.2.2.2.1 (by simp)⟩

omit hF hM in
theorem δ_pow {b} (S : ArtinGalois.Fam.Slice G.axis b) {n : ℕ} (hn : ∀ d, b.δ d ^ n = 1) (q : Marked J.p) (h : q.w ∈ M.S.R) (k : q.IsOver M.S.K) :
    S.s (M.eW (algebraMap _ _ (M.Y.δ q))) ^ n = 1 := by
  obtain ⟨_, _, _, _, -, -, -, _, _, _, _, -, ⟨_, _, -, -, rfl⟩, e⟩ := M.blocks q h k
  refine (congrArg (· ^ n) ((congrArg S.s ((M.extendedEquiv_algebraMap _).trans ((congrArg G.fam.toW e).trans
    ((CompletedScalarExtension.toW_algebraMap _).trans (congrArg G.fam.sW (Iwasawa.mapCoeff_of ..)))))).trans (S.sG _ _))).trans ?_
  exact map_of_mul_algebraMap_pow_eq_one _ G.axis.j (ArtinGalois.Fam.oW b.c') (hn _)

set_option maxHeartbeats 800000 in
theorem axis {b} (S : ArtinGalois.Fam.Slice G.axis b) : ∃ (k : Type) (_ : Field k) (_ : CharP k J.p) (_ : IsAlgClosed k)
    (ax : MvPowerSeries (Fin M.S.d) k →+* S.Λ ⧸ S.P) (a : Iwasawa M.Y.O M.S.W →+* S.Λ ⧸ S.P),
    Function.Injective ax ∧ ax.Finite ∧ IsLocalHom a ∧ (∀ t, Ideal.Quotient.mk _ (S.s (M.eW (algebraMap _ _ t))) = a (M.Y.axis t)) ∧
    (∃ ι : G.A.IW c ⧸ (Ideal.span {(J.p : G.A.IW c)}).radical →+* S.Λ ⧸ S.P, (∀ t, ι (Ideal.Quotient.mk _ (G.axis.αW t)) = Ideal.Quotient.mk _ (S.s t)) ∧
      ∀ w, ι (Ideal.Quotient.mk _ (Iwasawa.of c.WW (M.toAxisHom w))) = a (Iwasawa.of _ w)) ∧
    (∀ w, a (Iwasawa.of _ w) = ax (MvPowerSeries.map (ZMod.castHom (dvd_refl _) k) (M.S.θ₀ w).1)) ∧
    ∀ o ∈ maximalIdeal M.Y.O, a (algebraMap _ _ o) = 0 := by
  obtain ⟨-, -, -, -, -, -, -, -, ι, inj, fin, hι⟩ := hF.f11_2a J _ c _ _ _ _ G.axis G.seed b S
  obtain ⟨_, _, -, -, -, -, _, _, -, m, ac, -⟩ := (hM.rings J c).1
  have := (CompletedScalarExtension.pComplete hM c).2
  obtain ⟨k, _, _, _, ax, a, ai, af, l, e, r⟩ := exists_axis (D := M.S) (W := c.WW) (Nat.cast_ne_zero.2 J.fp.1.ne_zero) ac M.eO _ m M.fits.d
    M.toAxisHom M.toWax_apply ι inj fin
  refine ⟨k, ‹_›, ‹_›, ‹_›, ax, a, ai, af, l, fun t => (hι _).symm.trans (.trans (congrArg ι (congrArg _ ?_)) (e _).symm), ⟨ι, hι, fun w => ?_⟩, r⟩
  swap; · refine ((e _).trans (congrArg ι (congrArg _ ?_))).symm; rw [Iwasawa.mapCoeff_of, Iwasawa.push_of, Iwasawa.mapCoeff_of]
  exact (congrArg G.axis.αW (M.extendedEquiv_algebraMap t)).trans ((G.axis.αWT _).trans (congrArg _ (M.axis t).symm))

end ArtinSoluble.L.Cut
