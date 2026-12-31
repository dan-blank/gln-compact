import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Main
import AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaFreeGroups.Statements
import AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaHomConjecture.KernelAndConstants
import AnabelianGeometry.ProPGrothendieckConjecture.FreeGroupTowers.CharacterTrivialOnInertia
import AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.ConstantExtensionStabilizers.Main
import AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.ChangeOfConstants
import AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.ConstantExtension.FieldExtension
import AnabelianGeometry.ProPGrothendieckConjecture.Sections.OnePrime
import AnabelianGeometry.ProPGrothendieckConjecture.HomConjecture.Example
import AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaHomConjecture.KernelAndConstants

noncomputable section
namespace ProPGrothendieck.CurveTowers
open Filter Topology IntermediateField

theorem em_eq {k L F : Type} [Field k] [Field L] [Algebra k L] [Field F] (f g : L →+* F) (hc : ∀ c, f (algebraMap k L c) = g (algebraMap k L c)) {t : Set L}
    (ht : ∀ z ∈ t, f z = g z) {z : L} (hz : z ∈ adjoin k t) : f z = g z := by
  induction hz using adjoin_induction with
  | mem y hy => exact ht y hy
  | algebraMap c => exact hc c
  | add y y' _ _ h h' => rw [map_add, map_add, h, h']
  | inv y _ h => rw [map_inv₀, map_inv₀, h]
  | mul y y' _ _ h h' => rw [map_mul, map_mul, h, h']

theorem exists_galois_conj_adjoin {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] (γ : RingAut F) (g : RingAut k) (hg : ∀ c, γ (algebraMap k F c) = algebraMap k F (g c))
    {t : Set F} (ht : ∀ z ∈ t, γ z = z) (u : Ge (adjoin k t)) : ∃ v : Ge (adjoin k t), ∀ z, v.1 (γ z) = γ (u.1 z) := by
  have a : ∀ z ∈ adjoin k t, γ.symm z ∈ adjoin k t := fun z hz => by
    have e := AbsoluteGenusZero.adjoin_image_adjoin g.symm.toRingHom γ.symm.toRingHom (fun c => γ.injective (by simp [hg])) t
    refine adjoin.mono _ _ _ ?_ (e.le (subset_adjoin _ _ ⟨z, hz, rfl⟩))
    rintro _ ⟨y, hy, rfl⟩
    have : γ.symm y = y := γ.symm_apply_eq.2 (ht y hy).symm
    exact this.symm ▸ hy
  let v : F ≃ₐ[adjoin k t] F :=
    { γ.symm.trans (u.1.toRingEquiv.trans γ) with
      commutes' := fun c => (congrArg γ (u.1.commutes ⟨_, a _ c.2⟩)).trans (γ.apply_symm_apply _) }
  exact ⟨⟨v, AbsoluteGenusZero.algEquiv_mem_geometricGroup_of_isAlgClosed _ v⟩, fun z => congrArg (fun x => γ (u.1 x)) (γ.symm_apply_apply z)⟩

end ProPGrothendieck.CurveTowers
