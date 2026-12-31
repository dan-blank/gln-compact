import AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers.Genus
import AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers.ConstantExtension.Part01
import AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.Converse.Main
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPIsomorphisms.Main

noncomputable section
namespace ProPGrothendieck
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions IntermediateField
open AbsoluteGrothendieck.L0 (Qb)

theorem genus_fixedField_of_range_eq {k Q K M : Type} [Field k] [CharZero k] [IsAlgClosed k] [Group Q] [TopologicalSpace Q] [Field K] [Algebra k K]
    [Field M] [Algebra k M] {af : Q →* RingAut K} (h : ProfiniteSurfaceGroupLocal.Lin k af) (V : Subgroup Q) (j : M →ₐ[k] K)
    (hj : ∀ z : K, (∀ d ∈ V, af d z = z) ↔ ∃ m : M, j m = z) {n : ℕ} (hn : IsFunctionFieldOfGenus k M n) : IsFunctionFieldOfGenus k (fx k af V) n := by
  have hm : ∀ z, z ∈ fx k af V ↔ ∃ m : M, j m = z := fun z => (mem_fixedField_iff_of_linear_action k Q K af h V z).trans (hj z)
  let f1 : M →ₐ[k] fx k af V := j.codRestrict (fx k af V).toSubalgebra fun m => (hm _).2 ⟨m, rfl⟩
  let e : M ≃ₐ[k] fx k af V := AlgEquiv.ofBijective f1 ⟨f1.toRingHom.injective, fun z => by
    obtain ⟨m, hm⟩ := (hm z).1 z.2
    exact ⟨m, Subtype.ext hm⟩⟩
  exact ((genusBasicProperties_holds k M (fx k af V) n hn).1 (RingEquiv.refl k) e.toRingEquiv (fun c => e.commutes c) n).2 rfl

end ProPGrothendieck
