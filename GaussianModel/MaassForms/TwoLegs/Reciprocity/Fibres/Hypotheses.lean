import GaussianModel.MaassForms.TwoLegs.Reciprocity.Fibres.Sections
import GaussianModel.MaassForms.TwoLegs.FixedLeg.ConstantOnOrbits
import GaussianModel.MaassForms.RichFields.AmbientField
import GaussianModel.Foundations.Motives.Conductors.Main
import GaussianModel.Foundations.Motives.Arithmetic.FrobeniusInertia
import GaussianModel.Foundations.Moduli.ProperCover.Main

noncomputable section
namespace Maass.Legs.ReciprocityClassField.Fibres
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Filter Topology Set Rules Frozen Motives.Conductors
open GaussianFoundations.Crossings (intervalSlab)

variable {L : Lin} [World L] {Z Z' : GaussianFoundations.Flow}

theorem exists_swaps [Integers.Large L] {Θ : Integers.Theta L} (N : Integers.Cover Θ Z) : ∃ (L' : Lin) (_ : World L') (_ : Sheaves L') (_ : Places L')
    (R : Integers.Realisation N L'), (Moduli.fieldOfConstants R.curve.C).Swaps (field R.curve) := by
  obtain ⟨L', _, _, _, R, swaps⟩ := Integers.Proper.exists_symmetric N
  obtain ⟨A, -, code⟩ := R.code
  have le : field R.curve ≤ old (Moduli.fieldOfConstants R.curve.C) := R.curve.alg_le (old _).closed (le_baseConstantPart (k := Moduli.fieldOfConstants R.curve.C))
    fun g z => (old _).perm_mem g (code z ▸ (Integers.rich (le_refl (Integers.constants L))).compatible_with_map (k' := Moduli.fieldOfConstants R.curve.C)
      (R.ext.toFieldEmbedding.toPartialFieldEmb ⊤) le_top (fun _ _ _ => R.const) trivial (exchangeable_of_constants_le le_rfl (N.act z A)))
  exact ⟨L', _, _, _, R, fun g T n f _ _ _ a => swaps_baseConstants swaps g T n f (le a)⟩

variable [Sheaves L] [Places L] {c : GaussianFoundations.Curve L Z} {c' : GaussianFoundations.Curve L Z'} {q : Motives.Onto Z Z'}

end Maass.Legs.ReciprocityClassField.Fibres
