import AbcConjecture.NumberFields.Vojta.TripleExponential.SectionFormulaAssembly
import AbcConjecture.NumberFields.Vojta.TripleExponential.NormalFields
import AbcConjecture.NumberFields.Vojta.TripleExponential.Descent

namespace AbcNumberFields.V.Four
open AbcNumberFields.V.EffectiveHeightInequalities

structure FibreStages : Prop where
  laws : PolyDominatingIterateLaws
  height : Leaf QuotHeight
  root : Leaf Lang.RootHeight
  kernel : Leaf KernelMinor
  inverse : Leaf InverseInRoot
  parameters : EtaleParametersOf
  factor : FactorHeightOf
  generator : GeneratorOf
  model : ModelAtPointOf

variable (s : FibreStages) (a : ℕ)
include s

theorem leaf_level {P : (ℕ → ℕ) → Prop} (h : Leaf P) (j : ℕ) : P (level a (j + 1)) :=
  h a _ _ (step_level s.laws j.succ_pos)

theorem etaleParameters_of (j : ℕ) : EtaleParameters a (level a (j + 2)) :=
  s.parameters a _ _ (step_level (i := 1) s.laws (by omega)) (leaf_level s a s.kernel 0)

theorem generator_of : Generator a (level a 3) :=
  s.generator a _ _ (step_level (i := 2) s.laws) (leaf_level s a s.height 1) (etaleParameters_of s a 0)
    (s.factor a _ _ (step_level (i := 1) s.laws) (leaf_level s a s.root 0) (leaf_level s a s.height 0))

theorem modelAtPoint_of (lift : EffSharp.Adjunction.RelativeLift) (free : FrameModel.FreeCoordinates)
    (covers : FrameModel.CoverSpecialises) : From (level a 4) (ModelAtPoint a) := fun _ h =>
  s.model lift free covers a _ _ (step_of_le s.laws h) (leaf_level s a s.height 2) (etaleParameters_of s a 1)
    (generator_of s a) (leaf_level s a s.inverse 2)

end AbcNumberFields.V.Four
