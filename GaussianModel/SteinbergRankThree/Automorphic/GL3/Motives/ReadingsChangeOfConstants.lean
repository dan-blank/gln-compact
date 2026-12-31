import GaussianModel.SteinbergRankThree.Automorphic.GL3.Motives.Readings
import GaussianModel.SteinbergRankThree.ConstantExtension.Statement
import GaussianModel.Foundations.Integers.Main

namespace SteinbergRankThree.Full
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Motives SteinbergRankThree.Constants

variable {L L' k K M : Lin} [World L] [World L'] [Tensor k] [Complete k] [Tensor K] [Tensor M] {Θ : Integers.Theta L} {Θ' : Integers.Theta L'}
  {Z Z' : Flow} {N : Cover Θ Z} {N' : Cover Θ' Z'}

theorem neutral_of_act [HasCopies L] {ι : Type} [Finite ι] {X : L.Sub ι} (m : N.field X) (fixed : ∀ z, N.act z X = X) : Neutral X := by
  obtain ⟨_, _, _, _, ⟨R⟩⟩ := CoversAreCurves.out N
  exact R.ext.neutral_iff.1 (R.curve.C.neutral (Rigid.const_of_fixed (R.alg m) fun _ => by rw [R.tr_ext m, fixed]))

end SteinbergRankThree.Full
