import GaussianModel.Foundations.Motives.Readings.Main
import GaussianModel.Foundations.Integers.Basic

noncomputable section
namespace SteinbergRankThree.Full
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Motives GaussianFoundations.Flag

variable {L L' : Lin} [World L] [World L']

theorem exists_flag_incl {F : SubField L} (y : L.SubspaceFlag) (h : ∀ t, F (y t)) : ∃ z : F.lin.SubspaceFlag, z.map (.ofEmb F.incl.toEmb) = y := by
  obtain ⟨μ, l⟩ := y.exists_law
  exact ⟨⟨fun t => F.toLin (y t), fun s t le => F.incl.le_iff.1 (by simpa [h] using y.antitone le), μ, l.finite, by simpa using l.univ,
    fun t => by rw [l.tail, ← F.incl.rk_eq, F.incl_toLin (h t)]; rfl, l.memLp⟩, GaussianFoundations.Flag.ext fun t => F.incl_toLin (h t)⟩

end SteinbergRankThree.Full
