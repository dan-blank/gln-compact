import GaussianModel.FormsAsCovers.ShtukaSquare.StableIdeals.Main
import GaussianModel.FormsAsCovers.ShtukaSquare.ThickDiagonal.Equations

noncomputable section
namespace FormsAsCovers.Blur.Steady
open GaussianFoundations.Laurent QuaternionForms Filter Topology Image
open Grand.Variety (late ev od commute_evenEmbedding_oddEmbedding)
open FormsAsCovers.Blur.True (termwise)

section
open Grand GaussianFoundations GaussianFoundations.Galois Diagonal
variable {L : GaussianFoundations.Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] (S : Pair L n) {A : Set (Label n)} {θ ε : ℝ} {f : S.R}

theorem nearly_fastSubsequence (h : S.Nearly A θ ε f) : ∀ᶠ j in fast, S.Nearly A θ ε (fastSubsequence j f) := by
  obtain ⟨z, rfl⟩ := UltraPower.mk_surjective late f
  rw [Pair.nearly_mk] at h
  have : ∀ᶠ j in fast, ∀ δ > 0, ∃ η ≤ δ, ∀ᶠ m in late, S.Vanishes A (θ - η) (ε + η) (z (j m)) := Model.eventually_pos
    (fun δ p => (eventually_fast (p := fun _ i => S.Vanishes A (θ - δ) (ε + δ) (z i)) (.of_forall fun _ => h δ p)).mono fun _ h => ⟨δ, le_rfl, h⟩)
    fun _ _ _ l => Exists.imp fun _ => And.imp_left l.trans'
  filter_upwards [jump_mk fun _ => z, this] with j e k
  rw [fastSubsequence, e]
  exact Pair.nearly_mk.2 fun δ p => let ⟨η, l, h⟩ := k δ p; h.mono fun _ h => h.mono (by linarith) (by linarith)

end

variable {F ι : Type} [OpField F] [Fintype ι] {𝒮 : ℝ × ℝ → AddSubgroup (UltraPower F late)} {B : Space₂ 𝒮} {D : ℝ × ℝ} {𝔞 𝔟 𝔠 : Gens (UltraPower F late)}
  {b : ι → ℝ × ℝ} {P : ι → UltraPower F late} (jumps : HasJumps B)
include jumps

end FormsAsCovers.Blur.Steady
