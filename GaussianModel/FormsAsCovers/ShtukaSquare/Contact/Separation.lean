import GaussianModel.FormsAsCovers.ShtukaSquare.Contact.Faithful
import GaussianModel.FormsAsCovers.ShtukaSquare.Contact.FrameContinuity

noncomputable section

namespace FormsAsCovers.Blur.Contact

open Grand GaussianFoundations.Galois Maass Filter Topology Far 𝔸
open GaussianFoundations hiding red
open GaussianFoundations.Laurent (lin)
open QuaternionForms (VField)
open Grand.Sht (act)

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] {ε : ℝ} {A : Set (linearGL n)} (X Y : (Sht (matrices L) n).Sub Unit)

variable {X Y}

variable [NeZero n]

theorem frame_congruence {U} (m : U ∈ (Sht.line (matrices L) n).frames) (α : Profile (FarGroup n)) (p : 0 < ε) :
    ∀ᶠ θ in shallow, ∀ (E : Type) [VField E] (y x : SitedFieldEmbedding (Sht (matrices L) n) (lin E)), IsContact y x → ∀ g u, absDet g = 1 →
      dist (red θ (y (act _ g (U.K (α.about u))))) (red θ (x (act _ g (U.K (α.about u))))) ≤ ε :=
  (modulus_frame m α p).mono fun θ l _ _ _ _ h _ u d => (h.dist_le θ _).trans ((modulus_act _ d).trans_le (l u))

end FormsAsCovers.Blur.Contact
