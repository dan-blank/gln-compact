import GaussianModel.QuaternionForms.Complements.Places.UnitQuaternionRepresentations.InertiaInvariants
import GaussianModel.QuaternionForms.Cone.Main

noncomputable section
namespace QuaternionForms.Text.Spins
open GaussianFoundations.Laurent Set Function Filter MeasureTheory Cone Translations Spin
open GaussianFoundations (Flow)
variable {E ι : Type} [VField E]

variable {K : Type} [CField K] {α : Translations K Flow.line} {Z : Flow} {X : α.Extension Z} {o : X.β.Place} {o₀ : α.Place} {s : Spot}

structure Compositum (C : o₀.Completion) (B : o.Completion) where
  (L N : Type)
  [field : VField L] [field' : VField N] [complete : VComplete N]
  T : Scaling L o.D
  φ : C.F →ᵥ L
  π : ScaledHom o.D o₀.D
  covers : T.Covers C.S φ π
  e : X.L →ₒ L
  base (a) : e (X.i a) = φ (C.ι a)
  j : L →ᵥ N
  dense : j.Dense
  mem_consts {x} : x ∈ consts N ↔ ∃ a ∈ consts L, j a = x
  S : Scaling N o.D
  equivariant (σ a) : S σ (j a) = j (T σ a)
  disc : Disc S
  k : B.F →ₒ N
  t : ℝ
  scales : Scales t k
  surjective : Surjective k
  map_ι (a) : k (B.ι a) = j (e a)
  same : S.IsQuot B.S scales.int (.id _)

attribute [instance] Compositum.field Compositum.field' Compositum.complete

end QuaternionForms.Text.Spins
