import GaussianModel.QuaternionForms.Complements.Places.UnitQuaternionRepresentations.Cones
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

namespace Compositum
variable {C : o₀.Completion} {B : o.Completion} (Q : Compositum C B) {Y : Shape o.D}

abbrev cover : C.S.Covering := ⟨Q.L, o.D, Q.T, Q.φ, Q.π, Q.covers⟩

theorem exists_near : ∃ (k : Q.N →ₒ Hat Q.L) (q : Scales 1⁻¹ k), (∀ a, k (Q.j a) = Hat.of _ a) ∧ Q.T.hat.NearQuot Q.S q.int (.id _) :=
  Scaling.exists_nearQuot Q.j.scales (fun x s _ p => (Q.dense x (s + 1)).imp fun _ l => (rks_eq_zero (l.trans_lt' (mod_cast lt_add_one s))).trans_lt p)
    (fun _ => Q.mem_consts.1) Q.equivariant

variable (y : B.disc.Obeys Y) (bot : Y.H = ⊥)
include y bot

theorem obeys : Q.disc.Obeys Y := y.pull bot Q.disc Q.same.nearQuot

theorem obeys_hat (Δ : Disc Q.T.hat) : Δ.Obeys Y := let ⟨_, _, _, n⟩ := Q.exists_near; (Q.obeys y bot).pull bot Δ n

variable [α.Integral]

include Q in
theorem exists_image (h : o₀.IsOver s) : ∃ g, Y.image (inertia _) = conjBy g (s.elim pin ⊤) := image_inertia C h Q.cover (Q.obeys_hat y bot (exists_obeys Q.cover).choose)

include Q in
theorem rigid : Y.Rigid := by
  obtain ⟨s, h⟩ := α.arithmetic.choose_spec.exists_spot o₀
  obtain ⟨g, e⟩ := Q.exists_image y bot h
  cases s; exacts [⟨bot, e ▸ span_pin⟩, ⟨bot, (e.trans (conjBy_normal (H := ⊤))).symm ▸ span_top⟩]

variable (h : o₀.IsOver none)
include h

omit y bot [α.Integral] in
theorem line (M : C.S.Covering) : Scaled.Line M.G := by simpa [Scaled.Line, comp_def] using (Spot.line h).comp M.covers.surjective

end Compositum
end QuaternionForms.Text.Spins
