import GaussianModel.QuaternionForms.LocalFactors.Stabilisers
import GaussianModel.QuaternionForms.LocalFactors.FunctionalEquation
import GaussianModel.QuaternionForms.Cone.StandardRepresentation.Main

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Set Function Filter Topology MeasureTheory Cone
open GaussianFoundations (Flow)
variable {K L G V : Type} [CField K] [CField L] [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] {α : Translations K Flow.line}
  {β : Translations L (Flow.line × G)} {i : K →ₒ L} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] {π : Representation ℂ G V}

namespace Translations

theorem Place.exists_spot [α.Integral] (o : α.Place) : ∃ v, o.IsOver v := α.arithmetic.choose_spec.exists_spot o

namespace Hypothesis
variable [α.Integral] (H : α.Hypothesis) {o : α.Place} {C : o.Completion} {p : Nat.Primes}
include H

theorem largest (C : o.Completion) (h : o.IsOver p) : Nonempty (Largest C) := H.nonempty_largest C h (H.infinity.exists_half_prime C h)

theorem exists_product (T : Largest C) (h : o.IsOver p) : ∃ w : T.M.G ≃ₜ* WeilGroup p × S3, ∀ σ, (w σ).2 = T.Y.rot σ ∧ WeilGroup.weilToQuaternion (w σ) = T.Y.u σ :=
  let ⟨X, k⟩ := H.eventually_product C h
  let ⟨w, _, e, _⟩ := k _ (T.localisation X) _ _ T.obeys T.bot; ⟨w, fun σ => ⟨(e σ).1, (e σ).2.1⟩⟩

theorem localGroups : α.LocalGroups := by
  obtain ⟨κ, A⟩ := α.arithmetic
  have := A.closed
  refine ⟨fun z n => (A.curve.some.exists_place n).imp fun o e => ⟨e, ?_⟩, ?_, fun p => ?_, A.nonempty_completion,
    fun C => ⟨C.disc.exists_disc_agrees.nonempty, fun M => let ⟨Δ, _⟩ := exists_obeys M; ⟨Δ.exists_disc_agrees.nonempty, ⟨Δ⟩⟩⟩, fun {o} C => ?_, fun C h => ?_, fun C p h => ?_⟩
  · obtain ⟨_ | p, h⟩ := o.exists_spot; exacts [.inl h, .inr ⟨p, h⟩]
  · obtain ⟨o, h⟩ := A.exists_place none
    refine ⟨o, h, fun o' k => ?_⟩
    obtain ⟨t, rfl⟩ := A.conjugate h k
    obtain ⟨σ, rfl⟩ := Spot.line h t
    exact Place.ext fun a => (Place.smul_apply ..).trans (σ.2 a)
  · obtain ⟨o, h⟩ := A.exists_place p
    exact ⟨o, fun o' => ⟨A.conjugate h, fun ⟨t, e⟩ => e ▸ h.smul t⟩⟩
  · suffices ∃ M : C.S.Covering, M.HasHalf from this.imp fun M h N l _ _ => h.bot l
    obtain ⟨_ | p, h⟩ := o.exists_spot; exacts [H.infinity.exists_half C h, H.infinity.exists_half_prime C h]
  · obtain ⟨T, w, -, e⟩ := exists_largest_infinity C H.infinity h
    exact ⟨T.M, w, T.top, ⟨_, _, T.obeys, T.bot, e⟩, T.M.algClosed ⟨Place.pos_injective _, Spot.line h⟩ T.top⟩
  obtain ⟨T⟩ := H.largest C h
  obtain ⟨w, e⟩ := H.exists_product T h
  exact ⟨T.M, w, T.top, _, _, T.obeys, T.bot, fun σ => (e σ).2⟩

theorem injective [AlgClosed L] {T : Largest C} (f : Embedding β i T) {v} (h : o.IsOver v) (k : α.HasSpin v) : Injective f.ι :=
  (injective_iff_map_eq_one _).2 fun σ e => by
    obtain ⟨Z, X, κ, c, N, A, form, w, bad⟩ := k
    have rot := Shape.rot_eq_one ((T.localisation X).image_ker h T.obeys A form w bad) (f.eq_one e _)
    obtain _ | p := v
    · obtain ⟨per, im⟩ := T.holds (eventually_image C h)
      obtain ⟨g, im⟩ := im _ _ T.obeys
      exact T.obeys.eq_one (Spot.line per) (im ▸ Spin.conjBy_pin_ne g) (by rw [← (T.localisation X).r.pos_map, f.eq_one e, pos_one]) (rot ▸ one_mem _)
    obtain ⟨X, k⟩ := H.eventually_product C h
    obtain ⟨-, -, -, one⟩ := k _ (T.localisation X) _ _ T.obeys T.bot
    exact one σ (f.eq_one e _) rot

end Hypothesis
end QuaternionForms.Translations
