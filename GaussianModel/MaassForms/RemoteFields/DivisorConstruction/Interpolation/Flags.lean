import GaussianModel.MaassForms.RemoteFields.DivisorConstruction.Defs
import GaussianModel.Foundations.Existence.Flags.MeasurableFamilies
import GaussianModel.Foundations.Flag.Main
import GaussianModel.Foundations.LargeExtensions.TransferFromExtension
import GaussianModel.Foundations.Nullstellensatz.Shadow.Defs

noncomputable section
namespace Maass.Remote.DivisorConstruction.Interpolate
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Nullstellensatz GaussianFoundations.Flag Filter Topology Set
variable {L L' K : Lin} {α β : Type}

structure Shape (α : Type) where
  S : α → Set Site
  s : α → ℝ
  R : Equiv.Perm Site → α → α → Prop
  countable (a) : (S a).Countable

structure Shape.Has [Sited L] (P : Shape α) (Y : α → L.Sub Unit) : Prop where
  «on» (a) : On (P.S a) (Y a)
  rk_eq (a) : rk (Y a) = P.s a
  le {g a a'} : P.R g a a' → perm g (Y a) ≤ Y a'

structure Flags [Sited L] (P : Shape α) (F : Class L) (w : α → RankOneConstantFlag L) : Prop where
  mem (a t) : F (w a t)
  «on» (a t) : On (P.S a) (w a t)
  flagLawSupportedInUnitInterval (a) : (w a).LawSupportedIn (Icc 0 1)
  le {g a a'} : P.R g a a' → ∀ t, perm g (w a t) ≤ w a' t
  mean (a) : (w a).mean = P.s a

variable {P : Shape α}

theorem Flags.copy [Countable α] [Countable β] [World L] [World L'] (φ : GaussianFoundations.Ext L L') [φ.copies.NeBot] {F : Class L} (cl : F.Closed) {w}
    (h : Flags P (φ.above F) w) (Z : β → L.Sub Unit) : ∃ u, Flags P F u ∧ ∀ a b, (u a).meanOn (Z b) = (w a).meanOn (φ (Z b)) := by
  obtain ⟨c, z, k⟩ := ((eventually_countable_forall.2 fun b => (φ.eventually_dom (φ (Z b))).and (φ.eventually_fix (Z b))).and
    (eventually_countable_forall.2 fun a => eventually_countable_forall.2 fun q : ℚ => (φ.eventually_dom (w a q)).and (h.mem a q))).exists
  have all a : ∀ t, c.dom (w a t) ∧ F (c (w a t)) := (w a).in_of_dense (P := fun X => c.dom X ∧ F (c X))
    (ContinuousOn.preimage_isClosed_of_isClosed (LipschitzOnWith.mk_one fun X x Y y => (c.emb.dist_eq x y).le).continuousOn (c.closed Unit) (cl Unit))
    (Rat.denseRange_cast.mono (range_subset_iff.2 (k a)))
  choose d m using all
  have mono {X Y : L'.Sub Unit} (x : c.dom X) (y : c.dom Y) (l : X ≤ Y) : c X ≤ c Y := by rw [← inf_eq_left, ← c.emb.map_inf x y, inf_eq_left.2 l]
  have flag a : ∃ u : RankOneConstantFlag L, ∀ t, u t = c (w a t) := ⟨⟨fun t => c (w a t), fun s t l => mono (d ..) (d ..) ((w a).antitone l), (w a).law, inferInstance,
    by simp, fun t => by rw [c.emb.rk_eq (d a t), law_Ici], (w a).memLp⟩, fun _ => rfl⟩
  choose u hu using flag
  have pair a {X} (x : c.dom X) : (u a).meanOn (c X) = (w a).meanOn X := by
    simp only [meanOn, hu, ← c.emb.map_inf (d a _) x, c.emb.rk_eq x, c.emb.rk_eq (c.dom.inf (d a _) x)]
  refine ⟨u, ⟨by simpa only [hu], fun a t => ?_, fun a => ?_, fun {g a a'} r t => ?_, fun a => by simpa [h.mean] using pair a c.dom.top⟩,
    fun a b => by rw [← pair a (z b).1, (z b).2]⟩
  · obtain ⟨T, l, n, e⟩ := h.on a t
    exact hu a t ▸ ⟨T, l, n, fun g f => (c.map_perm g (d a t)).symm.trans (congrArg (c ·) (e g f))⟩
  · have := lawSupportedIn_Icc_iff.1 (h.flagLawSupportedInUnitInterval a)
    exact lawSupportedIn_Icc_iff.2 ⟨by simp [hu, this.1], fun t l => by simp [hu, this.2 t l]⟩
  · rw [hu, hu, ← c.map_perm _ (d a t)]
    exact mono (c.dom_perm g (d a t)) (d a' t) (h.le r t)

theorem Flags.down [Tensor L] [Complete L] {F : SubField L} {w} (h : Flags P F.toClass w) :
    ∃ u : α → RankOneConstantFlag F.lin, Flags P ⊤ u ∧ ∀ a, img F.incl.toEmb (u a) = w a := by
  choose u e using fun a => Shadow.exists_img F.incl.toEmb fun t => F.exists_incl (h.mem a t)
  obtain rfl := funext e
  exact ⟨u, ⟨fun _ _ => trivial, fun a t => F.incl.on_iff.1 (h.on a t), fun a => by simpa only [LawSupportedIn, (Map.isEmb_ofEmb _).law] using h.flagLawSupportedInUnitInterval a,
    fun r t => F.incl.le_iff.1 ((F.incl.map_perm ..).trans_le (h.le r t)), fun a => ((Map.isEmb_ofEmb _).mean _).symm.trans (h.mean a)⟩, e⟩

section
variable [Tensor K] [Complete K] [Tensor L] [Complete L] (𝒰 : Ultrafilter ℕ) {y : ℕ → RankOneConstantFlag K} (h : ∀ n, (y n).LawSupportedIn (Icc 0 1))

variable (K) in
def flagLim : Lim ((FieldUltrapower 𝒰 K).Sub Unit) 𝒰 fun _ : ℕ => K.Sub Unit where
  Rel X a := ulim 𝒰 X = a
  top := ultralimit_top₂
  inf h k := by rw [ultralimit_inf, h, k]
  tendsto h := h ▸ tendsto_rk_ultralimit ..

omit [Complete K] in
include h in
theorem unifSq : UnifSq 𝒰 y := fun _ p => ⟨1, .of_forall fun n =>
  (MeasureTheory.integral_eq_zero_of_ae ((h n).mono fun x m => max_eq_right (sub_nonpos.2 (pow_le_one₀ m.1 m.2)))).trans_le p.le⟩

end
end Maass.Remote.DivisorConstruction.Interpolate
