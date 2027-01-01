import GaussianModel.Foundations.Moduli.Subcurve.Main
import GaussianModel.Foundations.RiemannHypothesisAndCodes
import GaussianModel.Foundations.Integers.Main
import GaussianModel.Foundations.LargeExtensions.Splitting.Completion

noncomputable section
namespace GaussianFoundations.Moduli.Proper
open Lin.Sub Filter Topology Set Sheaf Places Graphs MeasureTheory Galois Moduli.Subcurve Rules
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {ι : Type} [Finite ι]

variable (Z) in
def up : Flow.line →* Z := Z.realHom
variable (Z) in
def axis : Set Z := {z | Z.phase z = 1}

theorem up_apply (t) : up Z t = Z.real (Flow.line.pos t) := rfl
@[simp] theorem down_up (t) : Z.toLine (up Z t) = t := Flow.line.ext (by simp [up_apply])
@[simp] theorem exp_up (t) : Z.exp (up Z t) = Flow.line.exp t := Z.exp_real _
@[simp] theorem up_mem (t) : up Z t ∈ axis Z := by simp [axis, up_apply, Flow.phase_apply, Flow.real_neg]
theorem up_down {z : Z} (h : z ∈ axis Z) : up Z (Z.toLine z) = z := by
  have := Z.real_mul_phase z
  rw [show Z.phase z = 1 from h, mul_one] at this
  simpa [up_apply] using this

theorem isOpen_axis [Finite Z.ker] : IsOpen (axis Z) := by
  convert (isOpen_discrete ({1} : Set Z.ker)).preimage (Z.continuous_phase.subtype_mk Z.pos_phase) using 1
  ext; exact ⟨fun h => Subtype.ext h, congrArg Subtype.val⟩

structure Forget (c : Curve L Z) where
  B : L.Sub Unit
  alg : c.Alg B
  bdl : Bdl B
  off : On c.σ.sitesᶜ B
  gen {P : Class L} : P.IsCopyClosedClass → P B → ∀ g : Z.ker, P (c.A g)

variable [Finite Z.ker]

theorem real_pure {c : Curve L Z} {y : c.Point} (n : y.Normal) : volume {v | ∃ s, y.Pure v (up Z s)} ≠ 0 := fun h => by
  refine (isOpen_axis (Z := Z)).measure_ne_zero volume ⟨_, up_mem 1⟩ ?_
  rw [← n.preserving.measure_preimage isOpen_axis.nullMeasurableSet, withDensity_apply_eq_zero y.measurable_unit.ennreal_ofReal]
  refine measure_mono_null ?_ h
  exact fun v ⟨p, m⟩ => ⟨Z.toLine (y.offset v), by rw [up_down m]; exact Curve.Point.pure_of_unit (by simpa using p)⟩

namespace Forget
variable {c : Curve L Z} (b : Forget c) {X Y : L.Sub ι} {φ φ' ψ : Flow.line → ℝ} {J : L.Place → ℝ}

def seed : Seed c := ⟨b.B, b.alg, b.bdl, b.off, fun u u' e =>
  let τ (u : Z) : PartialFieldEmb (⟨c.Alg, c.closed_alg, fun _ _ => c.alg_perm.2⟩ : SubField L) L := ⟨c.tr u, fun g _ _ => c.tr_perm _ g _⟩
  let F := Integers.agree (τ u) (τ u')
  have : c.tr u (c.A 1) = c.tr u' (c.A 1) := (b.gen (P := F.toClass) ⟨F.closed, F.perm_mem⟩ ⟨⟨b.alg, b.alg⟩, e⟩ 1).2
  c.injective (by simpa using this)⟩

def curve : Curve L .line where
  C := c.C
  A z := c.tr (up Z z) b.B
  bdl z := b.seed.curve.bdl _
  continuous := (c.continuous_tr _).comp (Z.continuous_real.comp Flow.line.continuous_pos)
  ht_le := ⟨ht b.B, fun z => by rw [(c.bundle_translate_and_height b.alg b.bdl _).2, mul_comm, exp_up]⟩
  injective s t e := by simpa using congrArg Z.toLine (b.seed.injective e)
  rk_translate u n g z K k := by simpa only [map_mul] using! b.seed.curve.rk_translate (up Z u) n g (fun i => up Z (z i)) K k
  σ := c.σ.restrict fun z => c.reg_of_alg (c.alg_tr _ b.alg)
  off z := c.on_tr _ b.off
  exists_generic D G l n n' := by
    obtain ⟨y, pure, d, const, copy⟩ := (c.normal.and (b.seed.eventually_dom l n n')).exists
    refine ⟨fun z => y (c.tr (up Z z) b.B), ⟨fun _ => y.const _, fun n g z K m k => ?_⟩,
      fun h => real_pure pure (measure_mono_null (by rintro v ⟨s, p⟩; exact ⟨s, fun z => by simpa only [map_mul] using! p.val_tr (up Z z) d⟩) h)⟩
    have a i : y.Dom (perm (g i) (c.tr (up Z (z i)) b.B)) := copy _ (m i) _
    refine .trans ?_ (y.emb.rk_eq (y.Dom.inf (y.Dom.pi a) (const k)))
    rw [y.emb.map_inf (y.Dom.pi a) (const k), y.emb.map_pi a]; simp [l k]

structure Over (y : c.Point) (y' : b.curve.Point) : Prop where
  fine : y.Fine
  fine' : y'.Fine
  dom : y'.Dom ≤ y.Dom
  apply {ι : Type} [Finite ι] (X : L.Sub ι) : y' X = y X
  pure {v s} : y.Pure v (up Z s) ↔ y'.Pure v s

end Forget
end GaussianFoundations.Moduli.Proper
