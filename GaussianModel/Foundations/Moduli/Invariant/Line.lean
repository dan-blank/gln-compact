import GaussianModel.Foundations.Moduli.Invariant.Field

noncomputable section
namespace GaussianFoundations.Moduli
open Lin.Sub Filter Topology Galois Set Invariants
open Lines (Flags)
variable {Ω : Lin} [Tensor Ω] {α β β' ι κ : Type} [Finite α] [Finite β] [Finite β'] [Finite ι] [Finite κ] {R : Set Site} {t : ℝ}

theorem Invariants.integral_eq {E : Flag (Ω.Sub ι)} (h : E.LawSupportedIn (Icc 0 1)) (Z) : ∫ a in (0 : ℝ)..1, rk (E a ⊓ Z) = E.meanOn Z := by
  obtain ⟨top, bot⟩ := Flag.lawSupportedIn_Icc_iff.1 h
  rw [intervalIntegral.integral_of_le zero_le_one, ← MeasureTheory.integral_indicator measurableSet_Ioc, Flag.meanOn]
  congr 1; ext s
  rcases le_or_gt s 0 with l | l
  · simp [l, top_unique (top ▸ E.antitone l)]
  · simp +contextual [l, l.not_ge, bot]

namespace Rough
variable {V : Rough Ω β} {V' : Rough Ω β'} {k : Class Ω}

def HasLeg.gen (h : V.HasLeg t) (a : ℝ × ℝ × ℝ) : h.leg.lin.Sub Unit := h.leg.induce ((V.step a ⊓ V.A t).right Unit)

omit [Tensor Ω] in
theorem HasLeg.lift_gen (h : V.HasLeg t) (p : 0 < t) (a) : h.leg.lift (h.gen a) = (V.step a ⊓ V.A t).right Unit :=
  HasLeg.lift_steps (p := ⟨t, p, fun _ => a⟩) h

theorem HasLeg.eval_eq (h : V.HasLeg t) (p : 0 < t) (o : V.In (On R)) (l : k ≤ On Rᶜ) (e : Expr k (fun _ : ℝ × ℝ × ℝ => Unit) ι) :
    e.eval ((h.times o).toPHom.restrict l) h.gen = (h.leg.lax e.K).relImage (h.leg.induce (V.steps ⟨t, p, fun a => e.g a.1⟩)) := by
  refine congrArg (h.leg.lax e.K).relImage (Lin.Sub.ext fun x => ?_)
  obtain ⟨x, rfl⟩ := h.leg.cls_surjective x
  rw [← h.leg.flat_mem_lift (h.leg.induce _), HasLeg.lift_steps (p := ⟨t, p, _⟩) h, mem_sigma]
  refine (forall_congr' fun a => (h.leg.flat_mem_lift (h.gen (e.g a)) (t := fun i => x ⟨a, i⟩)).symm).trans ?_
  simp only [h.lift_gen p, steps, mem_right, Lin.Sub.mem_pi, Sigma.forall]; rfl

end Rough

variable [Complete Ω] [Tripod.Theory] (A : Flags Ω) [a : A.IsLine]

end GaussianFoundations.Moduli
