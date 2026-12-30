import AbcConjecture.NumberFields.Effective.Scale.StatementPrerequisites
import AbcConjecture.NumberFields.Effective.RulesAtOnePrime.LengthStatement
import AbcConjecture.NumberFields.Effective.NumericalConstants
import AbcConjecture.Foundations.Models.FiltrationModel
import AbcConjecture.Foundations.WittJets.ExactJets.Existence

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.E.Scale
open AbcFoundations AbcFoundations.Heights HCone AbcNumberFields.E.Rep AbcNumberFields.E.Exact
open AbcNumberFields.G (Blk BlockVariableName)

theorem anchorExists_of (rungs : RungCombinatorics) (ref : ExistsBoxesWithCanonicalReps) (good : GoodExists) (lat : LatticeFacts) (top : AnchorTop)
    (gain : AnchorGain) (small : AnchorSmall) (ray : AnchorRay) (shear : AnchorShear) (moves : AnchorMoves) :
    AnchorExists := by
  intro A d n ι _ _ K dep τ hK sh cuts M hc hM hM'
  obtain ⟨R⟩ := ref K dep τ hK sh
  obtain ⟨q, m, hq, ndvd, clean⟩ := good K dep τ hK sh R cuts M hc hM hM'
  obtain ⟨mx, mv, mv0, off⟩ := moves K dep τ hK.num sh R q m hq
  have r := rungs K dep τ hK.num sh
  have gap : ∀ β, (sz K dep ∘ base K dep τ) (β, true) + K.zX ≤ (sz K dep ∘ base K dep τ) (β, false) := fun β => by
    have e := r.size_rung β _ (r.effectiveRungBounds (G.Blk.l β)).2.1
    have hJ : 0 ≤ K.J := le_trans (by positivity) hK.num.J_ge
    have h₁ : 0 ≤ K.J / (K.Q : ℝ) ^ 12 := by positivity
    have h₂ : 0 ≤ (rr K τ (G.Blk.l β) : ℝ) * K.L := by unfold Ctx.L; positivity
    change K.zX + K.zX ≤ sz K dep (rung K dep β (rr K τ (G.Blk.l β)))
    linarith [hK.num.zs.2.2.2.1]
  refine ⟨⟨q, R.pt q m, R.F, sz K dep ∘ base K dep τ, fun l => m * rr K τ l, mv, hq.mem,
    ((A.pl q).nu_ray_laws _ 0).2.1, R.confF, fun α => r.size _, gap, mx, mv0, fun z hz => (off z hz).2,
    (lat K dep τ hK.num sh R q m hq).2.2, top K dep τ hK.num sh R q m hq, gain K dep τ hK.num sh R q m hq,
    small K dep τ hK.num sh R q m hq⟩, ndvd, fun ω hω hτ => ⟨R.auxiliaryPrimeLattice q m ω, ((A.pl q).nu_ray_laws _ 0).2.1,
    ray K dep τ hK.num sh R q m hq ω hτ (clean ω hω), fun z hz supp =>
      shear K dep τ hK.num sh R q m hq ω z _ supp (off z hz).1⟩⟩

theorem order_le_of_hyp {T : Template} {s : WittJets.Scale} {m : ℕ} (hyp : MachineQ.Hyp T s m) :
    T.n ≤ m ∧ 0 < T.n ∧ 100 ≤ 100 * m ^ 3 ∧ T.n ≤ 100 * m ^ 3 := by
  have nm : T.n ≤ m := hyp.wf.card.2.1.trans hyp.k
  have m1 : 1 ≤ m := hyp.wf.card.2.2.trans_le hyp.k
  have n0 : 0 < T.n := let ⟨l⟩ := hyp.wf.ne; (hyp.wf.dep l).1.trans_le (hyp.wf.dep l).2
  have m3 : m ≤ m ^ 3 := Nat.le_self_pow (by norm_num) m
  exact ⟨nm, n0, by omega, by omega⟩

end AbcNumberFields.E.Scale
