import AnabelianGeometry.AbsoluteGrothendieckConjecture.TraceDistribution.Statement
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.UniformWeights.PadicPowers

namespace AbsoluteGrothendieck.CrossedHomProP.Inst
open AbsoluteGrothendieck.SecondMomentDistributions
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem exists_padicInt_continuous_hom_apply_one {P : Type} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
    [CompactSpace P] [T2Space P] [TotallyDisconnectedSpace P] (hP : ProP p P) (c : P) :
    ∃ e : Multiplicative ℤ_[p] →* P, Continuous e ∧ e (Multiplicative.ofAdd 1) = c := by
  obtain ⟨ψ, hψc, hψn⟩ := AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂.u0_ext p hP c
  have hd := PadicInt.denseRange_intCast (p := p)
  have hadd : ∀ x y : ℤ_[p], ψ (x + y) = ψ x * ψ y := by
    intro x y
    refine hd.induction_on₂ (p := fun x y => ψ (x + y) = ψ x * ψ y) ?_ ?_ x y
    · exact isClosed_eq (hψc.comp (continuous_fst.add continuous_snd))
        ((hψc.comp continuous_fst).mul (hψc.comp continuous_snd))
    · intro a b
      show ψ ((a : ℤ_[p]) + (b : ℤ_[p])) = ψ a * ψ b
      rw [← Int.cast_add, hψn, hψn, hψn, zpow_add]
  have h0 : ψ 0 = 1 := by simpa using hψn 0
  let e : Multiplicative ℤ_[p] →* P :=
    { toFun := fun u => ψ (Multiplicative.toAdd u)
      map_one' := by simp only [toAdd_one]; exact h0
      map_mul' := fun u v => by simp only [toAdd_mul]; exact hadd _ _ }
  refine ⟨e, hψc.comp continuous_toAdd, ?_⟩
  show ψ (Multiplicative.toAdd (Multiplicative.ofAdd 1)) = c
  rw [toAdd_ofAdd]
  simpa using hψn 1

end
end AbsoluteGrothendieck.CrossedHomProP.Inst
