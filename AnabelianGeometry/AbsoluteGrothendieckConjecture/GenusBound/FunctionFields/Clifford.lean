import AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusBound.Statement
import AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.LinearSystems.BaseDivisorDegree
import AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFieldTheorems

namespace AbsoluteGrothendieck.W83.GenusFunctionFields

theorem cliffordRegularForms_of_finiteDimensional (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (M : Type) [Field M]
    [Algebra (RatFunc k) M] [FiniteDimensional (RatFunc k) M] [Algebra k M] [IsScalarTower k (RatFunc k) M] :
    CliffordGenusBound k M := by
  intro m N f hf hm hN hD
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  have h1 := FunctionFieldAdelesRiemannRoch.succ_le_dim_baseDivisor_of_linearIndependent f hf
  have h2 := FunctionFieldAdelesRiemannRoch.deg_linearSystemDivisor (k := k) f
  obtain ⟨-, -, hRR, -⟩ := FunctionFieldAdelesRiemannRoch.riemannRochTheorem_holds k M (FunctionFieldAdelesRiemannRoch.linearSystemDivisor k f)
  rcases Nat.eq_zero_or_pos (FunctionFieldAdelesRiemannRoch.dm k (FunctionFieldAdelesRiemannRoch.WW (FunctionFieldAdelesRiemannRoch.linearSystemDivisor k f))) with h0 | h0
  · rw [h0] at hRR
    push_cast at hRR
    omega
  · have hC := FunctionFieldAdelesRiemannRoch.cliffordInequality_holds₂ k M (FunctionFieldAdelesRiemannRoch.linearSystemDivisor k f) (by omega) h0
    omega

end AbsoluteGrothendieck.W83.GenusFunctionFields
