import AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionOne.Part25

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions
open ProPGrothendieck.MeasureValuedCocycles IntermediateField Filter Topology Module
variable {p : ℕ} [Fact p.Prime] {K Ω Ω' Γ : Type} [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω] [Field Ω'] [Algebra Ω Ω'] [IsAlgClosed Ω'] [Group Γ] [TopologicalSpace Γ] [Pf Γ]
  {r : ℕ} {C : Fin r → IntermediateField Ω Ω'} {π : Γ →* Ω ≃ₐ[K] Ω} {σ : Γ →* Equiv.Perm (Fin r)} {a : Γ → Fin r → RingAut Ω'} {ρ : Γ → End ℂ_[p] (AbsoluteGenusZero.CurveHomProduct p C)}
omit [NumberField K] [IsAlgClosure K Ω] in
theorem cyclotomicCharacter_eq_cy_of_restrict [IsAlgClosed Ω] [CharZero Ω] (s : Ω' ≃+* Ω') (g : Ω ≃ₐ[K] Ω) (h : ∀ c, s (algebraMap Ω Ω' c) = algebraMap Ω Ω' (g c)) : cyclotomicCharacter Ω' p s = cy p K Ω g := Units.ext (PadicInt.ext_of_toZModPow.1 fun n => by
  have : CharZero Ω' := charZero_of_injective_algebraMap (algebraMap Ω Ω').injective
  obtain ⟨ζ, z⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Ω (p ^ n)
  have y := z.map_of_injective (algebraMap Ω Ω').injective
  exact ZMod.val_injective _ (y.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) ((cyclotomicCharacter.spec p s _ y.1).symm.trans ((h ζ).trans ((congrArg _ (cyclotomicCharacter.spec p g.toRingEquiv _ z.1)).trans (map_pow ..))))))
variable (K) in
include K in
theorem isAlgebraic_int_of_algebraic_closure (c : Ω) : IsAlgebraic ℤ c :=
  have : Algebra.IsAlgebraic ℤ K := ⟨fun _ => (IsFractionRing.isAlgebraic_iff ℤ ℚ K).2 (Algebra.IsAlgebraic.isAlgebraic _)⟩
  (Algebra.IsAlgebraic.isAlgebraic (R := K) c).restrictScalars ℤ
variable (cπ : Continuous π) (oπ : IsOpen (π.range : Set (Ω ≃ₐ[K] Ω))) (h : ∀ i, Cv (C i) ∅ ∧ ∀ z ∈ C i, IsOpen {e | σ e i = i ∧ a e i z = z} ∧ ∀ e e', a (e' * e) i z = a e' (σ e i) (a e i z)) (sy : ∀ e, AbsoluteGenusZero.IsCurvePermutingAction C (π e) (σ e) (a e) (ρ e))
include cπ oπ h sy
omit cπ oπ h sy
end ProPGrothendieck.MotivicMarkedExtensions
