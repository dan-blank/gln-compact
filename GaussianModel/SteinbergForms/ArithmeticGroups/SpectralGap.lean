import GaussianModel.SteinbergForms.ArithmeticGroups.HoweMoore.SmallCoefficient
import GaussianModel.SteinbergForms.ArithmeticGroups.Places.FiniteCompletion

namespace SteinbergForms

open NumberField GaussianFoundations.Ideles Filter Topology MeasureTheory
open IsLattice (Mixing Periodic prob)
open scoped MatrixGroups

set_option linter.unusedSectionVars false

namespace IsLattice
variable {Λ X α : Type*} [Group Λ] [Countable Λ] [Group X] [TopologicalSpace X] [IsTopologicalGroup X] [MeasureSpace X] [BorelSpace X] [T2Space X]
  [SecondCountableTopology X] (d : Λ →* X) [IsLattice d] (ι : α → X)

def Gap : Prop := ∀ ε > 0, ∃ S : Finset α, ∀ f g : X → ℝ, Periodic d f → Measurable f → Measurable g → (∀ x, |f x| ≤ 1) → (∀ x, |g x| ≤ 1) →
  ∃ s ∈ S, |∫ x, f (x * ι s) * g x ∂prob d - (∫ x, f x ∂prob d) * ∫ x, g x ∂prob d| ≤ ε

variable {d ι}

end IsLattice

private theorem infinite_place (K : Type) [Field K] [NumberField K] : Infinite (Place K) := by
  have (p : Nat.Primes) : ∃ v : Place K, v.asIdeal.comap (algebraMap ℤ _) = .span {(p.1 : ℤ)} := by
    have := Fact.mk p.2
    obtain ⟨Q, m, e⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 K) (Ideal.span {(p.1 : ℤ)})
    exact ⟨⟨Q, m.isPrime, Ideal.ne_bot_of_liesOver_of_ne_bot (p := Ideal.span {(p.1 : ℤ)}) (by simpa using p.2.ne_zero) Q⟩, e.over.symm⟩
  choose v h using this
  refine .of_injective v fun p q e => Subtype.ext ?_
  exact Int.associated_iff_natAbs.1 (Ideal.span_singleton_eq_span_singleton.1 ((h p).symm.trans (e ▸ h q)))

section
variable [Base] {B : Type} [DivisionRing B] [Algebra F B] [Cyclic B] {S : Finset (Place F)} {X : Type} [Group X] [TopologicalSpace X] [IsTopologicalGroup X]
  [MeasureSpace X] [BorelSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
  [(volume : Measure X).IsHaarMeasure] [(volume : Measure X).IsMulRightInvariant]

open Matrix.SpecialLinearGroup (transvection) in
theorem DirectFactor.gap (P : DirectFactor X (NormOneGroup B (Away S))) (d : Gamma B →* X) [IsArith d] : IsLattice.Gap d P.incl := fun ε pos => by
  classical
  have := infinite_place F
  obtain ⟨N, big⟩ := exists_lt_nsmul (pow_pos pos 2) 64
  obtain ⟨v, ⟨s, -⟩, u⟩ := ((eventually_split B S).and (eventually_norm_sub_nat N)).exists
  obtain ⟨r, l⟩ := NormedField.exists_one_lt_norm (v.adicCompletion F)
  let w (t : ℕ) : SL(n, v.adicCompletion F) := transvection one_ne_zero t
  refine ⟨(Finset.range N).image fun t => s.sl ((w t)⁻¹ * transvection zero_ne_one r * w t), fun f g p a b a' b' => ?_⟩
  obtain ⟨t, m, h⟩ := (P.trans s.directFactor).exists_independent d zero_ne_one l pos.le (by simpa using big) u p ⟨a, a'⟩ ⟨b, b'⟩
  exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_range.2 m), h⟩

theorem SplitPrime.gap {p : ℕ} [Fact p.Prime] (P : SplitPrime B p) : IsLattice.Gap P.diag fun s : P.G => (s, 1) := DirectFactor.fst.gap _

end

theorem Γ.gap [Datum] : IsLattice.Gap Γ.diag fun s : G => (s, 1) := DirectFactor.fst.gap _

end SteinbergForms
