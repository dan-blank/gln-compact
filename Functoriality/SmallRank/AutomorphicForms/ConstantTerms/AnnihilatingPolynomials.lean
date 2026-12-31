import Functoriality.SmallRank.AutomorphicForms.ConstantTerms.Main
import Functoriality.SmallRank.AutomorphicForms.ConstantTerms.SplitCentre02
section
noncomputable section
namespace SymplecticTransfer.HeckeIntegralRelation
open CellEstimates.MirabolicSeriesAndConstantTerms CellEstimates.ExpPolynomialsAndLatticeHeights
theorem polyShift_rev {N : ℕ} (a : Fin N → ℂ) {c : ℂ} (hc : c ≠ 0) :
    ∃ Q : Polynomial ℂ, Q.eval 0 ≠ 0 ∧ ∀ (B : Type) [AddCommGroup B] [Module ℂ B] (α : ℝ) (υ : ℝ → B),
      (∀ x, c • υ (x - N * α) + ∑ j : Fin N, a j • υ (x - (j : ℕ) * α) = 0) → polyShift Q α υ = 0 := by
  refine ⟨Polynomial.monomial 0 c + ∑ j : Fin N, Polynomial.monomial (N - j) (a j), ?_, ?_⟩
  · rw [Polynomial.eval_add, Polynomial.eval_finsetSum, Finset.sum_eq_zero fun j _ => by
      rw [Polynomial.eval_monomial, zero_pow (by have := j.2; omega), mul_zero]]
    simpa using hc
  · intro B _ _ α υ h
    funext x
    let T : Polynomial ℂ →ₗ[ℂ] B :=
      Polynomial.lsum fun k => LinearMap.toSpanSingleton ℂ B (υ (x + k * α))
    have e : ∀ Q, polyShift Q α υ x = T Q := fun Q => rfl
    have e2 : ∀ k a, T (Polynomial.monomial k a) = a • υ (x + k * α) := fun k a => by
      simp only [T, Polynomial.lsum_apply]
      rw [Polynomial.sum_monomial_index] <;> simp
    rw [e, map_add, map_sum]
    simp only [e2]
    refine Eq.trans ?_ (h (x + N * α))
    congr 1
    · simp
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [Nat.cast_sub j.2.le]; congr 2; ring
theorem mid {r : ℕ} (α β : Fin r → ℝ) (Q Q' : Fin r → Polynomial ℂ)
    (hi : ∀ i, Irrational (α i / β i)) (hQ : ∀ i, (Q i).eval 0 ≠ 0) (hQ' : ∀ i, (Q' i).eval 0 ≠ 0)
    {G Gf X B Y : Type} [Group G] [AddCommGroup X] [Module ℂ X] [NormedAddCommGroup B]
    [NormedSpace ℂ B] [CompleteSpace B] (A : Multiplicative (Fin r → ℝ) →* G) (InQ : Y → G → Prop)
    (ρ : Y → B →ₗ[ℂ] B) (j : Gf → G) (R : Gf → X → X) (P : Submodule ℂ X) (H : X →ₗ[ℂ] G → B)
    (Sph : Set X) (K : Set Gf) (G0 : Set G)
    (hA : ∀ t y p, InQ y p → InQ y (A t * p * (A t)⁻¹))
    (cH : ∀ ξ ∈ P, ∀ g, Continuous fun z => H ξ (A (.ofAdd z) * g))
    (eH : ∀ ξ ∈ P, ∀ y p g, InQ y p → H ξ (p * g) = ρ y (H ξ g))
    (rH : ∀ ξ ∈ P, ∀ g h, H (R h ξ) g = H ξ (g * j h)) (H0 : ∃ ξ ∈ P, H ξ ≠ 0)
    (hS : ∀ ξ ∈ Sph, ξ ∈ P) (hK : ∀ ξ ∈ Sph, ∀ κ ∈ K, R κ ξ = ξ)
    (hgen : P ≤ Submodule.span ℂ {x | ∃ h, ∃ ξ ∈ Sph, x = R h ξ})
    (hIw : ∀ g, ∃ y p t, ∃ g₀ ∈ G0, ∃ κ ∈ K, InQ y p ∧ g = p * A t * g₀ * j κ)
    (hHe : ∀ ξ ∈ Sph, ∀ g ∈ G0, ∀ i, Kills (Q i) i (α i) (fun z => H ξ (A (.ofAdd z) * g)) ∧
      Kills (Q' i) i (β i) (fun z => H ξ (A (.ofAdd z) * g))) :
    ∃ (s : Fin r → ℂ) (H' : X →ₗ[ℂ] G → B), (∃ ξ ∈ P, H' ξ ≠ 0) ∧
      (∀ ξ ∈ P, ∀ y p g t, InQ y p → H' ξ (p * A (.ofAdd t) * g) =
        Complex.exp (∑ i, s i * t i) • ρ y (H' ξ g)) ∧
      ∀ ξ ∈ P, ∀ g h, H' (R h ξ) g = H' ξ (g * j h) := by
  obtain ⟨E, fd, dE, st, hE⟩ := multi r α β Q Q' hi hQ hQ'
  have mv : ∀ ξ ∈ P, ∀ g y p, InQ y p → ∀ z t : Fin r → ℝ,
      H ξ (A (.ofAdd z) * (p * A (.ofAdd t) * g)) = ρ y (H ξ (A (.ofAdd (z + t)) * g)) :=
    fun ξ hξ g y p hp z t => by
    rw [← eH ξ hξ y _ _ (hA (.ofAdd z) y p hp), ofAdd_add, map_mul]
    group
  have all : ∀ ξ ∈ P, ∀ g, InTensor E fun z => H ξ (A (.ofAdd z) * g) := by
    have h1 : ∀ ξ ∈ Sph, ∀ g, InTensor E fun z => H ξ (A (.ofAdd z) * g) := by
      intro ξ hξ g
      obtain ⟨y, p, t, g₀, hg₀, κ, hκ, hp, rfl⟩ := hIw g
      have := ((hE B _ (cH ξ (hS ξ hξ) g₀) (fun i => (hHe ξ hξ g₀ hg₀ i).1)
        (fun i => (hHe ξ hξ g₀ hg₀ i).2)).shift st t.toAdd).map (ρ y)
      convert this using 2 with z
      rw [← mul_assoc, ← rH ξ (hS ξ hξ), hK ξ hξ κ hκ]
      exact mv ξ (hS ξ hξ) g₀ y p hp z t.toAdd
    intro ξ hξ
    have hξ' := hgen hξ
    clear hξ
    induction hξ' using Submodule.span_induction with
    | mem x h =>
      obtain ⟨h, ξ, hξ, rfl⟩ := h
      intro g; simpa only [rH ξ (hS ξ hξ), mul_assoc] using h1 ξ hξ (g * j h)
    | zero => exact fun g => ⟨0, 0, 0, by simp, by simp⟩
    | add x y _ _ h1 h2 => intro g; rw [map_add]; exact (h1 g).add (h2 g)
    | smul c x _ h => intro g; rw [map_smul]; exact (h g).map (c • LinearMap.id)
  obtain ⟨D, s, ⟨⟨ξ₀, g₀⟩, z₀, h0⟩, hD⟩ := exists_D dE st
    (fun (i : P × G) z => H i.1.1 (A (.ofAdd z) * i.2)) (fun i => all i.1.1 i.1.2 i.2) (by
      obtain ⟨ξ, hξ, h⟩ := H0
      obtain ⟨g, hg⟩ := Function.ne_iff.1 h
      exact ⟨(⟨ξ, hξ⟩, g), 0, by simpa using hg⟩)
  let H' : X →ₗ[ℂ] G → B := D.sum fun t c => c • (LinearMap.funLeft ℂ B (A (.ofAdd t) * ·)).comp H
  have eH' : ∀ ξ g, H' ξ g = D.sum fun t c => c • H ξ (A (.ofAdd t) * g) := fun ξ g => by
    simp [H', Finsupp.sum, LinearMap.sum_apply, Finset.sum_apply]
  refine ⟨s, H', ⟨ξ₀.1, ξ₀.2, fun h => h0 ?_⟩, fun ξ hξ y p g t hp => ?_, fun ξ hξ g h => ?_⟩
  · have := eH' ξ₀ (A (.ofAdd z₀) * g₀)
    rw [h] at this
    simpa only [← mul_assoc, ← map_mul, ← ofAdd_add, add_comm z₀, Pi.zero_apply] using this.symm
  · have := congrArg (ρ y) (hD (⟨ξ, hξ⟩, g) 0 t)
    simp only [zero_add, map_smul] at this
    rw [eH', eH', ← this]
    simp only [mv ξ hξ g y p hp, Finsupp.sum, map_sum, map_smul, add_comm t]
  · simp only [eH', rH ξ hξ, mul_assoc]
end SymplecticTransfer.HeckeIntegralRelation
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped TensorProduct
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer.HeckeIntegralRelation
open AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ} {b0 : ℝ}
  {β : Blocks n} {φ : Datum F S0 n b0} {ψ : GlobalAddCharacter F S0}
theorem levi_cont' {A : Type} [CommRing A] [TopologicalSpace A] :
    Continuous (β.levi : _ → GL (Fin n) A) := by
  refine cont_gl (fun a b => ?_) fun a b => ?_
  · change Continuous fun l : ∀ i, GL (β.B i) A => β.leviMatrix (fun i => (l i).val) a b
    unfold Blocks.leviMatrix
    split_ifs
    exacts [(gl_entry_cont _ _).comp (continuous_apply _), continuous_const]
  · change Continuous fun l : ∀ i, GL (β.B i) A => β.leviMatrix (fun i => ((l i)⁻¹).val) a b
    unfold Blocks.leviMatrix
    split_ifs
    exacts [(gl_inv_entry_cont _ _).comp (continuous_apply _), continuous_const]
end SymplecticTransfer.HeckeIntegralRelation
end
end
