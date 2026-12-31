import GaussianModel.MaassForms.Reduction.ValuationRanks.UniformiserPowers
import GaussianModel.MaassForms.Reduction.ValuationRanks.Frobenius
import GaussianModel.MaassForms.Reduction.ValuationRanks.Langton

namespace Maass.Reduction.ValuationRanks.Valuations
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Places GaussianFoundations.Integers Lin.Sub Filter Topology MeasureTheory
noncomputable section

variable {L : Lin} [World L] [Sheaves L] [Places L] {Θ : Integers.Theta L} {Z : Flow} {ι κ : Type} [Finite ι] [Finite κ] {v : L.Place} {ϖ : Powers v} {p : ℕ}

def numbersOf {τ : Scale} (𝓦 : Wide τ ℚ L) (h : ∀ p, Θ.primes.div p = 𝓦.div (spot p)) (p) : Numbers (Θ.primes.div p) := h p ▸ numbers p 𝓦

theorem ae_ord_pos (p) : ∀ᵐ v ∂placesOver Θ.primes p, 0 < ord (Θ.primes.div p) v :=
  (Motives.ae_liesOver Θ.primes p).mono fun v h => by simp [ord, h.hasOrder.ordAt, h.pos.le, h.pos]

variable [Integers.Large L]

theorem ae_sound (N : ∀ p, Numbers (Θ.primes.div p)) :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ᵐ v ∂placesOver Θ.primes p, OnOrbit Θ p v → ∃ o : 0 < ord _ v, Sound Θ p ((N p).powers o) := by
  filter_upwards [(Nat.cofinite_eq_atTop ▸ Nat.Primes.coe_nat_injective.tendsto_cofinite).eventually (eventually_oneOrbit Θ)] with p h
  filter_upwards [ae_ord_pos p, (placesOver_ac _ p).ae_le ((N p).ae_sound Θ p.2.one_lt (h p.2))] with v o h k using ⟨o, h o k⟩

theorem likely_sound (N : ∀ p, Numbers (Θ.primes.div p)) :
    ∀ᶠ x : PrimePlace L in likely Θ.primes, ∃ o : 0 < ord (Θ.primes.div x.1) x.2, Sound Θ x.1 ((N x.1).powers o) := by
  have := likely_of_ae (Q := fun x : PrimePlace L => OnOrbit Θ x.1 x.2 → ∃ o : 0 < ord (Θ.primes.div x.1) x.2, Sound Θ x.1 ((N x.1).powers o)) (ae_sound N)
  filter_upwards [this, Primes.likely_moved Θ, ThetaPeriods.period Θ.cover.toAbove] with x h a b using h ⟨a, b _ _⟩

namespace Sound
variable (h : Sound Θ p ϖ) {N : SubField L} {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
include h

theorem frobenius (l : 1 < p) (N : Cover Θ Z) : ∃ z ∈ N.act.periods v, Z.pos z = Real.log p ∧ ϖ.Multiplies ϖ (N.act z) p ∧
    ∀ {ι : Type} [Finite ι] {X : L.Sub ι}, N.field X → ϖ.Agree (N.act z X) X := by
  have e {z} (e : Z.pos z = Real.log p) {ι : Type} [Finite ι] {X : L.Sub ι} : Θ.field X → N.act z X = Fr Θ (Real.log p) X := N.apply_eq Θ.cover.toAbove e
  obtain ⟨g, a⟩ := h.exists_frobenius N.galExt _ (e (Z.pos_real _))
  have pos : Z.pos (g * Z.real (Real.log p)) = Real.log p := by rw [Z.pos_mul, Z.pos_real, show Z.pos g = 0 from g.2, zero_add]
  have a {ι : Type} [Finite ι] {X : L.Sub ι} (m : N.field X) : ϖ.Agree (N.act (g * Z.real (Real.log p)) X) X := N.act.mul_apply _ _ m ▸ a m
  exact ⟨_, fun _ _ _ m => (a m).val_eq, pos, (h.multiplies l N.le _ (e pos) a).2, a⟩

end Sound

end
end Maass.Reduction.ValuationRanks.Valuations
