import Mathlib

noncomputable section

namespace PadicSections
namespace K
namespace FrobeniusFixedPrimeField

open Polynomial

theorem bij {k W : Type} [Field k] [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    {q : ℕ} (hq : q.Prime) (ψ : W →+ W) (hinj : Function.Injective ψ)
    (hs : ∀ (c : k) (w : W), ψ (c ^ q • w) = c • ψ w) : Function.Bijective ψ := by
  refine ⟨hinj, ?_⟩
  let b := Module.finBasis k W
  have hli : LinearIndependent k (fun i => ψ (b i)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h1 : ψ (∑ j, g j ^ q • b j) = 0 := by
      rw [map_sum]
      simpa only [hs] using hg
    have h2 : ∑ j, g j ^ q • b j = 0 := hinj (by rw [h1, map_zero])
    have h3 := Fintype.linearIndependent_iff.mp b.linearIndependent (fun j => g j ^ q) h2 i
    exact pow_eq_zero_iff hq.ne_zero |>.mp h3
  have htop := hli.span_eq_top_of_card_eq_finrank' (by simp)
  intro w
  have hw : w ∈ Submodule.span k (Set.range fun i => ψ (b i)) := by rw [htop]; trivial
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun k).mp hw
  refine ⟨∑ i, c i ^ q • b i, ?_⟩
  rw [map_sum, ← hc]
  simp only [hs]

end FrobeniusFixedPrimeField
end K
end PadicSections
