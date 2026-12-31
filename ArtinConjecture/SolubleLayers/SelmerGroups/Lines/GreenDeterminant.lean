import ArtinConjecture.SolubleLayers.SelmerGroups.Lines.GreenMatrix
import ArtinConjecture.SolubleLayers.SelmerGroups.Lines.GreenSkewSymmetry
import ArtinConjecture.SolubleLayers.SelmerGroups.SelmerBundles.Main

namespace ArtinSoluble.MatRep.Lined
open Matrix Lines Charts Module

variable {p : ℕ} [Fact p.Prime] {A A' R R' ι ι' ν : Type} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CommRing A'] [IsLocalRing A'] [IsNoetherianRing A']
  [IsAdicComplete (IsLocalRing.maximalIdeal A') A'] [CommRing R] [CommRing R'] [Algebra A R]
  [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] [Fintype ν] [DecidableEq ν]
  {E : ImagQuad p} {K : LimitField p} {ρ : MatRep K.toSubgroup ν R} {S Z : Set (Place p)} {Q : ι → Marked p}
  {ℓ : ι → ν → R} {e : ι → ν → R}

theorem mem_cocycles_of_s (h : ρ.Lined A E S Z Q ℓ) {k : K.toSubgroup → ν → R} (hk : k ∈ ρ.cocycles A (S ∪ primes K Q))
    (h0 : ∀ i, sf K Q ℓ k (.inl i) = 0) : k ∈ ρ.cocycles A S := by
  refine lower hk (fun g hg x => by simp [h.rep.unr g hg]) fun w hw hS => ?_
  obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hw.resolve_left hS)
  refine ⟨_, h.new.deep i, h.new.not_mem i, hi, (h.line i).isBlock.ker_inj _ (h0 i) ?_⟩
  simpa [h.τ_eq, sub_eq_zero] using (Lines.rel hk (h.new.deep i)).symm

variable {κ : Type} [Field κ] [Algebra A κ] {ρ : MatRep K.toSubgroup ν κ} {ℓ : ι → ν → κ} {Z' : Set (Place p)}

end ArtinSoluble.MatRep.Lined
