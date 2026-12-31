import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.ProSigmaRigidity.FixedFieldDescent
import AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.StabilizerIsInertia
import AnabelianGeometry.Foundations.Curves.ReductionLifting.PlaceBelow

noncomputable section

namespace PadicSections
namespace G
namespace ProSigmaTower

open B HR

theorem exists_valuation_sub_constant_lt_one₂ {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    [IsAlgClosed k] (hF : IsFunField k L) [Algebra.IsAlgebraic L A] (O : ValuationSubring A) (hO : O ≠ ⊤)
    (hk : ∀ c : k, algebraMap L A (algebraMap k L c) ∈ O) (a : A) (ha : a ∈ O) :
    ∃ c : k, O.valuation (a - algebraMap L A (algebraMap k L c)) < 1 := by
  set f := algebraMap L A
  let V0 : HPlace k L := ⟨O.comap f, fun c => hk c, comap_ne_top_of_isAlgebraic₂ O hO⟩
  have hdeg : V0.deg = 1 := PadicSections.K.place_deg_eq_one_of_isAlgClosed₄ hF V0
  have hres : ∀ x : L, O.valuation (f x) ≤ 1 →
      ∃ c : k, O.valuation (f x - f (algebraMap k L c)) < 1 := by
    intro x hx
    have hx' : x ∈ V0.1 := (O.valuation_le_one_iff _).1 hx
    obtain ⟨c, hc⟩ := exists_valuation_sub_const_lt_one_of_deg_one₂ V0 hdeg hx'
    refine ⟨c, ?_⟩
    have := (valuation_comap_lt_one_iff₁₆ f O _).1 hc
    rwa [map_sub] at this
  exact towersResA_main (k := k) O hk hres a (Algebra.IsAlgebraic.isAlgebraic a) ha

theorem valuation_sub_lt_one_of_stabilises {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    [IsAlgClosed k] (hF : IsFunField k L) [Algebra.IsAlgebraic L A] (O : ValuationSubring A) (hO : O ≠ ⊤)
    (hk : ∀ c : k, algebraMap L A (algebraMap k L c) ∈ O) (σ : A ≃ₐ[L] A) (hσ : ∀ a, σ a ∈ O ↔ a ∈ O)
    (a : A) (ha : a ∈ O) : O.valuation (σ a - a) < 1 := by
  obtain ⟨c, hc⟩ := exists_valuation_sub_constant_lt_one₂ hF O hO hk a ha
  have h1 := valuation_map_lt_one_of_stabilizes O σ hσ hc
  have hcc : σ (algebraMap L A (algebraMap k L c)) = algebraMap L A (algebraMap k L c) := σ.commutes _
  rw [map_sub, hcc] at h1
  have h2 : σ a - a = (σ a - algebraMap L A (algebraMap k L c)) - (a - algebraMap L A (algebraMap k L c)) := by
    ring
  rw [h2]
  exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt h1 hc)

end ProSigmaTower
end G
end PadicSections
