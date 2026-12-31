import AnabelianGeometry.Foundations.PadicGroups.Logarithm.BinomialEstimate

namespace PadicSections
namespace G
namespace Hzk
namespace PadicDivisibilityCompleteness

variable {p : ℕ} [hp : Fact p.Prime]

theorem padicInt_eq_zero_of_pow_dvd_all (a : ℤ_[p]) (h : ∀ k, (p : ℤ_[p]) ^ k ∣ a) : a = 0 := by
  by_contra ha
  have := (PadicInt.mem_span_pow_iff_le_valuation a ha (a.valuation + 1)).1
    (Ideal.mem_span_singleton.2 (h _))
  omega

variable {AA : Type} [Ring AA] [Algebra ℤ_[p] AA] [Module.Free ℤ_[p] AA] [Module.Finite ℤ_[p] AA]

theorem iff_coord {k : ℕ} {Y : AA} : IsDivisibleByPrimePow p k Y ↔
    ∀ i, (p : ℤ_[p]) ^ k ∣ (Module.Free.chooseBasis ℤ_[p] AA).equivFun Y i := by
  set b := Module.Free.chooseBasis ℤ_[p] AA
  constructor
  · rintro ⟨y, rfl⟩ i
    rw [map_smul, Pi.smul_apply, smul_eq_mul]; exact Dvd.intro _ rfl
  · intro h
    choose d hd using h
    refine ⟨b.equivFun.symm d, ?_⟩
    apply b.equivFun.injective
    rw [map_smul, LinearEquiv.apply_symm_apply]
    funext i; rw [hd i]; rfl

theorem inter {Y : AA} (h : ∀ k, IsDivisibleByPrimePow p k Y) : Y = 0 := by
  set b := Module.Free.chooseBasis ℤ_[p] AA
  apply b.equivFun.injective
  funext i
  rw [map_zero, Pi.zero_apply]
  exact padicInt_eq_zero_of_pow_dvd_all _ (fun k => iff_coord.1 (h k) i)

theorem smul_inj {c : ℤ_[p]} (hc : c ≠ 0) {x y : AA} (h : c • x = c • y) : x = y := by
  set b := Module.Free.chooseBasis ℤ_[p] AA
  apply b.equivFun.injective
  funext i
  have := congrFun (congrArg b.equivFun h) i
  simp only [map_smul, Pi.smul_apply, smul_eq_mul] at this
  exact mul_left_cancel₀ hc this

theorem ppow_ne (l : ℕ) : ((p : ℤ_[p]) ^ l) ≠ 0 :=
  pow_ne_zero _ (by exact_mod_cast hp.out.ne_zero)

theorem cancel {l k : ℕ} {Y : AA} (h : IsDivisibleByPrimePow p (l + k) (((p : ℤ_[p]) ^ l) • Y)) : IsDivisibleByPrimePow p k Y := by
  obtain ⟨y, hy⟩ := h
  refine ⟨y, smul_inj (ppow_ne (p := p) l) ?_⟩
  rw [hy, smul_smul, ← pow_add]

end PadicDivisibilityCompleteness
end Hzk
end G
end PadicSections
