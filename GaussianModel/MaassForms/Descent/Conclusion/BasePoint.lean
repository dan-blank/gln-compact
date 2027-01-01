import GaussianModel.MaassForms.Descent.Conclusion.RationalElements
import GaussianModel.MaassForms.Descent.Conclusion.Reduction

namespace Maass.Descent
open GaussianFoundations GaussianFoundations.Galois Filter Topology Pointwise

variable {G : HaarGroup} {P P' : Type} [MulAction G P] [Points G P] [MulAction G P'] [Points G P'] {x : P}

theorem mem_farAt_iff {s : Set G} : s ∈ farAt G x ↔ ∃ K : Set G, IsCompact K ∧ ∀ g ∉ s, ∃ k ∈ K, g • x = k • x := by
  constructor
  · rintro ⟨t, ⟨K, F, c, f, h⟩, l⟩
    let u := Function.invFun (· • x : G → P)
    refine ⟨K * u '' F, c.mul (f.image u).isCompact, fun g n => ?_⟩
    obtain ⟨k, a, y, b, e⟩ := h fun z => n (l z)
    have : u y • x = y := Function.invFun_eq (f := (· • x : G → P)) ⟨k⁻¹ * g, by rw [mul_smul, inv_smul_eq_iff]; exact e.symm⟩
    exact ⟨k * u y, ⟨k, a, _, ⟨y, b, rfl⟩, rfl⟩, by rw [mul_smul, this]; exact e.symm⟩
  · rintro ⟨K, c, h⟩
    refine ⟨(K • {x})ᶜ, ⟨K, {x}, c, by simp, by simp⟩, fun g n => by_contra fun z => n ?_⟩
    obtain ⟨k, m, e⟩ := h g z
    exact ⟨k, m, x, rfl, e.symm⟩

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {C : Curve Ω G P} {v : C.Var} {ℬ ℬ' : Set (Ω.Sub Unit)}

end Maass.Descent
