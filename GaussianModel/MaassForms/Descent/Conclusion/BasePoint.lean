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

theorem Separates.translate (h : Separates v x ℬ) (r : v.Rational x) (a : G) (m : ∀ B ∈ ℬ, v.field B ∧ ∃ u, v.tr u B ∈ ℬ') :
    Separates v (a • x) ℬ' := by
  intro F _ p σ e t
  let q := p.comp (v.tr a⁻¹).toPPoint fun _ _ _ => v.field_tr _
  have eq {ι : Type} [Finite ι] (X : Ω.Sub ι) : q X = p (v.tr a⁻¹ X) := rfl
  have fix {ι : Type} [Finite ι] {X : Ω.Sub ι} (c : v.const X) : q X = p X := by rw [eq, v.tr_apply, v.val_const _ c]
  have := h F q σ ⟨e.le, fun c => (fix c).trans (e.eq c)⟩ fun B b => by
    obtain ⟨f, u, b⟩ := m B b
    have : Tendsto (fun g => u⁻¹ * g * a⁻¹) (farAt G x) (farAt G (a • x)) :=
      tendsto_comap_iff.2 (((tendsto_smul_far u⁻¹).comp tendsto_comap).congr fun g => by simp [mul_smul])
    refine ((t _ b).comp this).congr fun g => ?_
    rw [Function.comp, fix (v.const_val (r.smul g) f), eq, v.tr_tr _ _ f, v.tr_tr _ _ f, v.val_tr _ _ f]
    simp [mul_assoc, mul_smul]
  intro ι _ X f
  have := this ι _ (v.field_tr a f)
  rwa [fix (v.const_val r (v.field_tr a f)), eq, v.tr_tr _ _ f, v.val_tr _ _ f, mul_inv_cancel, v.tr_one f] at this

end Maass.Descent
