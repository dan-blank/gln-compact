import Mathlib
import AnabelianGeometry.Foundations.ProfiniteGroups.LowerCentralSeries.Statement

noncomputable section

namespace PadicSections
namespace G
namespace CharactersSeparateAbelianization

open scoped Pointwise

variable {l : ℕ} [Fact l.Prime]

theorem sep {Q : Type} [CommGroup Q] [Finite Q] (hQ : IsPGroup l Q) (q : Q) (hq : q ≠ 1) :
    ∃ c : ℕ, ∃ f : Q →* Multiplicative (ZMod (l ^ (c + 1))), f q ≠ 1 := by
  obtain ⟨ι, _, p, hp, e, ⟨φ⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite (Additive Q)
  have hv : φ (Additive.ofMul q) ≠ 0 := by
    intro h
    apply hq
    have h1 : Additive.ofMul q = 0 := φ.injective (h.trans (map_zero φ).symm)
    exact h1
  obtain ⟨i, hi⟩ : ∃ i, φ (Additive.ofMul q) i ≠ 0 := by
    by_contra h
    push_neg at h
    exact hv (DFinsupp.ext h)
  obtain ⟨k, hk⟩ := hQ q
  have hpi : p i = l := by
    by_contra hne
    have hcop : Nat.Coprime (l ^ k) (p i ^ e i) :=
      Nat.Coprime.pow _ _ ((Nat.coprime_primes (Fact.out) (hp i)).2 (Ne.symm hne))
    have h0 : (l ^ k) • φ (Additive.ofMul q) = 0 := by
      rw [← map_nsmul]
      have : (l ^ k) • Additive.ofMul q = (0 : Additive Q) := by
        show Additive.ofMul (q ^ (l ^ k)) = Additive.ofMul 1
        rw [hk]
      rw [this, map_zero]
    have h1 : (Nat.cast (l ^ k) : ZMod (p i ^ e i)) * φ (Additive.ofMul q) i = 0 := by
      rw [← nsmul_eq_mul]
      have := congrArg (DFinsupp.evalAddMonoidHom i) h0
      rw [map_nsmul, map_zero] at this
      exact this
    exact hi (((ZMod.isUnit_iff_coprime _ _).2 hcop).mul_right_eq_zero.1 h1)
  have he : e i ≠ 0 := by
    intro h0
    apply hi
    have : Subsingleton (ZMod (p i ^ e i)) := by rw [h0, pow_zero]; infer_instance
    exact Subsingleton.elim _ _
  have heq : p i ^ e i = l ^ (e i - 1 + 1) := by
    rw [hpi, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 he)]
  let g : Additive Q →+ ZMod (l ^ (e i - 1 + 1)) :=
    (ZMod.ringEquivCongr heq).toAddMonoidHom.comp
      ((DFinsupp.evalAddMonoidHom i).comp φ.toAddMonoidHom)
  refine ⟨e i - 1, AddMonoidHom.toMultiplicativeRight g, ?_⟩
  intro h
  have h2 : g (Additive.ofMul q) = 0 := h
  apply hi
  have h3 : ZMod.ringEquivCongr heq (φ (Additive.ofMul q) i) = 0 := h2
  exact (ZMod.ringEquivCongr heq).injective (h3.trans (map_zero _).symm)

end CharactersSeparateAbelianization
end G
end PadicSections
