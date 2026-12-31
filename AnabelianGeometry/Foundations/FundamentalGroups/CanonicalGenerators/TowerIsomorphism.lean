import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.CanonicalGenerators.StabiliserImage
import AnabelianGeometry.Foundations.FundamentalGroups.Transport.CanonicalGenerators

noncomputable section

namespace PadicSections
namespace G
namespace CanonicalGeneratorTransport

open B FrattiniFrame CompatibleAutomorphismTransport ValuationSubringImage₂ TowerTransport₂ StabilizerTransport

section

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}
  {S : Set (HPlace k L)}

theorem exists_compat_functionField_of_towerFrobenius {Q : ℕ} {ph : twT k L A l S ≃+* twT k L A l S} (hF : twFrob Q ph) :
    ∃ thL : L ≃+* L, Compat thL ph := by
  choose f hf using hF.2.1
  have hinj : Function.Injective (algebraMap L (twT k L A l S)) := (algebraMap L _).injective
  let g : L →+* L :=
    { toFun := f
      map_one' := hinj (by rw [← hf, map_one, map_one])
      map_mul' := fun x y => hinj (by rw [← hf, map_mul, map_mul, map_mul, hf, hf])
      map_zero' := hinj (by rw [← hf, map_zero, map_zero])
      map_add' := fun x y => hinj (by rw [← hf, map_add, map_add, map_add, hf, hf]) }
  have hbij : Function.Bijective g := by
    refine ⟨fun x y hxy => ?_, fun y => ?_⟩
    · have h1 : ph (algebraMap L _ x) = ph (algebraMap L _ y) := by
        rw [hf, hf]; exact congrArg _ hxy
      exact hinj (ph.injective h1)
    · obtain ⟨x, hx⟩ := hF.2.2.1 y
      refine ⟨x, hinj ?_⟩
      show algebraMap L _ (f x) = _
      rw [← hf, ← hx, RingEquiv.apply_symm_apply]
  exact ⟨RingEquiv.ofBijective g hbij, fun x => hf x⟩

theorem exists_compat_constants_pow_of_towerFrobenius [IsAlgClosed k] {Q : ℕ} {ph : twT k L A l S ≃+* twT k L A l S} (hF : twFrob Q ph)
    {thL : L ≃+* L} (hc : Compat thL ph) :
    ∃ thK : k ≃+* k, (∀ c, thK c = c ^ Q) ∧ Compat thK thL := by
  obtain ⟨⟨d, hd, hQ⟩, -, -, hK, -⟩ := hF
  have hQ0 : Q ≠ 0 := by
    intro h0
    have := hK 0
    rw [h0, pow_zero, map_zero, map_zero, map_zero] at this
    exact zero_ne_one this
  set p := ringChar k with hp
  have hp0 : p ≠ 0 := by
    intro h0; apply hQ0; rw [hQ, h0, zero_pow (by omega)]
  have : CharP k p := ringChar.charP k
  have hpp : p.Prime := (CharP.char_is_prime_or_zero k p).resolve_right hp0
  have : Fact p.Prime := ⟨hpp⟩
  let f : k →+* k := iterateFrobenius k p d
  have hbij : Function.Bijective f := by
    refine ⟨(iterateFrobenius k p d).injective, fun y => ?_⟩
    obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq y (pow_pos hpp.pos d)
    exact ⟨x, by simp [f, iterateFrobenius_def, hx]⟩
  refine ⟨RingEquiv.ofBijective f hbij, fun c => ?_, fun c => ?_⟩
  · show iterateFrobenius k p d c = _
    rw [iterateFrobenius_def, hQ]
  · have hinj : Function.Injective (algebraMap L (twT k L A l S)) := (algebraMap L _).injective
    apply hinj
    rw [← hc, hK c]
    show _ = algebraMap L _ (algebraMap k L (iterateFrobenius k p d c))
    rw [iterateFrobenius_def, map_pow, map_pow, hQ]

end

end CanonicalGeneratorTransport
end G
end PadicSections

end
