module
public import AbcConjecture.NumberFields.Vojta.StrongLangVojta.ExplicitBounds.HeightStatement
public import AbcConjecture.NumberFields.Vojta.StrongLangVojta.RootHeight
public import AbcConjecture.NumberFields.Vojta.StrongLangVojta.LogCoordinateHeightSum
public import AbcConjecture.NumberFields.Vojta.Effective.Bound.Lemmas

@[expose] public section

namespace AbcNumberFields.V.Bounded.ExplicitBounds

open AbcVojtaHyperbolicity NumberField Height Module AbcNumberFields.V.EffectiveHeightInequalities

namespace RootHeightOf

theorem logHeight_coeff_le {F : Type} [Field F] [NumberField F] (p : Polynomial F) (hp : p ≠ 0) :
    logHeight (fun e : Fin (p.natDegree + 1) => p.coeff e) ≤
      ∑ e : Fin (p.natDegree + 1), logHeight₁ (p.coeff e / p.leadingCoeff) := by
  have hl : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp
  have hsmul : logHeight (fun e : Fin (p.natDegree + 1) => p.coeff e) =
      logHeight (fun e : Fin (p.natDegree + 1) => p.coeff e / p.leadingCoeff) := by
    rw [← logHeight_smul_eq_logHeight (fun e : Fin (p.natDegree + 1) => p.coeff e) (inv_ne_zero hl)]
    congr 1
    funext e
    simp [div_eq_inv_mul]
  rw [hsmul, ← logHeight_comp_equiv Fin.revPerm]
  have hone : ((fun e : Fin (p.natDegree + 1) => p.coeff e / p.leadingCoeff) ∘ Fin.revPerm) 0 = 1 := by
    simp [Polynomial.coeff_natDegree, hl]
  refine (AbcNumberFields.V.Bounded.logHeightLeSum F _ hone).trans (le_of_eq ?_)
  exact Equiv.sum_comp Fin.revPerm (fun e : Fin (p.natDegree + 1) => logHeight₁ (p.coeff e / p.leadingCoeff))

end RootHeightOf

end AbcNumberFields.V.Bounded.ExplicitBounds
