import AbelianVarieties.ThetaFunctions.Algebraization.UniformizationDefs
import AbelianVarieties.ThetaFunctions.Algebraization.LawPart02
import AbelianVarieties.ThetaFunctions.Algebraization.PolynomialLemmas
import AbelianVarieties.ThetaFunctions.Algebraization.LawPart01
import AbelianVarieties.ThetaFunctions.Algebraization.PolynomialContinuity
import AbelianVarieties.ThetaFunctions.Algebraization.SegreProduct
import AbelianVarieties.ThetaFunctions.Exponential.EtaleChart

namespace ThetaAlgebraization

open CategoryTheory AlgebraicGeometry Limits MvPolynomial Five ThetaGeometricPoints
variable {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup E'] [NormedSpace ℂ E'] [FiniteDimensional ℂ E'] {e : Qb →+* ℂ} {ι κ : Type}
  [Fintype ι] [Fintype κ] {Λ : AddSubgroup E} {Λ' : AddSubgroup E'} {f : E → ι → ℂ} {f' : E' → κ → ℂ}
  {K F : Fld}
set_option linter.unusedSectionVars false

theorem Tor.pow (h : Tor e Λ f) (n : ℕ) : Tor e (AddSubgroup.pi Set.univ fun _ : Fin n => Λ)
    fun (z : Fin n → E) (x : Fin n → ι) => ∏ j, f (z j) (x j) :=
  btw_seg h

def isConjugatePoint (f : E → ι → ℂ) (σ : RingAut ℂ) (z w : E) : Prop :=
  ∃ c : ℂ, (fun i => σ (f z i)) = c • f w

theorem btw_ne (h : Tor e Λ f) {σ : RingAut ℂ} {z : E} {c : ℂ} {y : ι → ℂ}
    (k : (fun i => σ (f z i)) = c • y) : c ≠ 0 := by
  rintro rfl
  exact h.ne z (funext fun i => (map_eq_zero_iff σ σ.injective).1 (by simpa using congrFun k i))

theorem btw_uniq (h : Tor e Λ f) {σ : RingAut ℂ} {z w w' : E} (a : isConjugatePoint f σ z w) :
    isConjugatePoint f σ z w' ↔ w - w' ∈ Λ := by
  obtain ⟨c, hc⟩ := a
  rw [← h.inj]
  refine ⟨fun ⟨c', hc'⟩ => ⟨c⁻¹ * c', ?_⟩, fun ⟨c', hc'⟩ => ⟨c * c', ?_⟩⟩
  · rw [mul_smul, ← hc', hc, inv_smul_smul₀ (btw_ne h hc)]
  · rw [hc, hc', mul_smul]

theorem btw_via (h : Tor e Λ f) {σ : RingAut ℂ} {Q : E → E → Prop} (h₁ : ∀ z, ∃ w, Q z w)
    (h₂ : ∀ z w z' w', Q z w → Q z' w' → Q (z + z') (w + w')) (h₃ : ∀ z w, Q z w → isConjugatePoint f σ z w) :
    ∃ φ : E ⧸ Λ →+ E ⧸ Λ, Via f σ φ := by
  choose W hW using h₁
  let ψ : E →+ E ⧸ Λ := AddMonoidHom.mk' (fun z => W z) fun z z' =>
    QuotientAddGroup.eq_iff_sub_mem.2
      ((btw_uniq h (h₃ _ _ (hW _))).1 (h₃ _ _ (h₂ _ _ _ _ (hW z) (hW z'))))
  refine ⟨QuotientAddGroup.lift Λ ψ fun z hz => ?_, fun z w k =>
    (btw_uniq h (h₃ _ _ (hW z))).2 (QuotientAddGroup.eq_iff_sub_mem.1 k)⟩
  refine Eq.trans (QuotientAddGroup.eq_iff_sub_mem.2 ((btw_uniq h (h₃ _ _ (hW z))).1 ?_)) ψ.map_zero
  obtain ⟨c, hc⟩ := (h.inj z 0).2 (by rwa [sub_zero])
  obtain ⟨c', hc'⟩ := h₃ _ _ (hW 0)
  refine ⟨σ c * c', ?_⟩
  rw [mul_smul, ← hc', hc]
  exact funext fun i => map_mul σ _ _

end ThetaAlgebraization
