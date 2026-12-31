import ArtinConjecture.GaloisFields.LocalFields.InducedConductors.TwistsSumsInductions
set_option autoImplicit false
open scoped Classical
open Matrix Complex
noncomputable section
namespace ArtinGaloisProofs.ConductorExponentInduction
open LocalCorrespondence LocalCorrespondence.LF
open LocalCorrespondence.LocalFieldBasicFacts (twistWeilDeligne₂)

variable {x y : LocalCorrespondence.LF} {n m : ℕ}

variable {a : ArtinMapFamily} {ε : EpsilonFactorFunction}

theorem eps_sum (hE : IsEps a ε) (D : Ms x) {ι : Type} [Fintype ι] {d : ι → ℕ} (V : ∀ i, WD x (d i)) (U : WD x n)
    (h : U.tr = ∑ i, (V i).tr) : ε x D.ψ U.tr = ∏ i, ε x D.ψ (V i).tr := by
  suffices H : ∀ (s : Finset ι) (n : ℕ) (U : WD x n), U.tr = ∑ i ∈ s, (V i).tr →
      ε x D.ψ U.tr = ∏ i ∈ s, ε x D.ψ (V i).tr from H Finset.univ n U h
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro n U h
    simp only [Finset.sum_empty] at h
    have h1 := hE.add x D n n n U U U (by rw [h, add_zero])
    rw [Finset.prod_empty]
    exact mul_left_cancel₀ (hE.ne x D n U) (h1.symm.trans (mul_one _).symm)
  | insert i s hi ih =>
    intro n U h
    obtain ⟨W, -, hW⟩ := sum_ex (fun j : s => V j)
    have hW' : W.tr = ∑ j ∈ s, (V j).tr := hW.trans (Finset.sum_coe_sort s fun j => (V j).tr)
    rw [Finset.prod_insert hi, ← ih _ W hW']
    exact hE.add x D _ _ _ (V i) W U (by rw [h, Finset.sum_insert hi, hW'])

end ArtinGaloisProofs.ConductorExponentInduction
