module
public import AbcConjecture.NumberFields.SharpDiscriminant.AuxiliaryPolynomial.Statements

@[expose] public section

noncomputable section
namespace AbcNumberFields.SharpDiscriminant.Aux

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p]

theorem massTails_of (hN : MassNormalized p) (hU : MassTailUpper p) (hL : MassTailLower p) : MassTails p := by
  intro s l hl
  obtain ⟨x, hx0, hx1, hxp, hne, htop⟩ := hN s l hl
  exact ⟨x, hx0, hx1, hxp, hne, htop, fun i y => ⟨hU s l x hl hx0 hx1 hxp i y, hL s l x hl hx0 hx1 hxp i y⟩⟩

end AbcNumberFields.SharpDiscriminant.Aux
