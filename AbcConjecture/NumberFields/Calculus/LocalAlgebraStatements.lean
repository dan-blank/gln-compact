import AbcConjecture.NumberFields.Calculus.StepStatements

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.BlockC
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial
open AbcFoundations.WittJets (LatticeWord relativeFinrank)

section
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ} (p : ℕ) [Fact p.Prime] (N : ℝ)

def MemWordSpace (y : TemplatePoint ι s (bT ι n s k) → TemplateTower ι κ φ s → ℤ) (w : LatticeWord (Letter (TemplateTower ι κ φ s) (TemplatePoint ι s (bT ι n s k))))
    (Q : O (JetTheory.Kb p) (templateDepth ι κ φ n s)) : Prop :=
  ∃ h : Q ∈ PolynomialsDegreeLT p (templateDepth ι κ φ n s) (JetTheory.Kb p) N, (⟨Q, h⟩ : PolynomialsDegreeLT p (templateDepth ι κ φ n s) (JetTheory.Kb p) N) ∈ WordSpace₂ p _ N y w

variable (n) in
def embedCopyVar (i : Fin s) (v : Var (fun _ : ι => n)) : Var (templateDepth ι κ φ n s) := ⟨(.inr (.inr (.inr (.inl (i, v.1.1)))), v.1.2), v.2⟩
def embedCopy (i : Fin s) : O (JetTheory.Kb p) (fun _ : ι => n) →ₐ[JetTheory.Kb p] O (JetTheory.Kb p) (templateDepth ι κ φ n s) :=
  rename (embedCopyVar (κ := κ) (φ := φ) n i)
def templateUniversalPoint : Pt p (TemplateTower ι κ φ s) (O (JetTheory.Kb p) (templateDepth ι κ φ n s)) := uni p (templateDepth ι κ φ n s) (JetTheory.Kb p)
def dlt (i : Fin s) : Pt p ι (O (JetTheory.Kb p) (templateDepth ι κ φ n s)) :=
  fun l => templateUniversalPoint (κ := κ) (φ := φ) (n := n) p (.inl l) - templateUniversalPoint (κ := κ) (φ := φ) (n := n) p (.inr (.inr (.inr (.inl (i, l)))))
end

end AbcNumberFields.BlockC
