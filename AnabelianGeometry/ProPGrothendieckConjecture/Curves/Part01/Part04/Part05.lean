import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Statements.Part04
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasNineteen.Part11
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasNineteen.Part12
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasNineteen.Part15

noncomputable section
namespace ProPGrothendieck.CurveTowers.A.H
open IntermediateField ProPGrothendieck.CurveTowers.S Module Finsupp
open scoped Pointwise
variable {p : ℕ} (X : S.CharPTower p) (V : Subgroup X.F)
def levelIntermediateField : IntermediateField X.k X.E := (FixedPoints.subfield V X.E).toIntermediateField fun c γ => smul_algebraMap γ.1 c
def l3S : Setoid {W : ValuationSubring X.E // IsPlaceTrivialOnConstants X.k W} := ⟨fun W W' => ∃ γ ∈ V, γ • W.1 = W'.1, fun _ => ⟨1, V.one_mem, one_smul ..⟩,
  fun ⟨γ, m, e⟩ => ⟨γ⁻¹, inv_mem m, inv_smul_eq_iff.2 e.symm⟩, fun ⟨γ, m, e⟩ ⟨δ, n, f⟩ => ⟨δ * γ, mul_mem n m, by rw [mul_smul, e, f]⟩⟩
abbrev levelPlaces₂ := Quotient (l3S X V)
variable {X}
def l3c {W : ValuationSubring X.E} (w : IsPlaceTrivialOnConstants X.k W) : levelPlaces₂ X V := Quotient.mk _ ⟨W, w⟩
variable {V}
def l3L (D : levelPlaces₂ X V →₀ ℤ) : Submodule X.k X.E where
  carrier := {a | a ∈ levelIntermediateField X V ∧ ∀ W s (h : X.IsParameterAtPlace W s), a * s ^ D (l3c V h.1) ∈ W}
  zero_mem' := ⟨zero_mem _, fun W s h => by simp⟩
  add_mem' a b := ⟨add_mem a.1 b.1, fun W s h => by rw [add_mul]; exact add_mem (a.2 W s h) (b.2 W s h)⟩
  smul_mem' c _ a := ⟨IntermediateField.smul_mem _ a.1, fun W s h => by
    rw [Algebra.smul_def, mul_assoc]; exact mul_mem (h.1.2 _ (isAlgebraic_algebraMap c)) (a.2 W s h)⟩
variable {W W' : ValuationSubring X.E} {a b s : X.E} {D D' : levelPlaces₂ X V →₀ ℤ}
end ProPGrothendieck.CurveTowers.A.H
