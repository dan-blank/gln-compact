import Mathlib
import Functoriality.SmallRank.Statements.CuspForms.Statement
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain
open scoped Classical Matrix
noncomputable section
namespace ArtinGaloisProofs.LevelConjugation₂
variable {F : Type} [Field F] [NumberField F] {n : ℕ} (v : RamanujanSelberg.Pl F)

theorem mem_integralGL_iff₄ (g : GL (Fin n) (v.adicCompletion F)) :
    g ∈ RamanujanSelberg.KO v n ↔ (∀ a b, g.val a b ∈ v.adicCompletionIntegers F) ∧
      ∀ a b, (g⁻¹).val a b ∈ v.adicCompletionIntegers F := by
  constructor
  · rintro ⟨k, rfl⟩
    refine ⟨fun a b => (k.val a b).2, fun a b => ?_⟩
    rw [← map_inv]
    exact ((k⁻¹).val a b).2
  · rintro ⟨h, h'⟩
    refine ⟨⟨Matrix.of fun a b => ⟨_, h a b⟩, Matrix.of fun a b => ⟨_, h' a b⟩, ?_, ?_⟩, Units.ext (Matrix.ext fun a b => rfl)⟩
    all_goals
      refine Matrix.map_injective (f := ⇑(v.adicCompletionIntegers F).subtype) Subtype.val_injective
        ((Matrix.map_mul ..).trans (Eq.trans ?_ (Matrix.map_one _ (map_zero _) (map_one _)).symm))
    · exact g.mul_inv
    · exact g.inv_mul

end ArtinGaloisProofs.LevelConjugation₂
