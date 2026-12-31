import ArtinConjecture.GaloisFields.Statements.Families.PointOfForm
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.f6_kt1
open ArtinGalois.Fam
variable {B : Base} {D : Datum B} {c : Coef B}

theorem rk_pt {L : Type} [Field L] (n : ℕ) (f : AbstractLevelHeckeAlgebra D c n →+* L) (rk : ℕ → ℕ) :
    rankAtPoint (f.comp (prT D c n)) rk = rk n := by
  have key : ∀ r, ((f.comp (prT D c n)) (ind {m | rk m = r}) = 1 ↔ r = rk n) := by
    intro r
    show f (@ite _ (n ∈ {m | rk m = r}) (Classical.propDecidable _) 1 0) = 1 ↔ _
    by_cases h : rk n = r
    · rw [if_pos (show n ∈ {m | rk m = r} from h)]; simp [h]
    · rw [if_neg (show n ∉ {m | rk m = r} from h)]; simp [Ne.symm h]
  unfold rankAtPoint
  rw [dif_pos ⟨rk n, (key _).2 rfl⟩]
  exact (Nat.find_eq_iff _).2 ⟨(key _).2 rfl, fun m hm h => (ne_of_lt hm) ((key m).1 h)⟩

end ArtinGaloisProofs.f6_kt1
