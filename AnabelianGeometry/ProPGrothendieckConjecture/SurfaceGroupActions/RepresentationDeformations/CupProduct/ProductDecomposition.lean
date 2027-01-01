import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.CupProduct.StableLevelsDefs

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.B

section
variable {Q A : Type} [Group Q] [AddCommGroup A]

theorem iteratedDifference_sub₅ (l : List Q) (g h : Q → A) : IteratedDifference₂ l (g - h) = IteratedDifference₂ l g - IteratedDifference₂ l h := by
  induction l with
  | nil => rfl
  | cons x l ih => funext y; simp only [IteratedDifference₂, ih, Pi.sub_apply]; abel

theorem iteratedDifference_add₄ (l : List Q) (g h : Q → A) : IteratedDifference₂ l (g + h) = IteratedDifference₂ l g + IteratedDifference₂ l h := by
  induction l with
  | nil => rfl
  | cons x l ih => funext y; simp only [IteratedDifference₂, ih, Pi.add_apply]; abel

theorem iteratedDifference_zero₅ (l : List Q) : IteratedDifference₂ l (0 : Q → A) = 0 := by
  induction l with
  | nil => rfl
  | cons x l ih => funext y; simp only [IteratedDifference₂, ih, Pi.zero_apply, sub_self]

theorem dl_append (l m : List Q) (h : Q → A) : IteratedDifference₂ (l ++ m) h = IteratedDifference₂ l (IteratedDifference₂ m h) := by
  induction l with
  | nil => rfl
  | cons x l ih => funext y; simp only [List.cons_append, IteratedDifference₂, ih]

theorem iteratedDifference_mul_right₃ (l : List Q) (x : Q) (g : Q → A) :
    IteratedDifference₂ l (fun y => g (y * x)) = fun y => IteratedDifference₂ l g (y * x) := by
  induction l with
  | nil => rfl
  | cons a l ih => funext y; simp only [IteratedDifference₂, ih, mul_assoc]

end

end ProPGrothendieck.SurfaceGroupOuterActions.B
