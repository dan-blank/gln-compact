import GaussianModel.Foundations.CategoriesAndStructures.Codes

noncomputable section
namespace GaussianFoundations.Bridge
open CategoryTheory Limits MonoidalCategory Function Lin.Sub Statement
variable {C : Type} [SmallCategory C] [Abelian C] [MonoidalCategory C] [SymmetricCategory C] [Numbers C] [Rules C]
  {P ι : Type} [Finite ι] {A Q W : C} {L : Lin} (τ : Twists C P)

def along (f : ι → (A ⟶ W)) (Y : SumSubobject A Unit) : SumSubobject W ι := ⟨Y.group.map ((ev f).comp (Pi.evalAddMonoidHom _ ())), by
  obtain ⟨_, B, g, rfl⟩ := Y
  exact ⟨B, fun i => g () ≫ f i, by rw [AddMonoidHom.map_range]; congr 1; ext; simp⟩⟩

variable {f : ι → (A ⟶ W)} {X Y : SumSubobject A Unit}

theorem mem_along {x} : x ∈ along f Y ↔ ∃ y ∈ Y, ev f (y ()) = x := .rfl
theorem along_im (g : Q ⟶ A) : along f (im fun _ => g) = im fun i => g ≫ f i := by ext; simp [mem_along, mem_im]

theorem along_inf (i : Injective (ev f)) : along f (X ⊓ Y) = along f X ⊓ along f Y :=
  Lin.Sub.ext fun x => SetLike.ext_iff.1 (AddSubgroup.map_inf X.group Y.group ((ev f).comp (Pi.evalAddMonoidHom _ ())) fun _ _ h => funext fun _ => i h) x

theorem IsQuot.along (h : IsQuot X Y Q) (i : Injective (ev f)) : IsQuot (along f X) (along f Y) Q := by
  obtain ⟨l, B, g, q, hg, rfl, s, hq⟩ := h
  refine ⟨fun _ => .imp fun _ => .imp_left (@l _), B, _, q, fun a b e => hg (funext fun _ => i (by simpa using e)), (along_im (g ())).symm, s, fun a => ?_⟩
  rw [hq, ev_comp]; exact ⟨fun m => ⟨_, m, rfl⟩, fun ⟨y, m, e⟩ => (show y = ev g a from funext fun _ => i e) ▸ m⟩

variable {τ} [World L] {δ : PrimeDivisors L P} {U : C}

end GaussianFoundations.Bridge
