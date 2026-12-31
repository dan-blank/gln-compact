import GaussianModel.Foundations.Statement.Sections
import GaussianModel.Foundations.CategoriesAndStructures.Constants

noncomputable section
namespace GaussianFoundations.Cat
open CategoryTheory Limits MonoidalCategory Functor.LaxMonoidal Function Statement Bridge
variable {D : Type} [SmallCategory D] [Abelian D] {A B E F G : D} {X Y : Subobject E}

def elems (X : Subobject E) : AddSubgroup (FreydMitchellElements E) := (el X.arrow).range

theorem mem_ofSubobject_iff {x} : x ∈ auxiliaryTransform X ↔ x () ∈ elems X := by simp [shf_eq_im_arrow, mem_im, elems, funext_iff, Unique.forall_iff]

theorem le_iff_elems : X ≤ Y ↔ ∀ a ∈ elems X, a ∈ elems Y := by
  rw [← auxiliaryTransform.le_iff_le]
  exact ⟨fun h a m => mem_ofSubobject_iff.1 (h ((mem_ofSubobject_iff (x := fun _ => a)).2 m)), fun h x m => mem_ofSubobject_iff.2 (h _ (mem_ofSubobject_iff.1 m))⟩

theorem ext_elems (h : ∀ a, a ∈ elems X ↔ a ∈ elems Y) : X = Y := le_antisymm (le_iff_elems.2 (h · |>.1)) (le_iff_elems.2 (h · |>.2))

theorem ofSubobject_inf (X Y : Subobject E) : auxiliaryTransform (X ⊓ Y) = auxiliaryTransform X ⊓ auxiliaryTransform Y := auxiliaryTransform.map_inf X Y
theorem ofSubobject_sup (X Y : Subobject E) : auxiliaryTransform (X ⊔ Y) = auxiliaryTransform X ⊔ auxiliaryTransform Y := auxiliaryTransform.map_sup X Y
theorem ofSubobject_imageSubobject (f : A ⟶ E) : auxiliaryTransform (imageSubobject f) = im fun _ => f := im_image f

@[simp] theorem mem_image {f : A ⟶ E} {b} : b ∈ elems (imageSubobject f) ↔ ∃ a, el f a = b := by
  rw [← mem_ofSubobject_iff (x := fun _ => b), ofSubobject_imageSubobject]; simp [mem_im, funext_iff]

@[simp] theorem mem_img {f : E ⟶ F} {b} : b ∈ elems (subobjectImage f X) ↔ ∃ a ∈ elems X, el f a = b := by rw [subobjectImage, mem_image]; simp [elems]
@[simp] theorem mem_top {a} : a ∈ elems (⊤ : Subobject E) := by rw [← mem_ofSubobject_iff (x := fun _ => a)]; simp
@[simp] theorem mem_bot {a} : a ∈ elems (⊥ : Subobject E) ↔ a = 0 := by rw [← mem_ofSubobject_iff (x := fun _ => a)]; simp [funext_iff]
@[simp] theorem mem_inf {a} : a ∈ elems (X ⊓ Y) ↔ a ∈ elems X ∧ a ∈ elems Y := by rw [← mem_ofSubobject_iff (x := fun _ => a), ofSubobject_inf]; simp [mem_ofSubobject_iff]

@[simp] theorem mem_preimg {f : A ⟶ E} {a} : a ∈ elems (preimg f X) ↔ el f a ∈ elems X := by
  obtain ⟨π, p⟩ : ∃ π, IsPullback π (preimg f X).arrow X.arrow f := ⟨_, Subobject.isPullback f X⟩
  refine ⟨by rintro ⟨x, rfl⟩; exact ⟨el π x, by simp only [← elementMap_comp₂]; exact congrArg (el · x) p.w⟩, fun m => ?_⟩
  obtain ⟨K, k, -, h⟩ := exists_preimage (fun _ : Unit => f) fun _ => X.arrow
  obtain ⟨x, rfl⟩ := (h a).1 (m.imp fun _ e => funext fun _ => e)
  obtain ⟨u, e⟩ := exists_lift (g := fun _ => k ≫ f) (ev_unit_inj X.arrow) (im_le.2 fun y => by rw [ev_comp]; exact (h _).2 ⟨y, rfl⟩)
  exact ⟨el (p.lift u k (congrFun e ())) x, by rw [← elementMap_comp₂]; exact congrArg (el · x) (p.lift_snd ..)⟩

theorem exists_eq_image (X : Subobject E) : ∃ (A : D) (f : A ⟶ E), Mono f ∧ imageSubobject f = X :=
  ⟨_, X.arrow, inferInstance, ext_elems fun _ => mem_image⟩

theorem img_image (f : A ⟶ E) (g : E ⟶ F) : subobjectImage g (imageSubobject f) = imageSubobject (f ≫ g) := ext_elems (by simp)
theorem img_top (f : A ⟶ E) : subobjectImage f ⊤ = imageSubobject f := ext_elems (by simp)
theorem img_img (f : E ⟶ F) (g : F ⟶ G) (X) : subobjectImage g (subobjectImage f X) = subobjectImage (f ≫ g) X := ext_elems (by simp)
theorem preimg_preimg (f : E ⟶ F) (g : F ⟶ G) (X) : preimg f (preimg g X) = preimg (f ≫ g) X := ext_elems (by simp)
@[simp] theorem img_id (X : Subobject E) : subobjectImage (𝟙 E) X = X := ext_elems (by simp)
theorem img_le_iff {f : E ⟶ F} {Y} : subobjectImage f X ≤ Y ↔ X ≤ preimg f Y := by simp [le_iff_elems]
theorem subobjectImage_preimg (f : E ⟶ F) (Y) : subobjectImage f (preimg f Y) = subobjectImage f ⊤ ⊓ Y := ext_elems (by aesop)
theorem preimg_subobjectImage (f : E ⟶ F) [Mono f] (X) : preimg f (subobjectImage f X) = X := ext_elems (by simp [(el_injective₂ f).eq_iff])

theorem img_iso (e : E ≅ F) (X) : subobjectImage e.hom X = preimg e.inv X := by rw [← preimg_subobjectImage e.inv (subobjectImage _ _), img_img]; simp

theorem image_eq (u : B ⟶ A) [Epi u] {f : A ⟶ E} {g : B ⟶ E} (h : g = u ≫ f) : imageSubobject g = imageSubobject f :=
  auxiliaryTransform.injective (by simpa only [ofSubobject_imageSubobject] using im_eq_im u fun _ => h)

theorem ofSubobject_img (f : E ⟶ F) (X) : auxiliaryTransform (subobjectImage f X) = push f (auxiliaryTransform X) := by rw [subobjectImage, ofSubobject_imageSubobject, shf_eq_im_arrow, push_im]

theorem cokernel_eq_zero {a} : el (cokernel.π X.arrow) a = 0 ↔ a ∈ elems X := elements_exact_of_exact (ShortComplex.exact_cokernel X.arrow) a

theorem isQuot_coe (X : Subobject E) : IsQuot ⊥ (auxiliaryTransform X) X := isQuot_im (ev_unit_inj _)

variable [MonoidalCategory D] [SymmetricCategory D] [Numbers D] [Statement.Rules D]

theorem distance_eq (X Y : Subobject E) : distance X Y = rnk (auxiliaryTransform X ⊔ auxiliaryTransform Y) - rnk (auxiliaryTransform X ⊓ auxiliaryTransform Y) := by
  rw [← ofSubobject_sup, ← ofSubobject_inf, size_ofSubobject, size_ofSubobject, distance]

theorem subbundle_iff : IsSubbundle X ↔ Sat (auxiliaryTransform X) ⊤ := (isQuot_ofSubobject_cokernel X).bundle_iff

variable {S : Type} [SmallCategory S] [MonoidalCategory S] (ι : S ⥤ D) [ι.Monoidal] {U V Q R : S}

theorem cylinder_imageSubobject (f : A ⟶ ι.obj U) (Q) : tensorSubobject ι (imageSubobject f) Q = imageSubobject (f ▷ _ ≫ μ ι U Q) :=
  (image_eq (factorThruImageSubobject f ▷ _) (by simp [← comp_whiskerRight_assoc])).symm

def beside (f : ι.obj U ⟶ ι.obj V) (Q : S) : ι.obj (U ⊗ Q) ⟶ ι.obj (V ⊗ Q) := Functor.OplaxMonoidal.δ ι U Q ≫ f ▷ _ ≫ μ ι V Q

@[simp] theorem beside_map (f : U ⟶ V) (Q) : beside ι (ι.map f) Q = ι.map (f ▷ Q) := by simp [beside]
@[simp] theorem whisker_map (f : U ⟶ V) (Q) : whisker ι Q (ι.map f) = ι.map (Q ◁ f) := by simp [whisker]

@[simp] theorem tensorSubobject_top (Q) : tensorSubobject ι (⊤ : Subobject (ι.obj U)) Q = ⊤ := ext_elems fun a => by rw [tensorSubobject, mem_image]; simpa only [mem_top, iff_true] using elements_surjective_of_epi _ a

theorem img_cylinder_of_iso (e : Q ≅ R) (X : Subobject (ι.obj U)) : subobjectImage (ι.map (U ◁ e.hom)) (tensorSubobject ι X Q) = tensorSubobject ι X R := by
  rw [tensorSubobject, img_image]; exact image_eq (_ ◁ ι.map e.hom) (by simp [whisker_exchange_assoc])

theorem ofSubobject_cylinder (X : Subobject (ι.obj U)) (Q) : auxiliaryTransform (tensorSubobject ι X Q) = push ((β_ _ _).hom ≫ μ ι U Q) (times ⊤ (auxiliaryTransform X)) := by
  rw [tensorSubobject, ofSubobject_imageSubobject, ← up, shf_eq_im_arrow, up_im, push_im]; exact (im_eq_im (β_ _ _).hom (by simp)).symm

@[simp] theorem tensorSubobject_bot (Q) : tensorSubobject ι (⊥ : Subobject (ι.obj U)) Q = ⊥ := auxiliaryTransform.injective (by rw [ofSubobject_cylinder]; simp [times])

variable {ι} {X Y : Subobject (ι.obj U)} (b : IsBundle (ι.obj Q))
include b

end GaussianFoundations.Cat
