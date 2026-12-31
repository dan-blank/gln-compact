import GaussianModel.Foundations.Categories.FirstLimit.Distance
import GaussianModel.Foundations.Categories.Defs

noncomputable section
namespace GaussianFoundations.Cat.Sorts
open CategoryTheory Limits MonoidalCategory Functor.LaxMonoidal Function Statement Bridge
variable {D : Type} [SmallCategory D] [Abelian D] [MonoidalCategory D] [SymmetricCategory D] [Numbers D] [Statement.Rules D]
  {A B E F : D} {κ ν : Type} [Finite κ] [Finite ν]

def rep (m : κ → (E ⟶ F)) (X : Subobject E) : SumSubobject F κ := along m (auxiliaryTransform X)

section
variable {m : κ → (E ⟶ F)} {X Y : Subobject E}

@[simp] theorem mem_rep {x} : x ∈ rep m X ↔ ∃ a ∈ elems X, ev m a = x := by rw [rep, shf_eq_im_arrow, along_im]; simp [mem_im, elems]

theorem rep_image (f : A ⟶ E) : rep m (imageSubobject f) = im fun i => f ≫ m i := by rw [rep, ofSubobject_imageSubobject, along_im]
theorem rep_top : rep m ⊤ = im m := by ext; simp [mem_im]
@[simp] theorem rep_bot : rep m ⊥ = ⊥ := by ext; simp [eq_comm]
theorem rep_img (f : A ⟶ E) (X) : rep m (subobjectImage f X) = rep (fun i => f ≫ m i) X := by ext; simp
theorem rep_map (e : ν → κ) : (rep m X).map (.pull e) = rep (fun j => m (e j)) X := by ext; simp; rfl
theorem push_rep (u : F ⟶ B) : push u (rep m X) = rep (fun i => m i ≫ u) X := by simp [rep, shf_eq_im_arrow, along_im]
variable (i : Injective (ev m))
include i

theorem rep_inf : rep m (X ⊓ Y) = rep m X ⊓ rep m Y := by rw [rep, ofSubobject_inf, along_inf i]; rfl

theorem rep_preimg {n : ν → (A ⟶ F)} {f : A ⟶ E} (e : κ → ν) (h : ∀ i, n (e i) = f ≫ m i) (X) :
    rep n (preimg f X) = im n ⊓ (rep m X).comap (.pull e) := by
  have key a : (Mat.pull e).app (ev n a) = ev m (el f a) := by ext; simp [h]
  ext x
  simp only [mem_rep, mem_preimg, Lin.Sub.mem_inf, Lin.Sub.mem_comap, mem_im]
  exact ⟨by rintro ⟨a, h, rfl⟩; exact ⟨⟨a, rfl⟩, _, h, (key a).symm⟩, by rintro ⟨⟨a, rfl⟩, b, h, e⟩; exact ⟨a, i (e.trans (key a)) ▸ h, rfl⟩⟩

theorem inj_comp (u : F ⟶ B) [Mono u] : Injective (ev fun j => m j ≫ u) :=
  fun _ _ h => i (funext fun j => el_injective₂ u (by simpa using congrFun h j))

end

variable {S : Type} [SmallCategory S] [MonoidalCategory S] [SymmetricCategory S] (ι : S ⥤ D) [ι.Monoidal] {U U' V V' Q T : S}

structure Realisation (U V : S) where
  κ : Type
  [finite : Finite κ]
  m : κ → (U ⟶ V)
  spec : Spectator (ι.obj V)
  injective : Injective (ev fun i => ι.map (m i))

attribute [instance] Realisation.finite

class Sorted : Prop where
  const (U : S) : IsConstant (ι.obj U)
  pull {κ : Type} [Finite κ] {U V G : S} (m : κ → (U ⟶ V)) (g : κ → (G ⟶ V)) :
    ∃ X, IsStrict ι X ∧ ∀ a, a ∈ elems X ↔ ev (fun i => ι.map (m i)) a ∈ sim ι g
  enough (U : S) : ∃ Q V, Spectator (ι.obj Q) ∧ Nonempty (Realisation ι Q V) ∧ Nonempty (Realisation ι (U ⊗ Q) V)

variable {ι} [Sorted ι]

theorem bundle (U) : IsBundle (ι.obj U) := (Sorted.const U).1

theorem rank_tensor (U V) : rank (ι.obj (U ⊗ V)) = rank (ι.obj U) * rank (ι.obj V) := by
  rw [← adds_iso rank (μ ι U V), Rules.rank_tensor _ (bundle U)]

theorem spec_tensor (h : Spectator (ι.obj U)) (k : Spectator (ι.obj V)) : Spectator (ι.obj (U ⊗ V)) :=
  ⟨Sorted.const _, by rw [rank_tensor, h.rank, k.rank, one_mul]⟩

theorem whisker_comp (f : ι.obj U ⟶ ι.obj V) (g : ι.obj V ⟶ ι.obj Q) : whisker ι T (f ≫ g) = whisker ι T f ≫ whisker ι T g := by simp [whisker]

theorem inj_whisker {m : κ → (ι.obj U ⟶ ι.obj V)} (i : Injective (ev m)) (T) : Injective (ev fun j => whisker ι T (m j)) :=
  have := Rules.left_exact (bundle (ι := ι) T)
  ev_comp_inj _ (inj_comp (ev_map_inj (tensorLeft (ι.obj T)) i) (μ ι T V))

namespace Realisation
variable (ρ : Realisation ι U V) (ρ' : Realisation ι U' V')

abbrev n (i : ρ.κ) := ι.map (ρ.m i)

theorem inj : Injective (ev ρ.n) := ρ.injective

abbrev self (h : Spectator (ι.obj V)) : Realisation ι V V := { κ := Unit, m _ := 𝟙 V, spec := h, injective := ev_unit_inj _ }

def pull (e : U' ≅ U) : Realisation ι U' V :=
  { ρ with m i := e.hom ≫ ρ.m i, injective := by simpa only [ι.map_comp] using ev_comp_inj (ι.map e.hom) ρ.injective }

abbrev prod : Realisation ι (U ⊗ U') (V ⊗ V') where
  κ := ρ.κ × ρ'.κ
  m p := ρ.m p.1 ⊗ₘ ρ'.m p.2
  spec := spec_tensor ρ.spec ρ'.spec
  injective a b h := inj_whisker ρ'.inj U <| funext fun j => el_injective₂ (ι.map (β_ U V').hom) <| inj_whisker ρ.inj V' <| funext fun i => by
    have e : U ◁ ρ'.m j ≫ (β_ U V').hom ≫ V' ◁ ρ.m i = (ρ.m i ⊗ₘ ρ'.m j) ≫ (β_ V V').hom := by simp [tensorHom_def']
    simp only [ev_apply, whisker_map, ← elementMap_comp₂, ← ι.map_comp, Category.assoc, e]
    simp only [ι.map_comp, elementMap_comp₂]; exact congrArg _ (congrFun h (i, j))

end Realisation

theorem rep_tensor_cylinder (m : κ → (U ⟶ V)) (n : ν → (Q ⟶ V')) (X) :
    rep (fun p : κ × ν => ι.map (m p.1 ⊗ₘ n p.2)) (tensorSubobject ι X Q) = subobjectTensor ι (rep (fun i => ι.map (m i)) X) (sim ι n) := by
  obtain ⟨A, f, -, rfl⟩ := exists_eq_image X
  rw [cylinder_imageSubobject, rep_image, rep_image, subobjectTensor, sim, im_tensor, push_im]
  simp only [Category.assoc, ← μ_natural, ← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.id_comp]

theorem slopes_const_tensor (h : IsConstant A) (b : IsBundle E) : Statement.slopes (A ⊗ E) = ENNReal.ofReal (rank A) • Statement.slopes E := by
  have := slopes_finite b
  have e : Statement.slopes A = ENNReal.ofReal (rank A) • .dirac 0 := by
    rw [← Rules.slopes_mass h.1, ← MeasureTheory.Measure.map_const, ← MeasureTheory.Measure.map_congr (f := id) h.2, MeasureTheory.Measure.map_id]
  rw [Rules.slopes_tensor h.1 b, e, MeasureTheory.Measure.conv_smul_left, MeasureTheory.Measure.dirac_zero_conv]

variable {f : ι.obj U ⟶ ι.obj U'}

theorem strictMap (f : U ⟶ V) : IsStrictMap ι (ι.map f) := ⟨U, 𝟙 U, f, inferInstance, by simp⟩

abbrev graph (ρ : Realisation ι U V) (f : ι.obj U ⟶ ι.obj U') (ρ' : Realisation ι U' V) := Sum.elim ρ.n fun i => f ≫ ρ'.n i

theorem exists_graph (ρ : Realisation ι U V) (ρ' : Realisation ι U' V) : IsStrictMap ι f → ∃ (G : S) (g : _ → (G ⟶ V)),
    im (graph ρ f ρ') = sim ι g ∧ ∀ T, (im fun i => whisker ι T (graph ρ f ρ' i)) = sim ι fun i => T ◁ g i := by
  rintro ⟨G, p, q, _, e⟩
  have h i : ι.map (Sum.elim (p ≫ ρ.m ·) (q ≫ ρ'.m ·) i) = ι.map p ≫ graph ρ f ρ' i := by cases i <;> simp [← e]
  refine ⟨G, _, (im_eq_im _ h).symm, fun T => ?_⟩
  have : Epi (whisker ι T (ι.map p)) := by rw [whisker]; infer_instance
  exact (im_eq_im (whisker ι T (ι.map p)) fun i => by rw [← whisker_map, h, whisker_comp]).symm

end GaussianFoundations.Cat.Sorts
