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

structure Embeds [World L] (δ : PrimeDivisors L P) {U : C} (φ : Subobject U → L.Sub ι) : Prop where
  map_sup (Y Y' : Subobject U) : φ (Y ⊔ Y') = φ Y ⊔ φ Y'
  map_inf (Y Y' : Subobject U) : φ (Y ⊓ Y') = φ Y ⊓ φ Y'
  rk_eq (Y : Subobject U) : rk (φ Y) = rank (Y : C)
  bdl (Y : Subobject U) : Bdl (φ Y)
  ht_eq {Y : Subobject U} : IsSubbundle Y → ht (φ Y) = height Y
  distAt_eq {Y Y' : Subobject U} (p : P) {Δ : ℝ} : IsSubbundle Y → IsSubbundle Y' → 0 < Δ →
    distAt (Δ • δ.div p) (φ Y) (φ Y') = τ.distance p Δ Y Y'

variable {τ} [World L] {δ : PrimeDivisors L P} {U : C}

theorem Embeds.dist_eq {φ : Subobject U → L.Sub ι} (h : Embeds τ δ φ) (Y Y') : dist (φ Y) (φ Y') = distance Y Y' := by
  rw [dist_eq_rk, ← h.map_sup, ← h.map_inf, h.rk_eq, h.rk_eq, distance]

end GaussianFoundations.Bridge
