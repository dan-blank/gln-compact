import GaussianModel.Foundations.Categories.StrictConstants.Regular

noncomputable section
namespace GaussianFoundations.Cat.Sorts
open CategoryTheory Limits MonoidalCategory Function Statement Bridge
open scoped NNReal
variable {S D : Type} [SmallCategory D] [Abelian D] [MonoidalCategory D] [SymmetricCategory D] [Numbers D] [Statement.Rules D]
  [SmallCategory S] [MonoidalCategory S] [SymmetricCategory S] {ι : S ⥤ D} [ι.Monoidal] [Sorted ι] {T U U' V V' Q Q' W : S} {Z : Flow}
  {A : Z → Subobject (ι.obj W)} (σ : OnSums ι A) {f : ι.obj U ⟶ ι.obj U'} {κ ν : Type} [Finite κ] [Finite ν] {w w' : ℝ≥0}

def sectionsTensorRight (X : Subobject (ι.obj (T ⊗ U))) (Q : S) : Subobject (ι.obj (T ⊗ U ⊗ Q)) := subobjectImage (ι.map (α_ T U Q).hom) (tensorSubobject ι X Q)

theorem subobjectImage_sectionsTensorRight (e : Q ≅ Q') (X : Subobject (ι.obj (T ⊗ U))) : subobjectImage (ι.map (T ◁ U ◁ e.hom)) (sectionsTensorRight X Q) = sectionsTensorRight X Q' := by
  simp only [sectionsTensorRight, ← img_cylinder_of_iso ι e, img_img, ← ι.map_comp, associator_naturality_right]

instance mono_width (h : w ⟶ w') (U) : Mono (ι.map (σ.T.map h ▷ U)) := by
  have := σ.increasing h
  have := Rules.left_exact (bundle (ι := ι) U)
  have := preservesFiniteLimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight (ι.obj U))
  have : Mono (ι.map (σ.T.map h) ▷ ι.obj U) := (tensorRight _).map_mono _
  rw [← beside_map, beside]; infer_instance

def Holds (w) (n : κ → (ι.obj U ⟶ ι.obj V)) (F X) := σ.Γ w (rep n F) (rep (fun i => whisker ι _ (n i)) X)

def Good (V w) (F : Subobject (ι.obj U)) (X) := ∃ ρ : Realisation ι U V, Holds σ w ρ.n F X

theorem holds_graph (ρ : Realisation ι U V) (ρ' : Realisation ι U' V) (s : IsStrictMap ι f) (w) : Holds σ w (graph ρ f ρ') ⊤ ⊤ := by
  obtain ⟨G, g, e, e'⟩ := exists_graph ρ ρ' s
  rw [Holds, rep_top, rep_top, e, e']; exact σ.constant w g ρ.spec

theorem holds_strict (ρ : Realisation ι U V) (g : Q ⟶ U) (w) : Holds σ w ρ.n (subobjectImage (ι.map g) ⊤) (subobjectImage (ι.map (_ ◁ g)) ⊤) := by
  simpa only [Holds, rep_img, rep_top, sim, whisker_map, whiskerLeft_comp, ι.map_comp] using σ.constant w (g ≫ ρ.m ·) ρ.spec

theorem holds_top (ρ : Realisation ι U V) (w) : Holds σ w ρ.n ⊤ ⊤ := by simpa using holds_strict σ ρ (𝟙 U) w

theorem push_width (ρ : Realisation ι U V) (h : w ⟶ w') (X) :
    push (ι.map (σ.T.map h ▷ V)) (rep (fun i => whisker ι _ (ρ.n i)) (preimg (ι.map (σ.T.map h ▷ U)) X)) =
      rep (fun i => whisker ι _ (ρ.n i)) X ⊓ push (ι.map (σ.T.map h ▷ V)) ⊤ := by
  have k Y : push (ι.map (σ.T.map h ▷ V)) (rep (fun i => whisker ι _ (ρ.n i)) Y) = rep (fun i => whisker ι _ (ρ.n i)) (subobjectImage (ι.map (σ.T.map h ▷ U)) Y) := by
    simp only [push_rep, rep_img, Realisation.n, whisker_map, ← ι.map_comp, whisker_exchange]
  obtain ⟨Y, y, e⟩ := σ.width h (holds_top σ ρ w')
  obtain rfl := (σ.mono y (holds_top σ ρ w) le_rfl).antisymm (σ.mono (holds_top σ ρ w) y le_rfl)
  rw [k, subobjectImage_preimg, rep_inf (inj_whisker ρ.inj _), ← k, e, inf_right_comm, ← rep_inf (inj_whisker ρ.inj _), top_inf_eq]

variable {σ} {F G : Subobject (ι.obj U)} {X Y : Subobject (ι.obj (σ.T.obj w ⊗ U))}

theorem Holds.preimg {m : κ → (ι.obj U' ⟶ ι.obj V)} {n : ν → _} {F X} (h : Holds σ w m F X) (i : Injective (ev m)) (t : Holds σ w n ⊤ ⊤) (e : κ → ν)
    (k : ∀ i, n (e i) = f ≫ m i) : Holds σ w n (preimg f F) (preimg (whisker ι _ f) X) := by
  rw [Holds, rep_top, rep_top] at t
  rw [Holds, rep_preimg i e k, rep_preimg (inj_whisker i _) e fun i => by rw [k, whisker_comp]]; exact σ.inf t (σ.comap _ h)

theorem Holds.graph {ρ : Realisation ι U V} (h : Holds σ w ρ.n F X) (ρ' : Realisation ι U' V) (s : IsStrictMap ι f) : Holds σ w (graph ρ f ρ') F X := by
  simpa [whisker] using h.preimg (f := 𝟙 _) ρ.inj (holds_graph σ ρ ρ' s w) .inl (by simp)

namespace Good

theorem preimg {F X} (h : Good σ V w F X) (s : IsStrictMap ι f) (ρ : Realisation ι U V) :
    Holds σ w ρ.n (preimg f F) (preimg (whisker ι _ f) X) := by
  obtain ⟨ρ', h⟩ := h
  have := σ.map (.pull .inl) (h.preimg (f := f) ρ'.inj (holds_graph σ ρ ρ' s w) .inr fun _ => rfl) <| le_bot_iff.1 fun x m => by
    obtain ⟨a, -, rfl⟩ := mem_rep.1 m.1
    obtain rfl : a = 0 := ρ.inj (by simpa [funext_iff] using (Lin.Sub.mem_inf.1 m).2)
    simp
  rwa [rep_map, rep_map] at this

theorem out (h : Good σ V w F X) (ρ : Realisation ι U V) : Holds σ w ρ.n F X := by simpa [whisker] using h.preimg (strictMap (𝟙 U)) ρ

theorem iso (e : U ≅ U') : Good σ V w (subobjectImage (ι.map e.hom) F) (subobjectImage (ι.map (_ ◁ e.hom)) X) ↔ Good σ V w F X := by
  refine ⟨fun h => h.elim fun ρ _ => ⟨ρ.pull e, ?_⟩, fun h => h.elim fun ρ _ => ⟨ρ.pull e.symm, ?_⟩⟩
  · simpa only [whisker_map, preimg_subobjectImage] using h.preimg (strictMap e.hom) (ρ.pull e)
  · convert h.preimg (strictMap e.inv) (ρ.pull e.symm)
    exacts [img_iso (ι.mapIso e) F, (img_iso (ι.mapIso (whiskerLeftIso _ e)) X).trans (by rw [whisker_map]; rfl)]

theorem congr (h : Good σ V w (tensorSubobject ι F Q) (sectionsTensorRight X Q)) (e : Q ≅ Q') : Good σ V w (tensorSubobject ι F Q') (sectionsTensorRight X Q') := by
  rw [← img_cylinder_of_iso ι e, ← subobjectImage_sectionsTensorRight e]; exact (iso (whiskerLeftIso U e)).2 h

theorem frame (h : Good σ V w F X) (e : V ≅ V') : Good σ V' w F X := h.elim fun ρ h => ⟨ρ.frame e, by
  have := σ.iso e h
  simp only [push_rep, ← whisker_map, ← whisker_comp, ← ι.map_comp] at this; exact this⟩

theorem good_tensorSubobject (h : Good σ V w F X) (ρ' : Realisation ι Q V') : Good σ (V ⊗ V') w (tensorSubobject ι F Q) (sectionsTensorRight X Q) := h.elim fun ρ h => ⟨ρ.prod ρ', by
  have := σ.product ρ'.m ρ'.spec h
  simpa only [Holds, Realisation.n, whisker_map, ← rep_tensor_cylinder, push_rep, sectionsTensorRight, rep_img, ← ι.map_comp, ← id_tensorHom, associator_naturality] using this⟩

theorem inf (h : Good σ V w F X) (k : Good σ V w G Y) : Good σ V w (F ⊓ G) (X ⊓ Y) :=
  h.imp fun ρ h => by rw [Holds, rep_inf ρ.inj, rep_inf (inj_whisker ρ.inj _)]; exact σ.inf h (k.out ρ)

theorem mono (h : Good σ V w F X) (k : Good σ V w G Y) (l : F ≤ G) : X ≤ Y := h.elim fun ρ h => le_iff_elems.2 fun a m =>
  have ⟨_, b, e⟩ := mem_rep.1 (σ.mono h (k.out ρ) (by rw [← inf_eq_left, ← rep_inf ρ.inj, inf_eq_left.2 l]) (mem_rep.2 ⟨a, m, rfl⟩))
  inj_whisker ρ.inj _ e ▸ b

theorem width {X} (h : Good σ V w' F X) (l : w ⟶ w') : Good σ V w F (Cat.preimg (ι.map (σ.T.map l ▷ U)) X) := h.imp fun ρ h => by
  obtain ⟨Y, y, e⟩ := σ.width l h
  rw [← push_width] at e
  obtain rfl : Y = rep _ _ := SetLike.coe_injective ((el_injective₂ (ι.map (σ.T.map l ▷ V))).comp_left.image_injective (congrArg SetLike.coe e))
  exact y

end Good

end GaussianFoundations.Cat.Sorts
