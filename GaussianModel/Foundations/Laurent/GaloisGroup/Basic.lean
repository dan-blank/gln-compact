import GaussianModel.Foundations.Laurent.GaloisGroup.Monodromy
import GaussianModel.Foundations.Laurent.GaloisGroup.OperatorGaloisTheory

noncomputable section
namespace GaussianFoundations.Laurent
open Set Function Label AlgClosure
variable {R R' L : Type} [OpField R] [OpField R'] [OpField L] {G H : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [CGroup G]
  [Group H] [TopologicalSpace H] [MeasurableSpace H] [CGroup H] {Δ : Type} [Group Δ] [TopologicalSpace Δ]
  {T : Type*} [MeasurableSpace T] [MulAction G T] [MeasurableSMul₂ G T] [StandardBorelSpace T]
  {Y Y' : Cover R G} {Z : Cover R H} {f f' : AbsGal R →ₜ* G} {Γ Γ' N : Subgroup G} {φ : R →ₒ R'}

theorem range_hom_comp (π : G →ₜ* H) (f : Δ →ₜ* G) : (π.comp f : Δ →* H).range = (f : Δ →* G).range.map π := (MonoidHom.map_range ..).symm

namespace OpHom
variable (φ)

def toClosure : AlgClosure R →ₒ AlgClosure R' := ((galois R).isGalois.exists_lift ((emb R').comp φ)).choose

@[simp] theorem toClosure_comp : φ.toClosure.comp (emb R) = (emb R').comp φ := ((galois R).isGalois.exists_lift _).choose_spec
@[simp] theorem toClosure_emb (x) : φ.toClosure (emb R x) = emb R' (φ x) := congr($φ.toClosure_comp x)

theorem exists_toGal : ∃ r : AbsGal R' →ₜ* AbsGal R, ∀ d x, action R' d (φ.toClosure x) = φ.toClosure (action R (r d) x) :=
  (galois R).exists_restriction (faithful R) _ _ (by simp [(galois R').fixes])

def toGal : AbsGal R' →ₜ* AbsGal R := φ.exists_toGal.choose

theorem act_toClosure : ∀ d x, action R' d (φ.toClosure x) = φ.toClosure (action R (φ.toGal d) x) := φ.exists_toGal.choose_spec

end OpHom

namespace Cover

theorem exists_solution [AlgClosed R] (Y : Cover R G) : ∃ u, Y.Solves u := iso_one_iff.1 (AlgClosed.iso_one Y)

def HasHom (Y : Cover R G) (f : AbsGal R →ₜ* G) : Prop := ∃ u, Y.Monodromy (emb R) (action R) u f

theorem exists_hom (Y : Cover R G) : ∃ f, Y.HasHom f :=
  let ⟨u, s⟩ := (Y.image (emb R)).exists_solution; (s.exists_monodromy (galois R)).imp fun _ h => ⟨u, h⟩

theorem exists_of_hom (f : AbsGal R →ₜ* G) : ∃ Y : Cover R G, Y.HasHom f :=
  let ⟨u, m⟩ := (galois R).exists_label (faithful R) f; (m.exists_cover (galois R)).imp fun _ h => ⟨u, h⟩

namespace HasHom

theorem conj (g : G) : Y.HasHom f → Y.HasHom ((conjHom g).comp f) := fun ⟨_, h⟩ => ⟨_, h.translate g⟩
theorem push (π : G →ₜ* H) : Y.HasHom f → (Y.push π).HasHom (π.comp f) := fun ⟨_, h⟩ => ⟨_, h.push π⟩
theorem prod {g} : Y.HasHom f → Z.HasHom g → (Y.prod Z).HasHom (f.prod g) := fun ⟨_, h⟩ ⟨_, k⟩ => ⟨_, h.prod k⟩
theorem image (φ : R →ₒ R') : Y.HasHom f → (Y.image φ).HasHom (f.comp φ.toGal) := fun ⟨_, h⟩ => ⟨_, h.image (galois R') φ.toClosure_comp φ.act_toClosure⟩
theorem of_iso : Y.HasHom f → Y ≋ Y' → Y'.HasHom f := fun ⟨_, h⟩ ⟨_, i⟩ => (h.of_isIso i.inv).imp fun _ => And.left
theorem iso : Y.HasHom f → Y'.HasHom f → Y ≋ Y' := fun ⟨_, h⟩ ⟨_, k⟩ => (h.exists_isIso k).imp fun _ => And.left
theorem iso_iff : Y.HasHom f → Y'.HasHom f' → (Y ≋ Y' ↔ ∃ g, f' = (conjHom g).comp f) := fun ⟨_, h⟩ ⟨_, k⟩ => h.iso_iff k
theorem hasGroup : Y.HasHom f → Y.HasGroup (f : AbsGal R →* G).range := fun ⟨_, h⟩ => h.hasGroup

end HasHom

theorem hasHom_one : (1 : Cover R G).HasHom 1 := let ⟨_, h⟩ := (1 : Cover R G).exists_hom; push_trivial (Y := (1 : Cover R G)) (H := G) ▸ h.push 1

theorem push_conjHom (Y : Cover R G) (g : G) : Y.push (conjHom g) ≋ Y := let ⟨_, h⟩ := Y.exists_hom; (h.push _).iso (h.conj g)

theorem exists_group (Y : Cover R G) : ∃ Γ, Y.HasGroup Γ := let ⟨_, h⟩ := Y.exists_hom; ⟨_, h.hasGroup⟩

theorem Reduces.of_conjLE (h : Y.Reduces Γ) (l : ConjLE Γ N) (c : IsClosed (N : Set G)) : Y.Reduces N :=
  let ⟨_, _, k⟩ := Y.exists_hom; (k.reduces_iff c).2 ((k.hasGroup.2 h).trans l)

namespace HasGroup
variable (h : Y.HasGroup Γ)
include h

theorem isClosed : IsClosed (Γ : Set G) := h.1.1

theorem reduces_iff : Y.Reduces N ↔ IsClosed (N : Set G) ∧ ConjLE Γ N := ⟨fun k => ⟨k.1, h.2 k⟩, fun k => h.1.of_conjLE k.2 k.1⟩

theorem unique (k : Y.HasGroup Γ') : ∃ g, Γ.map (conjHom g : G →ₜ* G) = Γ' := (h.2 k.1).antisymm (k.2 h.1) k.isClosed

theorem eq_of_le (k : Y.Reduces N) (l : N ≤ Γ) : N = Γ := (h.2 k).eq_of_le h.isClosed l
theorem exists_hom : ∃ f, Y.HasHom f ∧ (f : AbsGal R →* G).range = Γ :=
  let ⟨f, k⟩ := Y.exists_hom; let ⟨g, e⟩ := k.hasGroup.unique h; ⟨_, k.conj g, (range_hom_comp _ f).trans e⟩

theorem of_iso (i : Y ≋ Y') : Y'.HasGroup Γ := let ⟨_, k, e⟩ := h.exists_hom; e ▸ (k.of_iso i).hasGroup

theorem push (π : G →ₜ* H) : (Y.push π).HasGroup (Γ.map π) := by
  obtain ⟨f, k, rfl⟩ := h.exists_hom; exact range_hom_comp π f ▸ (k.push π).hasGroup

theorem conj (g : G) : Y.HasGroup (Γ.map (conjHom g : G →ₜ* G)) := (h.push _).of_iso (Y.push_conjHom g)

end HasGroup

theorem Reduces.exists_group (h : Y.Reduces N) : ∃ Γ ≤ N, Y.HasGroup Γ :=
  let ⟨_, k⟩ := Y.exists_group; let ⟨g, l⟩ := k.2 h; ⟨_, Subgroup.map_le_iff_le_comap.2 l, k.conj g⟩

theorem hasGroup_iff_minimal : Y.HasGroup Γ ↔ Minimal Y.Reduces Γ :=
  ⟨fun h => ⟨h.1, fun _ k l => (h.eq_of_le k l).ge⟩, fun h => let ⟨_, l, k⟩ := h.1.exists_group; h.eq_of_le k.1 l ▸ k⟩

theorem Reduces.mono (h : Y.Reduces Γ) (l : Γ ≤ N) (c : IsClosed (N : Set G)) : Y.Reduces N := h.of_conjLE (.of_le l) c
theorem Reduces.image (φ : R →ₒ R') : Y.Reduces N → (Y.image φ).Reduces N := fun ⟨c, _, h⟩ => ⟨c, _, h.image φ⟩
@[simp] theorem reduces_top : Y.Reduces ⊤ := let ⟨_, h⟩ := Y.exists_group; h.1.mono le_top isClosed_univ

theorem Reduces.push (h : Y.Reduces N) (π : G →ₜ* H) : (Y.push π).Reduces (N.map π) :=
  let ⟨_, l, k⟩ := h.exists_group; (k.push π).1.mono (Subgroup.map_mono l) (h.1.isCompact.image π.continuous).isClosed

theorem hasGroup_image_iff (h : ∀ N, (Y.image φ).Reduces N → Y.Reduces N) : (Y.image φ).HasGroup Γ ↔ Y.HasGroup Γ := by
  rw [hasGroup_iff_minimal, hasGroup_iff_minimal, funext fun N => propext ⟨h N, .image φ⟩]

theorem HasGroup.connected_iff (h : Y.HasGroup Γ) : Y.Connected ↔ Γ = ⊤ := ⟨fun k => (k.2 h.1).eq_top, fun e => show Y.HasGroup ⊤ from e ▸ h⟩
namespace Connected

theorem hasGroup (h : Y.Connected) : Y.HasGroup ⊤ := h
theorem push (h : Y.Connected) {π : G →ₜ* H} (s : Surjective π) : (Y.push π).Connected := (h.hasGroup.push π).connected_iff.2 (Subgroup.map_top_of_surjective _ s)
end Connected
end Cover
end GaussianFoundations.Laurent
