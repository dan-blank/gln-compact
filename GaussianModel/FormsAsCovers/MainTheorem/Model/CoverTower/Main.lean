import GaussianModel.FormsAsCovers.MainTheorem.Model.CoverTower.SurfaceBands
import GaussianModel.FormsAsCovers.MainTheorem.Model.CoverTower.FiniteDimension
import GaussianModel.FormsAsCovers.MainTheorem.Model.FibreSquare.Main

noncomputable section
namespace FormsAsCovers.Summit
open GaussianFoundations GaussianFoundations.Integers Grand FormsAsCovers.Graph FormsAsCovers.Period FormsAsCovers.Powers FormsAsCovers.Close Filter NumberField

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] [IsPrincipalIdealRing (𝓞 (Fld n))] [IsGauss (Fld n)] {𝓖 : Grand.Setting L n}
  {𝓗 : Grand.Setting L (Graph.base n)} {Z : GaussianFoundations.Flow} {W : Integers.Cover (thetaCode L) Z}

def Total.Persists {X : Total.Surface L n} (T : Total 𝓖 𝓗 X) : Prop := ∀ ⦃S⦄ (f : X.Hom S) (C : Total.Core 𝓖 𝓗 S) ⦃A⦄ ⦃P : Type⦄ [Meets (2 * frank n - 1) P] ⦃x : P → _⦄,
  Over.Realises x C.variety.numbers A → ∀ᶠ p in almost P, ((x p).1.det, (x p).2 ∘ f.index) ∈ T.base

structure LieCover (Λ : LanglandsGroupTheory.Labels W (Fld n)) where
  Y : GaussianFoundations.Flow
  cover : Integers.Cover (thetaCode L) Y
  lie : Y.Lie
  labels : LanglandsGroupTheory.Labels cover (Fld n)
  q : flow Λ →ₜ* flow labels
  restricts : Fast.IsRestriction q
  L' : Lin
  [world : World L']
  [sheaves : GaussianFoundations.Sheaves L']
  [places : GaussianFoundations.Places L']
  R : Realisation cover L'
  rich : (Powers.Bands.consts R.curve).Rich

namespace LieCover
attribute [instance] world sheaves places
variable {Λ : LanglandsGroupTheory.Labels W (Fld n)} (C : LieCover Λ) (Fr : Ideles.DegOne (Fld n) → flow Λ) (S : Finset (Ideles.Place (Fld n))) {X : Total.Surface L n}

variable {C Fr S}

theorem _root_.FormsAsCovers.Summit.Cover.IsGood.comap {X' : Total.Surface L n} {G G' : Set _} {Fr} (h : Summit.Cover.IsGood (Γ := C.labels) C.R S Fr G) (f : X.Hom X')
    (l : ∀ r : _ × (ℕ → ℝ), r ∈ G' → (r.1, r.2 ∘ f.index) ∈ G) : Summit.Cover.IsGood C.R S Fr G' := fun _ _ y m chains unit =>
  h (fun p => ((y p).1, (y p).2 ∘ f.index)) (fun p => l _ (m p)) chains fun _ => by simpa only [f.extra_comp] using unit _

variable (Λ) in
theorem exists_nhds : ∃ V ∈ nhds (1 : Z), ∀ {Y} (f : Z.Hom Y), Y.Lie → (∀ z, f z = 1 → z ∈ V) → ∃ C : LieCover Λ, ∀ w, C.q w = 1 ↔ f (Fast.incl Λ w) = 1 := by
  refine (FormsAsCovers.Cover.exists_nhds_labels Λ).imp fun V => .imp_right fun h Y f lie ker => ?_
  obtain ⟨M, mem, act⟩ := W.exists_quotient f
  have r : Maass.Legs.Restricts W M f.1 := ⟨fun _ _ _ m => (mem.1 m).1, f.surjective, f.pos_map, act⟩
  obtain ⟨⟨Γ, q, e⟩, L', _, _, _, R, rich⟩ := And.intro (h r lie ker) (Powers.Bands.exists_realisation_rich M)
  exact ⟨⟨Y, M, lie, Γ, q, ⟨_, r, e⟩, L', R, rich⟩, fun w => Subtype.ext_iff.trans (e w).congr_left⟩

theorem exists_finiteDim (C : ℕ → LieCover Λ) (finite : ∀ j, ((C j).q '' {w | (C 0).q w = 1}).Finite) :
    ∃ (Y : GaussianFoundations.Flow) (N : Integers.Cover (thetaCode L) Y), FiniteDim Y ∧ ∀ j, (C j).cover.field ≤ N.field := by
  choose f r e using fun j => (C j).restricts
  refine FormsAsCovers.Cover.exists_finiteDim r (C 0).lie fun j =>
    (((finite j).image (·.1)).subset (Set.image_subset_iff.2 fun z (k : f 0 z = 1) => ?_)).countable.isTotallyDisconnected
  have le : Λ.group ≤ (C 0).labels.group.comap (f 0).toMonoidHom := fun w m => Set.mem_of_eq_of_mem (s := ((C 0).labels.group : Set _)) (e 0 ⟨w, m⟩).symm ((C 0).q ⟨w, m⟩).2
  have index := Subgroup.relIndex_mul_index le
  rw [Subgroup.index_comap_of_surjective _ (r 0).surjective, Λ.index, (C 0).labels.index, mul_eq_right₀ Module.finrank_pos.ne', Subgroup.relIndex_eq_one] at index
  have m : z ∈ Λ.group := index (Subgroup.ker_le_comap _ _ k)
  exact ⟨_, ⟨⟨z, m⟩, Subtype.ext ((e 0 ⟨z, m⟩).trans k), rfl⟩, e j ⟨z, m⟩⟩

variable (𝓗) (abs : LanglandsGroupTheory.IsAbsolute W) (true : Λ.IsTrue (Fast.ordinary L n)) (frob : AreFrobenius Λ Fr) (rank : 2 ≤ frank n)
include abs true frob rank

end LieCover
end FormsAsCovers.Summit
