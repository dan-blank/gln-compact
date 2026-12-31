import AbelianVarieties.PadicPeriodBound.HadamardCones.ReadingsAlongFilter

open Filter Topology Set
open scoped NNReal
noncomputable section
namespace HadamardCones
open AbcFoundations HCone Hadamard HeightLimitLattices
universe u v w
variable {X : Type u} {Y : Type v} [MetricSpace X] [Hadamard X] [HCone X] [MetricSpace Y] [Hadamard Y] [HCone Y]

variable {K K' A A' B B' : Set X} {x x' y y' z w c κ F : X} {σ τ ρ : X → X} {r : X → Y} {E : IsometryFamily X}

theorem cone_image_of_isoOn (i : IsoOn K r) (k : IsClosedUnderAddSmul K) (k' : IsClosedUnderAddSmul K') (l : K' ⊆ K) : IsClosedUnderAddSmul (r '' K') := ⟨⟨0, k'.zero, i.zero k⟩,
  by rintro c _ ⟨x, a, rfl⟩; exact ⟨_, k'.smul c a, i.smul _ (l a)⟩, by rintro _ ⟨x, a, rfl⟩ _ ⟨y, b, rfl⟩; exact ⟨_, k'.box a b, i.box (l a) (l b)⟩⟩
theorem Perp.isoOn (p : Perp A B) (i : IsoOn K r) (k : IsClosedUnderAddSmul K) (l : co A ⊆ K) (l' : co B ⊆ K) : Perp (r '' A) (r '' B) := by
  have e : ∀ x ∈ r '' co A, ∀ y ∈ r '' co B, ip x y = 0 := by
    rintro _ ⟨x, a, rfl⟩ _ ⟨y, b, rfl⟩; rw [i.cone_inner_map_map_of_mem k (l a) (l' b), p x a y b]
  exact .of_le (cone_image_of_isoOn i k (cone_convexHull A) l) (cone_image_of_isoOn i k (cone_convexHull B) l') (image_mono (sub_co A)) (image_mono (sub_co B))
    (fun x a y b => (e x (image_mono (sub_co A) a) y (image_mono (sub_co B) b)).ge) fun x a y b => (e x a y b).le
variable {V : Type*} {l : Filter V} [CountableInterFilter l] {Z : V → Type w} [∀ v, MetricSpace (Z v)] [∀ v, Hadamard (Z v)] [∀ v, HCone (Z v)]
  {q : ∀ v, X → Z v}
end HadamardCones
