import GaussianModel.FormsAsCovers.SheavesAsTuples.SmallHeights.Main
import GaussianModel.FormsAsCovers.SheavesAsTuples.JointHeights.BoundedHeightApproximation
import GaussianModel.AllRanks.CountingFunctions.RoughBase

noncomputable section
namespace FormsAsCovers.Tuples
open GaussianFoundations GaussianFoundations.Galois Maass Grand Grand.Count Filter Topology Asymptotics Lin.Sub

variable {I ι κ : Type} [Finite ι] [Finite κ] {𝒰 : Ultrafilter I} {Ω : Lin} [Tensor Ω] {k : SubField Ω} {H : Count.Sizes k} {w : I → ℝ}
  {X Y : I → Ω.Sub ι} {d : ℕ} {𝒯 : Sys Ω → Prop} {φ : Scaling k}

variable (𝒰 H w) in
def JointlyBounded (X : I → Ω.Sub ι) : Prop := ∀ h ∈ H, (∀ i, Bdl (h.emb.total (X i))) ∧ (fun i => ht (h.emb.total (X i))) =O[𝒰] w

theorem JointlyBounded.const (c : ∀ i, k (X i)) : JointlyBounded 𝒰 H w X := fun h _ =>
  ⟨fun i => (h.neutral (c i)).1, (isBigO_zero ..).congr_left fun i => (h.neutral (c i)).2.symm⟩

theorem JointlyBounded.of_le {Z : I → Ω.Sub κ} (x : JointlyBounded 𝒰 H w X) (y : JointlyBounded 𝒰 H w Y)
    (l : ∀ (L : Lin) [World L] (j : SitedFieldEmbedding Ω L) i, Bdl (j (X i)) → Bdl (j (Y i)) → Bdl (j (Z i)) ∧ ht (j (Z i)) ≤ ht (j (X i)) + ht (j (Y i))) :
    JointlyBounded 𝒰 H w Z := fun h m =>
  have l i := l _ h.emb.total i ((x h m).1 i) ((y h m).1 i)
  ⟨fun i => (l i).1, (IsBigO.of_norm_le fun i => (Real.norm_of_nonneg (ht_nonneg (l i).1)).trans_le (l i).2).trans ((x h m).2.add (y h m).2)⟩

variable (𝒰 H w) in
def Sum.sequences : Class (FieldUltrapower 𝒰 Ω) where
  Mem A := ∃ X, HasLim X ∧ JointlyBounded 𝒰 H w X ∧ ulim 𝒰 X = A
  top := ⟨fun _ => ⊤, inferInstance, .const fun _ => k.top, by simp⟩
  inf := by
    rintro _ _ _ _ ⟨X, _, x, rfl⟩ ⟨Y, _, y, rfl⟩
    exact ⟨fun i => X i ⊓ Y i, inferInstance, x.of_le y fun _ _ _ _ a b => by simpa using And.intro (Bdl.inf a b) (ht_inf_le a b), by simp⟩
  map := by
    rintro _ _ _ _ f _ ⟨X, _, x, rfl⟩
    exact ⟨fun i => (X i).map f, inferInstance, x.of_le x fun _ _ _ _ a _ => by
      simpa using And.intro (Bdl.map (f := f) a) (le_add_of_le_of_nonneg (ht_map_le f a) (ht_nonneg a)), by simp⟩
  comap := by
    rintro _ _ _ _ f _ ⟨X, _, x, rfl⟩
    exact ⟨fun i => (X i).comap f, inferInstance, x.of_le x fun _ _ _ _ a _ => by
      simpa using And.intro (Bdl.comap (f := f) a) (le_add_of_le_of_nonneg (ht_comap_le f a) (ht_nonneg a)), by simp⟩

variable (𝒰 H w) in
def jointHeights : SubField (FieldUltrapower 𝒰 Ω) :=
  ⟨(Sum.sequences 𝒰 H w).closure, Class.closed_closure _, fun g _ m => map_mem_closure (perm g).continuous m (by
    rintro _ ⟨X, _, x, rfl⟩
    exact ⟨fun i => perm g (X i), inferInstance, x.of_le x fun _ _ j _ a _ => by simp [j.map_perm, a, ht_perm g a, ht_nonneg a], by simp⟩)⟩

theorem JointlyBounded.mem [HasLim X] (x : JointlyBounded 𝒰 H w X) : jointHeights 𝒰 H w (ulim 𝒰 X) := subset_closure ⟨X, ‹_›, x, rfl⟩

theorem Sum.le_of_unit {F F' : SubField Ω} (p : k.HasPackings) (l : k ≤ F) (l' : k ≤ F') (h : ∀ X : Ω.Sub Unit, F X → F' X) : F ≤ F' := fun ι _ X x => by
  obtain e | e := isEmpty_or_nonempty ι
  · rw [show X = ⊤ from top_unique fun y _ => Subsingleton.elim 0 y ▸ zero_mem X]; exact F'.top
  obtain ⟨S, s, o⟩ := exists_on X
  obtain ⟨Φ, φ, m, o'⟩ := Class.Ample.exists_packing ⟨⟨k.closed, k.perm_mem⟩, p⟩ ι s
  refine (show F'.toClass.Ample from ⟨⟨F'.closed, F'.perm_mem⟩, p.mono l'⟩).of_inf_pow (On.indep_compl o o').base φ.base_ne_bot ?_
  rw [← φ.packs.unpack_pack]
  exact F'.toClass.unpack (l' m) (h _ (F.toClass.pack (l m) x))

variable [Complete Ω] [Unbounded (𝒰 : Filter I)] (u : H.UpLow d 𝒯) (r : k.Rich) (e : ∀ h ∈ H, φ.Scales h) (pos : ∀ i, 0 < w i)
include u r e pos

end FormsAsCovers.Tuples
