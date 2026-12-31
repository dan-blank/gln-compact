import AnabelianGeometry.Foundations.Algebra.FrobeniusModels.GeometricModel
import AnabelianGeometry.Foundations.GroupTheory.Commutation.Swap

noncomputable section

namespace PadicSections
namespace G
namespace StablePart₂

open TruncatedWittModel

variable {R A : Type} [CommRing R] [AddCommGroup A] [Module R A]

theorem pow_val (T : Module.End R A) (L : Submodule R A) (h : ∀ x ∈ L, T x ∈ L) (m : ℕ) (z : L) :
    (((T.restrict h) ^ m) z : A) = (T ^ m) z.1 := by
  induction m generalizing z with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ, Module.End.mul_apply, ih, pow_succ, Module.End.mul_apply]
    rfl

theorem mem_stabOn_iff (T : Module.End R A) (L : Submodule R A) (h : ∀ x ∈ L, T x ∈ L) (x : A) :
    x ∈ StabOn T L ↔ ∃ hx : x ∈ L, (⟨x, hx⟩ : L) ∈ StableImageTrace.stab (T.restrict h) := by
  unfold StabOn StableImageTrace.stab
  simp only [Submodule.mem_iInf, Submodule.mem_map, LinearMap.mem_range]
  constructor
  · intro H
    obtain ⟨z, hz, hzx⟩ := H 0
    have hxL : x ∈ L := by simpa [← hzx] using hz
    refine ⟨hxL, fun m => ?_⟩
    obtain ⟨w, hw, hwx⟩ := H m
    exact ⟨⟨w, hw⟩, Subtype.ext (by rw [pow_val]; exact hwx)⟩
  · rintro ⟨hxL, H⟩ m
    obtain ⟨w, hw⟩ := H m
    refine ⟨w.1, w.2, ?_⟩
    rw [← pow_val T L h]; exact congrArg Subtype.val hw

theorem indep (T : Module.End R A) (L1 L2 : Submodule R A) (n : ℕ) (h12 : L1 ≤ L2)
    (h21 : L2.map (T ^ n) ≤ L1) : StabOn T L1 = StabOn T L2 := by
  apply le_antisymm
  · exact iInf_mono fun m => Submodule.map_mono h12
  · intro x hx
    unfold StabOn at hx ⊢
    rw [Submodule.mem_iInf] at hx ⊢
    intro m
    obtain ⟨z, hz, hzx⟩ := hx (m + n)
    refine ⟨(T ^ n) z, h21 ⟨z, hz, rfl⟩, ?_⟩
    rw [← hzx, pow_add, Module.End.mul_apply]

theorem stable (T : Module.End R A) (L : Submodule R A) [IsArtinian R L] (h : ∀ x ∈ L, T x ∈ L) :
    ∃ n, L.map (T ^ n) ≤ StabOn T L := by
  obtain ⟨n, hn⟩ := Filter.eventually_atTop.mp (T.restrict h).eventually_iInf_range_pow_eq
  refine ⟨n, ?_⟩
  rintro x ⟨z, hz, rfl⟩
  rw [mem_stabOn_iff T L h]
  have hx : (T ^ n) z ∈ L := by
    have := pow_val T L h n ⟨z, hz⟩
    rw [← this]; exact Subtype.property _
  refine ⟨hx, ?_⟩
  unfold StableImageTrace.stab
  rw [hn n le_rfl]
  exact ⟨⟨z, hz⟩, Subtype.ext (pow_val T L h n ⟨z, hz⟩)⟩

theorem image {R' A' : Type} [CommRing R'] [AddCommGroup A'] [Module R' A']
    (T' : Module.End R' A') (L' : Submodule R' A') [IsArtinian R' L'] (h' : ∀ x ∈ L', T' x ∈ L')
    (U : Module.End R A) (L : Submodule R A) (φ : A' → A) (hc : ∀ x, φ (T' x) = U (φ x))
    (hin : ∀ x ∈ L', φ x ∈ L) (hon : ∀ y ∈ L, ∃ x ∈ L', φ x = y) :
    (∀ x ∈ StabOn T' L', φ x ∈ StabOn U L) ∧ (∀ y ∈ StabOn U L, ∃ x ∈ StabOn T' L', φ x = y) := by
  have hcp : ∀ m x, φ ((T' ^ m) x) = (U ^ m) (φ x) := by
    intro m; induction m with
    | zero => intro x; rfl
    | succ m ih => intro x; rw [pow_succ', Module.End.mul_apply, hc, ih, pow_succ', Module.End.mul_apply]
  constructor
  · intro x hx
    unfold StabOn at hx ⊢
    rw [Submodule.mem_iInf] at hx ⊢
    intro m
    obtain ⟨z, hz, rfl⟩ := hx m
    exact ⟨φ z, hin z hz, (hcp m z).symm⟩
  · intro y hy
    obtain ⟨n, hn⟩ := stable T' L' h'
    have hy' := hy
    unfold StabOn at hy'
    rw [Submodule.mem_iInf] at hy'
    obtain ⟨w, hw, rfl⟩ := hy' n
    obtain ⟨z, hz, rfl⟩ := hon w hw
    exact ⟨(T' ^ n) z, hn ⟨z, hz, rfl⟩, hcp n z⟩

end StablePart₂
end G
end PadicSections
