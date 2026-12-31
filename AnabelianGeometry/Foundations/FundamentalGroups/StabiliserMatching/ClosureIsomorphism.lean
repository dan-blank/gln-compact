import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.StabiliserMatching.FieldIsomorphisms

noncomputable section

namespace PadicSections
namespace G
namespace ClosureIsomorphism

open B FixedFieldRange

variable {k L A k' L' A' : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
  [Field k'] [Field L'] [Algebra k' L'] [Field A'] [Algebra L' A'] {l : ℕ}

def onRange {R T : Type} [Field R] [Field T] (f : R →+* T) : R ≃+* f.range :=
  RingEquiv.ofBijective f.rangeRestrict
    ⟨fun a b h => f.injective (congrArg Subtype.val h), f.rangeRestrict_surjective⟩

theorem mem_iff {R T R' T' : Type} [Field R] [Field T] [Field R'] [Field T'] (f : R →+* T)
    (f' : R' →+* T') (th : T ≃+* T') (h : f.range.map th.toRingHom = f'.range) (x : T) :
    x ∈ f.range ↔ th x ∈ f'.range := by
  rw [← h]
  constructor
  · intro hx
    exact ⟨x, hx, rfl⟩
  · rintro ⟨z, hz, hzx⟩
    rwa [th.injective hzx] at hz

def onMap {R T R' T' : Type} [Field R] [Field T] [Field R'] [Field T'] (f : R →+* T) (f' : R' →+* T')
    (th : T ≃+* T') (h : f.range.map th.toRingHom = f'.range) : R ≃+* R' :=
  (onRange f).trans ((th.restrict f.range f'.range (mem_iff f f' th h)).trans (onRange f').symm)

theorem range_map_k (al : fullTowerGaloisGroup k L A l ≃ₜ* fullTowerGaloisGroup k' L' A' l) (th : maximalProLExtension k L A l ≃+* maximalProLExtension k' L' A' l)
    (h : isEquivariantTowerIso al th) :
    ((algebraMap L (maximalProLExtension k L A l)).comp (algebraMap k L)).range.map th.toRingHom =
      ((algebraMap L' (maximalProLExtension k' L' A' l)).comp (algebraMap k' L')).range := by
  ext y
  simp only [Subring.mem_map, RingHom.mem_range, RingHom.comp_apply]
  constructor
  · rintro ⟨_, ⟨c, rfl⟩, rfl⟩
    obtain ⟨c', hc'⟩ := h.1 c
    exact ⟨c', hc'.symm⟩
  · rintro ⟨c', rfl⟩
    obtain ⟨c, hc⟩ := h.2.1 c'
    exact ⟨_, ⟨c, rfl⟩, hc⟩

def thK (al : fullTowerGaloisGroup k L A l ≃ₜ* fullTowerGaloisGroup k' L' A' l) (th : maximalProLExtension k L A l ≃+* maximalProLExtension k' L' A' l)
    (h : isEquivariantTowerIso al th) : k ≃+* k' :=
  onMap _ _ th (range_map_k al th h)

def thL (al : fullTowerGaloisGroup k L A l ≃ₜ* fullTowerGaloisGroup k' L' A' l) (th : maximalProLExtension k L A l ≃+* maximalProLExtension k' L' A' l)
    (h : isEquivariantTowerIso al th) : L ≃+* L' :=
  onMap _ _ th (range_map al th h)

end ClosureIsomorphism
end G
end PadicSections
