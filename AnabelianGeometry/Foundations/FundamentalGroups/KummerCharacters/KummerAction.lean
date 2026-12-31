import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.Reduction
import AnabelianGeometry.Foundations.FundamentalGroups.TowerLayers.Main
import AnabelianGeometry.Foundations.FundamentalGroups.TowerGenus.BottomLayer
import AnabelianGeometry.Foundations.FundamentalGroups.BackAndForth.PicardTorsion
import AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import AnabelianGeometry.Foundations.CurvesGoodReduction.ConstantExtension.DescentLemmas

noncomputable section

namespace PadicSections
namespace G
namespace KummerActionOnRoot

open B

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}
  {S : Set (HPlace k L)}

theorem top_mem (D : HDiv k L) (hDS : ∀ V, V ∉ S → D V = 0) (c : ℕ) (f : L)
    (hf : f ≠ 0) (hfD : IsDivOf k L f D) :
    letI := layerConstantAlgebra (⊤ : Subgroup (towerGaloisGroup₂ k L A l S))
    Units.mk0 (ptTwBigK_e (A := A) (l := l) S f) ((map_ne_zero _).2 hf) ∈
      twUSet k (towerLayerField (⊤ : Subgroup (towerGaloisGroup₂ k L A l S))) (layerPlaces₂ (⊤ : Subgroup (towerGaloisGroup₂ k L A l S))) (l ^ c) := by
  letI := layerConstantAlgebra (⊤ : Subgroup (towerGaloisGroup₂ k L A l S))
  set e := ptTwBigK_e (A := A) (l := l) S with he
  have hcomp : ∀ x : k, e (algebraMap k L x) =
      algebraMap k (towerLayerField (⊤ : Subgroup (towerGaloisGroup₂ k L A l S))) ((RingEquiv.refl k) x) := fun x => rfl
  refine ⟨PicZeroTorsionTransport.divEquiv (RingEquiv.refl k) e hcomp D,
    (PicZeroTorsionTransport.isDivOf_iff (RingEquiv.refl k) e hcomp f D).1 hfD, ?_⟩
  intro W hW
  obtain ⟨V, rfl⟩ := UnivB.pmap_surj (RingEquiv.refl k) e hcomp W
  rw [PicZeroTorsionTransport.divEquiv_apply]
  have hV : V ∉ S := by
    intro hV
    apply hW
    refine ⟨V, hV, ?_⟩
    ext x
    show e.symm (e x) ∈ V.1 ↔ x ∈ V.1
    rw [RingEquiv.symm_apply_apply]
  rw [hDS V hV]
  exact dvd_zero _

end KummerActionOnRoot
end G
end PadicSections
