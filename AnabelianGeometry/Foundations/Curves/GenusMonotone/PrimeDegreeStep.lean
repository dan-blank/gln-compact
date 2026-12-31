import Mathlib
import AnabelianGeometry.Foundations.Curves.KummerHurwitz.Main
import AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

noncomputable section

namespace PadicSections
namespace G

open B Polynomial

theorem genus_nonneg_of_isFunField {κ F : Type} [Field κ] [IsAlgClosed κ] [Field F] [Algebra κ F]
    (hF : IsFunField κ F) {g : ℤ} (hg : IsGenus κ F g) : 0 ≤ g := by
  have h1 := (hg.1 0).2
  have h2 := (PadicSections.V.CBaseT_base κ F hF).2.2.2.1
  have h3 : HDiv.deg (0 : HDiv κ F) = 0 := by simp [HDiv.deg]
  rw [h2, h3] at h1
  push_cast at h1
  linarith
