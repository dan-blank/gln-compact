import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.GenusZero.NumberFieldInstance

noncomputable section

namespace PadicSections
namespace G

open GenusZeroSpecialisation HR B

namespace CanonicalCuspElements

theorem gen {K : Type} [Field K] {l n : ℕ} {a : Fin n → Option (HE.Cl K)} (hl : l.Prime)
    (hl0 : (l : HE.Cl K) ≠ 0) (ze : ℕ → HE.Cl K) (hze : IsCompatiblePrimitiveRootsOfUnity l ze)
    (W : towerPlace (HE.Cl K) (RatFunc (HE.Cl K)) (AlgebraicClosure (RatFunc (HE.Cl K))) l (ptS a)) :
    ∃ σ : MarkedLineGaloisGroup l a, twStab W = (Subgroup.zpowers σ).topologicalClosure ∧
      ∀ b, FrattiniFrame.IsCanonicalGeneratorAtLevel l b (ze b) W σ := by
  have hb : twBase (HE.Cl K) (RatFunc (HE.Cl K)) (AlgebraicClosure (RatFunc (HE.Cl K))) l :=
    towerBase_ratFunc l hl hl0
  have h := canonical_inertia_generators (HE.Cl K) (RatFunc (HE.Cl K)) (AlgebraicClosure (RatFunc (HE.Cl K))) l
    (ptS a) hb ze hze W
  obtain ⟨si, hsi, -⟩ := h.1
  refine ⟨si, h.2 si hsi, fun b => ⟨hsi.1, fun V hV t ht m y hy hv => hsi.2 V hV t ht b m y hy hv⟩⟩

end CanonicalCuspElements

end G
end PadicSections
