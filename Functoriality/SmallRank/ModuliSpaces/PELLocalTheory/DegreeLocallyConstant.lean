import Functoriality.SmallRank.ModuliSpaces.HeckeCorrespondences.Defs
import Functoriality.SmallRank.ModuliSpaces.PELLocalTheory.PlacesAsIdeals
import Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.PreimageOrder
import Functoriality.SmallRank.ModuliSpaces.PELLocalTheory.BaseChangeDivisibility
import Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.ClosedConditionsOnPoints
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing
noncomputable section
namespace MiddleDegreeVanishing.HeckeCorrespondence.DegreeBaseChange
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS
section bc
variable {R S S' : Type} [CommRing R] [CommRing S] [CommRing S'] {g : ℕ}
theorem nsmul_id_baseChange₃ {σ : R →+* S} {X : AbS R g} {X' : AbS S g} {a : X'.A ⟶ X.A} (hX : IsBC σ X X' a) (n : ℕ) :
    Hom.m (n • Hom.id X') ≫ a = a ≫ Hom.m (n • Hom.id X) := by
  obtain ⟨b, hb⟩ := bcHom_holds R S σ g g X X' a X X' a hX hX
  rw [← (hb _).1, map_nsmul, ← (hb (Hom.id X)).2 (Hom.id X') (by simp)]
end bc
end MiddleDegreeVanishing.HeckeCorrespondence.DegreeBaseChange
namespace MiddleDegreeVanishing.HeckeCorrespondence
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS DegreeBaseChange
theorem qiLoc : QuasiInverseIsLocal := by
  intro T _ _ g X Y φ ψ₀ n m hn hψ H
  have hiso : IsIsog φ := (isogOf_holds T g X Y φ ψ₀ n hn hψ).1
  obtain ⟨J, hJ⟩ := (killsKernelIsClosed_holds₂ T g X Y X φ (m • Hom.id X)).1 hiso
  have hJ0 : J = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    by_contra hx0
    obtain ⟨A, _, σ, X', Y', a, b, φ', ψ', hσ, hX, hY, hc, hq⟩ := H x hx0
    have hk : Kills φ' (m • Hom.id X') := by
      intro B _ _ y h0
      have e : Hom.app (Hom.comp ψ' φ') _ y = 0 := by
        rw [Hom.comp_app, h0]; simp
      rw [hq] at e
      exact e
    exact hσ ((hJ A σ X' Y' X' a b a φ' (m • Hom.id X') hX hY hX hc (nsmul_id_baseChange₃ hX m)).1 hk hx)
  have hk := (hJ T (RingHom.id T) X Y X (𝟙 _) (𝟙 _) (𝟙 _) φ (m • Hom.id X) (IsBC.id X) (IsBC.id Y) (IsBC.id X)
    (by simp) (by simp)).2 (by rw [hJ0]; exact bot_le)
  obtain ⟨χ, hχ, -⟩ := factor_holds T g g g X Y X φ (m • Hom.id X) hiso hk
  exact ⟨χ, hχ⟩
end MiddleDegreeVanishing.HeckeCorrespondence
