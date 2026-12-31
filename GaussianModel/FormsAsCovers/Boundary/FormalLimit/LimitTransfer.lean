import GaussianModel.FormsAsCovers.Boundary.FormalLimit.Defs

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Boundary.Tower
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large Grand.GradedComplexes FormsAsCovers.Tests FormsAsCovers.Tests.Mods FormsAsCovers.Tests.Limit FormsAsCovers.Boundary.Big
open RamanujanBound.Descent (cone toCone tri_cone ext_cone coneCongr coneMap ext_comp)
open HomotopyCategory (quotient)
open Filter Topology
open scoped NNReal ENNReal
variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜]
  {r : ℕ} {𝔸 : Axes 𝒜 r} {I : Type} {R : I → Type} [∀ i, Ring (R i)] [∀ i, BigLength (R i)] {U : Ultrafilter I} {c : I → ℝ≥0}
  {E F H : ∀ i, 𝔸.Large (R i)} {X Y : FamHomotopyCategory 𝒜 R}

theorem map_zero (l : IsLocal 𝔸 Y) {f : X ⟶ Y} (h : ∀ i, (value 𝔸 (ev R i)).map f = 0) : ∀ᶠ L in big R U c, (value 𝔸 L.Φ).map f = 0 := by
  obtain ⟨m : X.as ⟶ Y.as, rfl⟩ := (quotient ..).map_surjective f
  choose K s o z using fun i => exists_homotopy (𝔸 := 𝔸) (u := (mapFamCochainComplex (ev R i)).map m) (h i)
  obtain ⟨P, v, p, k⟩ := exists_strict 𝔸 Y s
  let u : Y ⟶ P := (quotient ..).map (toPi (X := Y.as) s) ≫ v
  have zero : (quotient ..).map m ≫ u = 0 := ((quotient ..).map_comp_assoc m _ v).symm.trans <| by
    rw [HomotopyCategory.eq_of_homotopy _ _ (piHomotopy (f := m ≫ toPi (X := Y.as) s) fun i => (z i).some), Functor.map_zero, zero_comp]
  have loc : IsLocal 𝔸 (cone u) := localClass.ext₃ (ext_cone u) l p
  filter_upwards [(loc.tends fun _ => .refl _).isZero fun i => ((tri_cone u).map (value 𝔸 (ev R i))).isIso_left.1
    (let ⟨j, e⟩ := k i; Eq.subst (motive := IsIso) e.symm (IsIso.comp_isIso' (o i) j.isIso_hom))] with L z
  have := ((tri_cone u).map (value 𝔸 L.Φ)).isIso_left.2 z
  exact zero_of_comp_mono ((value 𝔸 L.Φ).map u) (((value 𝔸 L.Φ).map_comp ..).symm.trans ((congrArg _ zero).trans (Functor.map_zero ..)))

end FormsAsCovers.Boundary.Tower
