import GaussianModel.Arakelov.Lattices.CoherentApproximation
import GaussianModel.Foundations.Slopes.TensorSlopes02

noncomputable section
namespace Arakelov.Lattice
open GaussianVarieties Setting Ground GaussianFoundations GaussianFoundations.Laurent GaussianCohomology Function Submodule MeasureTheory Topology
open RankTwoForms.Planes (Frame Adm)
open scoped ENNReal NNReal
variable [Ground] {ι κ J J' : Type} [Fintype ι] [Fintype κ] {U U' X : Submodule Tame (J →₀ Tame)} {V V' : Submodule Tame (J' →₀ Tame)}
  {f : (J →₀ Tame) →ₗ[Tame] J' →₀ Tame} {D : L.Div} {x : Tame} {w w' : ℝ} {A : L.Sub ι} {e : ι ↪ J}

theorem exists_within {Q} (𝔉 : Frame matrices Q) {a} (h : RankTwoForms.Planes.Entries Adm a) : ∃ D ≥ 0, ∃ x : Tame, Tame.val x = rows 𝔉 a ∧ x.Within D :=
  have ⟨D, _, s⟩ := matrices.exists_size h.transpose
  ⟨_ ⊔ 0, le_sup_right, .mk (rows 𝔉 a) (by simpa using (𝔉.mor_act s).bundle_graph₃), rfl, .mono (D := matrices.rat.divisor D) (by simpa [Tame.Within] using 𝔉.mor_act s) le_sup_left⟩

def tens (U : Submodule Tame (J →₀ Tame)) (V : Submodule Tame (J' →₀ Tame)) : Submodule Tame (J × J' →₀ Tame) :=
  (⨅ j', U.comap (Finsupp.lcomapDomain (·, j') (Prod.mk_left_injective j'))) ⊓ ⨅ j, V.comap (Finsupp.lcomapDomain (j, ·) (Prod.mk_right_injective j))

@[gcongr] theorem tens_le_tens (u : U' ≤ U) (v : V' ≤ V) : tens U' V' ≤ tens U V := by unfold tens; gcongr

end Arakelov.Lattice
