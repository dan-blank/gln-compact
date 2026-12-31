import GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Regular.Main
import GaussianModel.FormsAsCovers.MainTheorem.Diagonal.ShtukaModels.UnitCongruence
import GaussianModel.FormsAsCovers.MainTheorem.Diagonal.ShtukaModels.FibredFactors

noncomputable section

namespace FormsAsCovers.Summit.Far.Regular

open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Filter Topology Set Diagonal Diagonal.True
open QuaternionForms hiding red ulim

variable {L : Lin} [World L] [Arith L] {n d d' : ℕ} [HasField n] [NeZero n] {𝓖 : Grand.Setting L n} {P P' ι : Type} [Limit.Divisors P] [Limit.Divisors P'] [Fintype ι]
  {X : Model P d} {X' : Model P' d'} {B : Fibred 𝓖 X ι} {B' : Fibred 𝓖 X' ι}

theorem Keeps.of_hom (φ : Fibred.Hom (B₀ := B) (B := B')) : Keeps B.toFibration B'.toFibration φ.hom :=
  ⟨fun a => ⟨_, (φ.const a).symm⟩, fun f p => (φ.excess _ f _ p).ge⟩

theorem exists_true (Φ : B.Flows) : ∃ Z : B.Seed, IsWhole Z 40⁻¹ :=
  let ⟨_, _, G⟩ := B.exists_thick univ_mem
  exists_whole (G B.nonempty_amalgam.some) ⟨Φ.hom, Φ.inv, Φ.const, Φ.small, Φ.x, Φ.systems⟩ (by simp) (by norm_num)

end FormsAsCovers.Summit.Far.Regular
