import ArtinConjecture.SolubleLayers.TwistPolynomials.LayerInduction.Matrices
noncomputable section
namespace ArtinSoluble.G.LayerInduction
open Matrix Charts Sum
variable {F P B Z Δ ι κ σ σ' : Type} [Field F] [Fintype P] [DecidableEq P] [Fintype B] [DecidableEq B] [Fintype Z] [DecidableEq Z]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [CommGroup Δ] [Fintype Δ] [DecidableEq Δ] {cB : B → B} {cZ : Z → Z}

theorem SatisfiesResolventIdentity.poly {G G' : Matrix P P F} {t} (h : SatisfiesResolventIdentity G (diagonal t) G') : ev (pminor G) t ≠ 0 ∧ slope (pminor G) t = pminor G' := by
  obtain ⟨h1, rfl⟩ := sl_iff.1 h
  rw [← ev_pminor] at h1
  exact ⟨h1, slope_pminor h1.isUnit⟩

variable {p : ℕ} [Fact p.Prime] {D : R.Setting p} {C : Ctx D} {L L' : LimitField p} {w : B → Place p} {Q : Gal D L L' Δ}

end ArtinSoluble.G.LayerInduction
