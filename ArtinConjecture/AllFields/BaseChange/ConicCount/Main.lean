import ArtinConjecture.AllFields.BaseChange.ConicCount.ThetaDivisibility
noncomputable section
namespace ArtinAllFields.BaseChange₃
open ArtinSoluble Iwasawa Fld IsLocalRing
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F F' : Fld E} {S T : F.Lev} {𝓝 : Set (Ideal S.Λ)} {ψ : F.G → ℤ_[p]}
  {m : ℕ} {W : Type} [CommRing W] [IsCoef p W] {υ θ Θ : ∀ T : F.Lev, Iwasawa W T.LevelClassGroup} {𝔓 : Ideal (Iwasawa W T.LevelClassGroup)}

theorem dvdAt_of_links (hF : IsFrame S 𝓝 ψ υ) (hθ : IsSystem S 𝓝 υ 1 θ) (hΘ : IsSystem S 𝓝 υ m Θ) (hi : IsInertPow S 𝓝 ψ m θ Θ)
    (h : HasLinks S 𝓝 ψ υ θ Θ) (hT : Adm S 𝓝 T) (h𝔓 : IsGood T ψ (υ T) 𝔓) : DvdAt T 𝔓 (θ T) (Θ T) :=
  ConicCount.Sys.dvdAt ⟨hF, hθ, hΘ, hi, h⟩ hT h𝔓

end ArtinAllFields.BaseChange₃
