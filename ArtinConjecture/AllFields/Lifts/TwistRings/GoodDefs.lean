import ArtinConjecture.AllFields.Lifts.TwistRings.Defs
import ArtinConjecture.AllFields.Lifts.TwistRings.IwasawaSubstitution
import ArtinConjecture.AllFields.Lifts.LiftingRing.Representability
noncomputable section
namespace ArtinAllFields.GaloisLifts.TwistRingValuations
open CategoryTheory ArtinSoluble ArtinSoluble.CA Iwasawa IsLocalRing CyclicPatchedModules Gal WordAlgebraLifts
open LiftingRing (𝒴 pt)
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {b : LiftingRing.Base F} {S : F.Lev} {n : ℕ} {O Γ B κ 𝒪 Λ C A R k : Type} [CommRing O] [IsCoef p O]
  [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ] [CommRing B] [IsCNL B] [Field κ] [CommRing 𝒪] [CommRing Λ] [Algebra 𝒪 Λ]
  [CommRing C] [CommRing A] [CommRing R] [Field k] {Pa : Patched E O}
  [CharP κ p] [IsAlgClosed κ] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪] [Algebra (WittVector p κ) 𝒪] [Module.Finite (WittVector p κ) 𝒪] [LiftPatterns.IsCoef 𝒪 p] [IsCNL Λ]
  {X : Site b S n Γ B κ Pa} {Y : Fam 𝒪 Λ X}

structure Fam.Hom (Y : Fam 𝒪 Λ X) [Algebra 𝒪 R] (Y' : Fam 𝒪 R X) (ι : Λ →ₐ[𝒪] R) : Prop where
  r : ∀ l, Y'.r (ι l) = Y.r l
  f : Y'.f = ι.toRingHom.comp Y.f
  ξ : ∀ γ ∈ X.off, Y'.ξ γ = ι (Y.ξ γ)
  ω : Y'.ω = Y.ω

end ArtinAllFields.GaloisLifts.TwistRingValuations
