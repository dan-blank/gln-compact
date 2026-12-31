import ArtinConjecture.AllFieldsProofs.EveryField.ThinOperatorCompression.HeckePrime
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFields.EF.Rat
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ LocalAtP Filter IsLocalRing
open Pat (OO)
open scoped Classical TensorProduct
variable {p : ℕ} [Fact p.Prime] {W : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] {D : Setting p} {A : D.Cls} {n b m : ℕ} {S : D.K.Lev}

namespace Ctx
variable {X : Ctx W A}
open ArtinAllFieldsProofs.ThinOperatorCompressionProduct.TA

section
variable [(X.PlainLocus n b S).IsPrime]
  (huniq : ∀ {k : Type} [Field k] (φ : FractionRing (𝕋 (OO W) D.K n ⧸ CompressionHeckePrime X n b S) →+* k) {val : X.Ops n S → k},
    (X.𝔱.fr n S).Has ((X.𝔱.fr n S).ord X.𝔱.𝔫) (φ.comp (gen (CompressionHeckePrime X n b S))) val → val = φ ∘ (X.𝔱.fr n S).theta (CompressionHeckePrime X n b S))
  (θ : X.polys n S →+* FractionRing (𝕋 (OO W) D.K n ⧸ CompressionHeckePrime X n b S)) (hθ : ∀ T, θ T = (X.𝔱.fr n S).theta (CompressionHeckePrime X n b S) T.1)
include huniq hθ

theorem _root_.ArtinAllFieldsProofs.ThinOperatorCompressionProduct.TA.unit_eq {G : X.Poly n S} {u v : PlainUniversalRingEmpty (OO W) D n}
    (h : ∀ γ : X.Gen n b 1 S, γ.x u * γ.ev G - γ.x v ∈ maximalIdeal γ.R) (γ : X.Gen n b 1 S) :
    algebraMap (Q X n b S) (K X n b S) (Ideal.Quotient.mk (X.PlainLocus n b S) u) * CompressionThetaInFunctionField X n b S θ G =
      algebraMap (Q X n b S) (K X n b S) (Ideal.Quotient.mk (X.PlainLocus n b S) v) := by
  have e := (residue_eq_zero_iff _).2 (h γ)
  rw [map_sub, map_mul, res_ev huniq θ hθ, ← psi_mk, ← psi_mk, ← map_mul, ← map_sub] at e
  exact sub_eq_zero.1 ((psi γ).injective (e.trans (map_zero _).symm))

theorem _root_.ArtinAllFieldsProofs.ThinOperatorCompressionProduct.TA.mk_ne {𝔭 : Ideal (PlainUniversalRingEmpty (OO W) D n)} (hle : X.PlainLocus n b S ≤ overK 𝔭) {v : PlainUniversalRingEmpty (OO W) D n}
    (hv : v ∉ overK 𝔭) : algebraMap (Q X n b S) (K X n b S) (Ideal.Quotient.mk (X.PlainLocus n b S) v) ≠ 0 := by
  rw [Ne, map_eq_zero_iff _ (IsFractionRing.injective _ _), Ideal.Quotient.eq_zero_iff_mem]
  exact fun h => hv (hle h)

end

end Ctx
end ArtinAllFields.EF.Rat
