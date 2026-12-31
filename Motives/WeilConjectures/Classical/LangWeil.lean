import Motives.WeilConjectures.Classical.Points

open Asymptotics Classical Filter FiniteField Module Pointwise Submodule TensorProduct

universe u
namespace Weil

variable {F : Type u} [Field F] {d N : ℕ} {E : ℕ → IntermediateField F (AlgebraicClosure F)}
  [∀ i, Fintype (E i)] (hE : Tendsto (fun i ↦ finrank F (E i)) atTop atTop)
local notation:max "#" i:max => Fintype.card (E i)
local notation "κ" => AlgebraicClosure F
local notation "dim " W:max => finrank F ↥W
local notation:max R "[t]" => MvPolynomial (Fin d) R

namespace LangWeil
open Algebra.TensorProduct

variable {S T A V : Type u} [CommRing S] [Algebra F S] [CommRing T] [Algebra F T] [CommRing A]
  [Algebra F A]

section
variable [AddCommGroup V] [Module F V] (ρ : V →ₗ[F] S) (B C : Submodule F S)
  [Module.Finite F B] [Module.Finite F C]

instance instFiniteSubtypeMemSubmoduleHMul : Module.Finite F ↥(B * C) := .of_fg (.mul .of_finite .of_finite)

end

variable [Algebra (MvPolynomial (Fin d) F) S] [IsScalarTower F (MvPolynomial (Fin d) F) S]
  [Algebra (MvPolynomial (Fin d) F) T] [IsScalarTower F (MvPolynomial (Fin d) F) T] {D D' : ℕ}
  (b : Basis (Fin D) (MvPolynomial (Fin d) F) S) (b' : Basis (Fin D') (MvPolynomial (Fin d) F) T)
  (p q : S →ₐ[MvPolynomial (Fin d) F] T)

local notation "β" => Basis.smulTower (MvPolynomial.basisMonomials _ F) b

section Box
open MvPolynomial

noncomputable abbrev box (N : ℕ) : Submodule F S :=
  span F (β '' (Finset.univ.finsupp fun _ ↦ .range N) ×ˢ .univ)

instance : Module.Finite F (box b N) := .span_of_finite _ (Set.toFinite _)

end Box

open Polynomial

variable (θ : PowerBasis (MvPolynomial (Fin d) F) S)

variable [Fintype F] {ε : ℝ} (hε : 0 < ε)
include hε hE

variable [IsDomain S] {w : S}
  (ne : w * aeval θ.gen (minpoly (MvPolynomial (Fin d) F) θ.gen).derivative ≠ 0)

variable [IsDomain (S ⊗[F] S)]

end LangWeil

open AlgebraicGeometry CategoryTheory Polynomial LangWeil

variable [Finite F] {X : Over (Spec (.of F))} [GeometricallyIrreducible X.hom] (U : Chart X d)

attribute [local instance] MvPolynomial.algebraMvPolynomial in
instance (K : Type u) [Field K] [Algebra F K] : IsDomain (K ⊗[F] U.A) := by
  have := Algebra.Etale.isReduced K[t] (K[t] ⊗[F[t]] U.A)
  have : IsReduced (K ⊗[F] U.A) := isReduced_of_injective _
    (Algebra.IsPushout.cancelBaseChangeAlg F K F[t] K[t] U.A).symm.injective
  have := Set.range_nonempty_iff_nonempty.1 U.nonempty
  have irreducible := U.π.w ▸ (inferInstance : GeometricallyIrreducible (U.π.left ≫ X.hom))
  exact (affine_isIntegral_iff _).1 <| isIntegral_of_irreducibleSpace_of_isReduced _ (H :=
    irreducible.1 _ _ _ ((CommRingCat.isPushout_tensorProduct F K U.A).op.map Scheme.Spec))

instance : IsDomain U.A := (Algebra.TensorProduct.lid F U.A).symm.toMulEquiv.isDomain

instance (i) : Finite (U.A →ₐ[F] E i) := .of_injective _ U.P.comp_val_injective

include hE

end Weil
