import Functoriality.SmallRank.Statements.UnitaryShimuraVariety.HasseInvariant
import Functoriality.SmallRank.ModuliSpaces.PELModuli.LocalData
import Functoriality.SmallRank.Statements.UnitaryShimuraVariety.ComplexAnalysis
import Functoriality.SmallRank.ModuliSpaces.PELModuli.Defs02
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open NumberField IsDedekindDomain IsLocalRing
open scoped Matrix
noncomputable section
namespace SG
open _root_.UnitaryShimuraModels
export _root_.UnitaryShimuraModels (AbS Ctx ProjectiveModelSetting)
open AbS
attribute [instance] Ctx.fk Ctx.nk Ctx.nz Ctx.fΩ Ctx.ac Ctx.cz
namespace Ctx
open _root_.UnitaryShimuraModels.Ctx
export _root_.UnitaryShimuraModels.Ctx (D M k s Ω)
variable (c : Ctx)
end Ctx
attribute [instance] ProjectiveModelSetting.cr ProjectiveModelSetting.dom ProjectiveModelSetting.dvr ProjectiveModelSetting.loc
end SG

end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open NumberField IsDedekindDomain IsLocalRing
open scoped Matrix TensorProduct
noncomputable section
namespace SG
open _root_.UnitaryShimuraModels
export _root_.UnitaryShimuraModels (AbS Coc Hasse IsOrderLinearHom FinitePlace₂ IsTangentBaseChange evalAt spm)
open AbS
variable {k : Type} [Field k] [NumberField k] {D : Dat k}
structure HodgeBundleFrameData₂ {i : Lev D} {R : Type} [CommRing R] {s₀ : 𝓞 k →+* R} (S : Sh i s₀) (ω : Coc S.X) : Type 1 where
  str : ∀ a, R →+* Γ(S.X, ω.U a)
  u : ∀ a, NaiveModuliObject₃ i Γ(S.X, ω.U a)
  hu : ∀ a, (ω.aff a).fromSpec ≫ S.c = S.pt (str a) (u a)
  d : ∀ a, (u a).X.Lie
  f : ∀ a, Module.Basis (Fin D.g) Γ(S.X, ω.U a) (d a).V
  chg : ∀ a a' (T : Type) [CommRing T] (φ : Γ(S.X, ω.U a) →+* T) (φ' : Γ(S.X, ω.U a') →+* T) (v : NaiveModuliObject₃ i T)
    (e : v.X.Lie) (g : v.X.A ⟶ (u a).X.A) (g' : v.X.A ⟶ (u a').X.A) (b b' : Fin D.g → e.V)
    (h : ⊤ ≤ (spm φ ≫ (ω.aff a).fromSpec) ⁻¹ᵁ (ω.U a ⊓ ω.U a')),
    (u a).IsNaiveObjectBaseChange₃ φ v g → (u a').IsNaiveObjectBaseChange₃ φ' v g' → spm φ ≫ (ω.aff a).fromSpec = spm φ' ≫ (ω.aff a').fromSpec →
    IsTangentBaseChange φ (d a) e g (f a) b → IsTangentBaseChange φ' (d a') e g' (f a') b' →
    ∃ m : Matrix (Fin D.g) (Fin D.g) T, (∀ j, b j = ∑ l, m j l • b' l) ∧
      m.det = evalAt _ _ h (ω.c a a' : Γ(S.X, ω.U a ⊓ ω.U a'))
def HodgeBundleExists₃ : Prop := ∀ (k : Type) [Field k] [NumberField k] (D : Dat k) (i : Lev D) (R : Type) [CommRing R]
  [IsDedekindDomain R] (s₀ : 𝓞 k →+* R) (S : Sh i s₀), Function.Injective s₀ → i.Ok s₀ →
  ∃ ω : Coc S.X, Nonempty (HodgeBundleFrameData₂ S ω)
def ShField : Prop := ∀ (k : Type) [Field k] [NumberField k] (D : Dat k) (i : Lev D) (K K' : Type) [Field K]
  [CharZero K] [Field K'] (σ : K →+* K') (s₀ : 𝓞 k →+* K) (S : Sh i s₀), Function.Injective s₀ →
  ∃ (S' : Sh i (σ.comp s₀)) (jM : S'.M ⟶ S.M) (j : S'.X ⟶ S.X), IsPullback j S'.f S.f (spm σ) ∧
    j ≫ S.c = S'.c ≫ jM ∧ (∀ (T : Type) [CommRing T] (s : K' →+* T) (u : NaiveModuliObject₃ i T),
      S'.pt s u ≫ jM = S.pt (s.comp σ) u) ∧
    ∀ n : ℕ, (∀ Z ∈ irreducibleComponents S'.X, (n : WithBot ℕ∞) ≤ topologicalKrullDim Z) →
      ∀ Z ∈ irreducibleComponents S.X, (n : WithBot ℕ∞) ≤ topologicalKrullDim Z
end SG

end
end
end MiddleDegreeVanishing
