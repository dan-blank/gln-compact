import ArtinConjecture.SolubleLayers.SelmerGroups.LimitFields.Defs
import ArtinConjecture.SolubleLayers.SelmerGroups.Representations.MatrixRepresentation
import ArtinConjecture.SolubleLayers.SelmerGroups.LimitFields.Main
import ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra.Main
import ArtinConjecture.SolubleLayers.SelmerGroups.Representations.Defs
import ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.Defs
import ArtinConjecture.GaloisFields.Statements.GaloisFamilies.SelmerAssembly
import ArtinConjecture.SolubleLayers.SelmerGroups.Kurihara.Defs
set_option autoImplicit false
open ArtinSoluble ArtinSoluble.R IsLocalRing Polynomial Matrix
open scoped Classical
noncomputable section
namespace ArtinGalois.ReciprocityTheoremAssembly
set_option genInjectivity false
set_option genSizeOf false
variable {p : ℕ} [Fact p.Prime] {D₀ D D' : Setting p} {k : PadicCoefficientRing₂ p} {m m' : ℕ}
def classGroupQuotientMap (K : LimitField p) (S : Set (Place p)) : Cl K.toSubgroup S →ₜ* ClassModTorsion K S := ⟨QuotientGroup.mk' _, continuous_quot_mk⟩
section loc
variable {X' : Fam D' k m'} {ρ' : Det D'.GK (ZMod p) X'.T} {a' : AxOn D₀ X' ρ'} {B : Fam D k m}
  {s : WeightAlgebra k m' →ₐ[k.O] WeightAlgebra k m} {n : ℕ} {C : Cyc D.F (p ^ n)} (δ : Desc a' B s n C)
structure Choice (ι₀ ι₁ : Type) [Fintype ι₀] where
  Q : ι₀ → Marked p
  v : ι₁ → Place p
  ψ : ι₁ → 𝔾 p
  z : AuxiliaryPlaceHypotheses D₀ D Q v ψ
  reps : IsReps D.K C.Z (Sum.elim (fun i => (Q i).w) v)
  tot : ∀ i, C.TotRam (Q i).w
  φ' : ι₀ → D'.GK
  hφ : ∀ i, (φ' i : 𝔾 p) = (Q i).φ ∧ (Q i).w.IsFrob D'.K (Q i).φ
  α : ι₀ → ZMod p → Hat a'.P
  β : ι₀ → ZMod p → Hat a'.P
  roots : ∀ i, Roots a' (Q i).w (φ' i) (α i) (β i)
  j : ι₀ → ZMod p
  _δ : δ = δ := rfl
variable {δ} {ι₀ ι₁ : Type} [Fintype ι₀] (c : Choice δ ι₀ ι₁) (M : Modulus D₀ D c.Q c.ψ)
abbrev ModulusTorus : Type := Multiplicative (ι₁ ⊕ Fin M.n → ℤ_[p])
structure Loc where
  𝔮 : Ideal B.TW
  ovr : 𝔮.comap (algebraMap B.T B.TW) = δ.𝔭
  𝔔 : Ideal (Iwasawa B.TW (ModulusTorus c M))
  [prime : 𝔔.IsPrime]
  gen : 𝔔 = 𝔮.map (algebraMap _ _)
  [loc : IsLocalRing (Hat 𝔔)]
  g : Hat δ.𝔭 →+* Hat 𝔔
  hg : IsHatMap ((algebraMap B.TW _).comp (algebraMap B.T B.TW)) δ.𝔭 𝔔 g
  u : ModulusTorus c M →ₜ* ClassModTorsion D.K M.S
  hu : ∀ x, M.e (u x) = .ofAdd (Sum.elim 0 x.toAdd)
  G : Iwasawa B.TW (ClassModTorsion D.K M.S) →+* MvPowerSeries ι₀ (Hat 𝔔)
  GT : ∀ x, G (Iwasawa.push _ u x) = MvPowerSeries.C (toHat 𝔔 x)
  Gφ : ∀ z, G (Iwasawa.of _ (galoisToClassQuotient D.K M.S (Lines.inK D.K (c.Q z).φ))) * MvPowerSeries.C (g (δ.F (c.β z (c.j z)))) =
    1 - MvPowerSeries.X z
  q : ι₀ → Hat 𝔔
  hq : ∀ z, q z * g (δ.F (c.β z (c.j z))) = g (δ.F (c.α z (c.j z)))
attribute [instance] Loc.prime Loc.loc
namespace Loc
variable {c M} (Λ : Loc c M)
abbrev 𝒪 : Type := Hat Λ.𝔔
abbrev 𝔸 : Type := MvPowerSeries ι₀ Λ.𝒪
def 𝒜 (_Λ : Loc c M) : Type := Iwasawa B.TW (Cl D.K.toSubgroup (M.S ∪ C.Z))
instance : CommRing Λ.𝒜 := inferInstanceAs (CommRing (Iwasawa B.TW (Cl D.K.toSubgroup (M.S ∪ C.Z))))
def ev : Iwasawa B.TW (Cl D.K.toSubgroup (M.S ∪ C.Z)) →+* Λ.𝔸 :=
  Λ.G.comp (Iwasawa.push B.TW ((classGroupQuotientMap D.K M.S).comp (Cl.map le_rfl Set.subset_union_left))).toRingHom
instance : Algebra Λ.𝒜 Λ.𝔸 := RingHom.toAlgebra (R := Λ.𝒜) Λ.ev
def pt : Λ.𝔸 →+* ResidueField Λ.𝒪 := (residue Λ.𝒪).comp MvPowerSeries.constantCoeff
instance algPt : Algebra Λ.𝒜 (ResidueField Λ.𝒪) := RingHom.toAlgebra (R := Λ.𝒜) (Λ.pt.comp Λ.ev)
def χ : D.GK →* Λ.𝔸ˣ := (Units.map Λ.G.toMonoidHom).comp ((Iwasawa.univChar B.TW _).comp (galoisToClassQuotient D.K M.S))
def W : MatRep D.GK (ZMod p) Λ.𝔸 := (δ.r.map (MvPowerSeries.C.comp Λ.g)).twist Λ.χ
end Loc
end loc
end ArtinGalois.ReciprocityTheoremAssembly
