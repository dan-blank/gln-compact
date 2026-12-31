import ArtinConjecture.GaloisFields.AutomorphicForms.UnitaryGroups.SiegelSets
import ArtinConjecture.GaloisFields.Statements.WeilRepresentation.Defs
import ArtinConjecture.GaloisFields.Statements.UnitaryGroups.AutomorphicForms
set_option autoImplicit false
noncomputable section
namespace ArtinGalois.GlobalWeilTheta
open Matrix MeasureTheory NumberField IsDedekindDomain ArtinGalois.UGrp ArtinGalois.QuasiSplitUnitaryReduction
open scoped Classical

variable {Kp : Type} [Field Kp] [NumberField Kp] {N : ℕ}

variable {D : Datum Kp (Fin N)}

def intInd {m : ℕ} (v : HeightOneSpectrum (𝓞 Kp)) (x : Fin m → Kv v) : ℂ :=
  if ∀ i, x i ∈ v.adicCompletionIntegers Kp then 1 else 0

def IsArchSchwartz {m : ℕ} (φ : (Fin m → InfiniteAdeleRing Kp) → ℂ) : Prop :=
  ∃ F : SchwartzMap (Fin m → InfinitePlace Kp → ℂ) ℂ,
    ∀ x, φ x = F (fun i w => InfinitePlace.Completion.extensionEmbedding w (x i w))

structure Fac (Kp : Type) [Field Kp] [NumberField Kp] (m : ℕ) where
  S : Finset (HeightOneSpectrum (𝓞 Kp))
  loc : (v : HeightOneSpectrum (𝓞 Kp)) → (Fin m → Kv v) → ℂ
  loc_schwartzBruhat : ∀ v, IsLocallyConstant (loc v) ∧ HasCompactSupport (loc v)
  loc_unr : ∀ v ∉ S, loc v = intInd v
  inf : (Fin m → InfiniteAdeleRing Kp) → ℂ
  inf_schwartz : IsArchSchwartz inf

def Fac.ev {m : ℕ} (φ : Fac Kp m) (x : Fin m → A Kp) : ℂ :=
  φ.inf (fun i => infiniteAdeleProj (x i)) * ∏ᶠ v, φ.loc v (fun i => pv v (x i))

section Lift
attribute [local instance] ArtinGalois.UGrpF.topA
local instance measurableSpace_adelic_group : MeasurableSpace (UnitaryAdelicPoints₂ D) := @borel _ (ArtinGalois.UGrpF.topA D)

end Lift

end ArtinGalois.GlobalWeilTheta
