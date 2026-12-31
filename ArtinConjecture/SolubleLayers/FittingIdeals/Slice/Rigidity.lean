import ArtinConjecture.SolubleLayers.FittingIdeals.Slice.UniversalTwist
import ArtinConjecture.SolubleLayers.FittingIdeals.Slice.MatrixLemmas
import ArtinConjecture.SolubleLayers.SelmerGroups.SelmerBundles.SelmerVanishing
import ArtinConjecture.SolubleLayers.SelmerGroups.Kurihara.GaloisNumbers
namespace ArtinSoluble.R.Nine
open Polynomial IsLocalRing Lines Density Matrix

variable {p : ℕ} [Fact p.Prime] {D : Setting p} {W : Set (Place p)} {Λ κ ν : Type} [CommRing Λ] [Field κ] [Algebra Λ κ]
  [Fintype ν] [DecidableEq ν] {ρ ρ' : MatRep D.GK ν Λ} {E : ImagQuad p}

theorem localInv_eq_bot {V : MatRep D.GK ν κ} {v : Place p} {g : D.GK} (hg : g • v = v) (h : (1 - V g).det ≠ 0) :
    localInv V.lin v = ⊥ :=
  (Submodule.eq_bot_iff _).mpr fun x hx => eq_zero_of_mulVec_eq_zero h (by
    rw [sub_mulVec, one_mulVec, sub_eq_zero]; exact (hx g hg).symm)

namespace Point
variable (P : Point D Λ κ D.pR W)

abbrev A : Type := Iwasawa Λ (Cl D.K.toSubgroup P.S)

noncomputable instance : Algebra P.A κ := P.f.toRingHom.toAlgebra
instance : IsFiniteZpModule p (Cl D.K.toSubgroup P.S) := System.zpFinite P.good.toIsLevel

noncomputable def H : Subgroup D.GK := (ramKer D.K D.pR).subgroupOf D.K ⊓ (toCl _ P.S).toMonoidHom.ker

instance : P.H.Normal := by unfold H; infer_instance

variable [IsLocalRing Λ] [IsNoetherianRing Λ] [IsAdicComplete (maximalIdeal Λ) Λ] [PComplete p Λ]

instance : CA.IsCNL P.A := {}

end Point
end ArtinSoluble.R.Nine
