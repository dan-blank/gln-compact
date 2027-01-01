import ArtinConjecture.SolubleLayers.LinearMethod.Families.LimitFields.LimitForms
import ArtinConjecture.SolubleLayers.LinearMethod.LimitFieldLemmas
import ArtinConjecture.SolubleLayers.LinearMethod.BoundaryVectors.Defs
import ArtinConjecture.GaloisFields.Statements.ZetaTower.ZetaOperator
import ArtinConjecture.SolubleLayers.LinearMethod.BoundaryVectors.UniversalSite
import ArtinConjecture.SolubleLayers.LinearMethod.Families.LimitFields.Reciprocity
import ArtinConjecture.SolubleLayers.LinearMethod.Families.LimitFields.AlgebraicTwists
import ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.EdgeFilters
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.GaussSum
noncomputable section
namespace ArtinSoluble.L.Fam.Scal
open Filter Topology Ultra
open Loc (integerWeights)
open scoped Nat
variable {p : ℕ} [hp : Fact p.Prime]

variable (B : Base p) [IsIso B] {W : Basic} {L : LimitField p} [B.Over L.toSubgroup] {S : Set (Place p)}
  [Fact (IsLevel L.toSubgroup S)] {ν ϰ χ : Ch L} {χ' : ℕ → GQ → ℂ_[p]} {k : GQ → ℤ}

theorem loc_artin_mem_inertia (g) {u : (B.fld L g)ˣ} (h : ‖u.1‖ = 1) : (B.loc L g (art _ u)).1 ∈ (B.place g).I :=
  B.dec_mem_I.2 (hasDeg_artinMap (by rw [h, one_pow, pow_zero]))

section
variable {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] (π : L.toSubgroup →ₜ* G) [B.HasEll π] (g : 𝔾 p)

theorem ell_comp (u : (B.fld L g)ˣ) (h : ‖u.1‖ = 1) : ((B.edge π).ℓ (B.comp g π u)).toAdd = (B.sign g : ℤ) * Vec.logNorm u.1 := by
  have := ((ClassFieldTheory₃.Model.val_eq (cyclotomicCharacter_artinMap u)).2 0).1 (by rw [ClassFieldTheory₃.norm_norm, h, one_pow, pow_zero])
  rw [B.edge_ℓ, B.comp_apply, Base.HasEll.ellOn_apply, toAdd_ofAdd, B.ell_inertia (loc_artin_mem_inertia B g h), B.coe_loc, B.eps_dec, cyclotomicCharacter_artinMap, this]
  simp [Units.smul_def, Vec.logNorm]

def site : Vec.Site (B.fld L g) (B.edge π) where
  π := B.comp g π
  mem u h := by
    rw [B.edge_D, B.comp_apply]
    exact Subgroup.mem_iSup_of_mem (B.place g) (Subgroup.mem_iSup_of_mem (B.place_mem g) ⟨_, loc_artin_mem_inertia B g h, rfl⟩)
  ker u h := by rw [← toAdd_eq_zero, ell_comp B π g u h]; simp
end

variable {B}

theorem isAlg (h : IsLift B χ χ' k) (g : 𝔾 p) : Loc.IsAlg (B.comp g χ) ∧
    ∀ s : PadicAbsoluteGaloisGroup₂ p, integerWeights (B.comp g χ) (s.toAlgHom.comp (B.fld L g).val) = k (toAbsoluteGalois p (B.dec₀ s * g)) := by
  have e := fun s => (congrArg (Function.invFun (Int.cast : ℤ → ℂ_[p])) (h.wt_comp g s)).trans (Function.leftInverse_invFun Int.cast_injective _)
  exact ⟨ArtinSoluble.C.Rec.ClassFieldTheory₂.embeddingOfGalois_surjective.forall.2 fun s => (h.wt_comp g s).trans (congrArg _ (e s).symm), e⟩

end ArtinSoluble.L.Fam.Scal
