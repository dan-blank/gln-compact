import ArtinConjecture.SolubleLayers.Main.BoundaryPoints.Family
import ArtinConjecture.SolubleLayers.Main.BoundaryPoints.Crystalline
import ArtinConjecture.SolubleLayers.BoundaryPoints.PolarisedDeterminants
import ArtinConjecture.SolubleLayers.BoundaryPoints.Statement
import ArtinConjecture.SolubleLayers.ZetaCocycles.Transfer
noncomputable section
namespace ArtinSoluble.Main.CrystallineBoundaryPoints
open R.Construct (mem_sup samePl_iff quadChar quadChar_eq_one)
open FrobeniusInertiaGalois₂ (Gal)
open ArtinGalois.Data (LieOverSamePlace)
open ArtinGalois.Fam (Lies Germ ToGerm)
open PadicHodge (Qp)
open Lines (inK)
open IsLocalRing Matrix TensorProduct
variable {B : ArtinGalois.Fam.Base} {Δ : Data B} {c : ArtinGalois.Fam.Coef B} {G : Ground Δ c} {Bz : Z.Base B.p} (M : G.Model Bz)
  {A : Type} [CommRing A] [Algebra (Qp B.p) A] {τ : GQ}

variable (Bz) in
def IsCrystallineAt {K : Subgroup (𝔾 B.p)} (r : MatRep K (ZMod B.p) A) (τ : GQ) : Prop :=
  P.IsCrys (K.comap (Bz.dec τ).toMonoidHom) (P.ofMatrix fun s => r (inK _ (Bz.dec τ s)))

structure IsJet (a : A →ₐ[Qp B.p] Qp B.p) (f : M.Y.𝕋 →+* A) : Prop where
  lin : ∀ o, f (ofO M o) = algebraMap _ _ (toQ M o)
  res : ∀ t, a (f t) = toQ M (M.Y.origin t)

def JetCrys (τ : GQ) : Prop := ∀ (A : Type) [CommRing A] [IsLocalRing A] [Algebra (Qp B.p) A] [Module.Finite (Qp B.p) A] a (f : M.Y.𝕋 →+* A),
  IsJet M a f → ∀ ρ, R.IsRho M.Y ρ → ∀ r : MatRep M.S.GK (ZMod B.p) A, (∀ g, (r g).trace = f (ρ.trace g)) → IsCrystallineAt Bz r τ

variable {M} [IsLocalRing A] {a : A →ₐ[Qp B.p] Qp B.p} {f : M.Y.𝕋 →+* A} {ρ : Det M.S.GK (ZMod B.p) M.Y.𝕋}

theorem JetCrys.dual (h : JetCrys M τ) (hR : M.Reciprocity) : JetCrys M (τ * Qb.conj⁻¹) := fun A _ _ _ _ a f j ρ hρ r hr => by
  have gF : complexConjugation B.p ∈ M.S.F := by simpa using M.S.F_real 1
  have c := h A a f j ρ hρ (MonoidHom.comp r.dual (MonoidHomClass.toMonoidHom (M.S.conjGaloisGroupK _ gF))) fun g => by
    change (r (M.S.conjGaloisGroupK _ gF g)⁻¹)ᵀ.trace = _
    rw [trace_transpose, hr, ← map_inv, Det.trace, (hR.r01.a ρ hρ).conj_dual _ gF (by simpa using M.S.E.complex 1), inv_inv, Det.trace]
  have e : ∀ s, Bz.dec (τ * Qb.conj⁻¹) s = complexConjugation B.p * Bz.dec τ s * (complexConjugation B.p)⁻¹ := fun s => by
    change ofAbsGaloisRat B.p (Bz.loc _ s) = _
    rw [Bz.loc_mul_left, inv_inv, _root_.map_mul, _root_.map_mul, map_inv]; rfl
  have eH : M.S.K.toSubgroup.comap (Bz.dec (τ * Qb.conj⁻¹)).toMonoidHom = M.S.K.toSubgroup.comap (Bz.dec τ).toMonoidHom := Subgroup.ext fun s => by
    change Bz.dec _ s ∈ M.S.K ↔ Bz.dec _ s ∈ M.S.K
    rw [e]; exact ⟨fun k => by simpa [mul_assoc] using M.S.conj_mem_K (inv_mem gF) k, M.S.conj_mem_K gF⟩
  rw [IsCrystallineAt, eH]
  refine crys_dual (r' := fun s => (r (inK _ (Bz.dec (τ * Qb.conj⁻¹) s)))ᵀ) c fun s (hs : Bz.dec τ s ∈ M.S.K.toSubgroup) => ?_
  have : inK M.S.K.toSubgroup (Bz.dec (τ * Qb.conj⁻¹) s) = M.S.conjGaloisGroupK _ gF ⟨_, hs⟩ := by rw [e]; exact dif_pos (M.S.conj_mem_K gF hs)
  rw [this, inK, dif_pos hs]
  change (r (M.S.conjGaloisGroupK _ gF _)⁻¹)ᵀ * _ = _
  rw [← transpose_mul, ← _root_.map_mul, mul_inv_cancel, _root_.map_one, transpose_one]

variable [Module.Finite (Qp B.p) A]

end ArtinSoluble.Main.CrystallineBoundaryPoints
