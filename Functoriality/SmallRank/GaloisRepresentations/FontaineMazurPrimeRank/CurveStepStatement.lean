import Functoriality.SmallRank.GaloisRepresentations.DworkResidualMatching.Hypotheses
import Functoriality.SmallRank.GaloisRepresentations.FontaineMazurPrimeRank.LiftingStatement
import Functoriality.SmallRank.GaloisRepresentations.FontaineMazurPrimeRank.DescentStatement
import Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.KroneckerProduct
import Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.InertiaLifting
import Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.PrimeTrichotomy
import Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.Statement
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DworkFamily.F
open PolarisedDeformation DworkFamily

def HasBigProjectiveRationalImage {n : ℕ} (p : ℕ) [Fact p.Prime] (K : Fld) (ρb : Rep n (kl p)) : Prop :=
  ∃ Y : GL (Fin n) (kl p), (∀ g ∈ Gal K, ∃ μ : (kl p)ˣ, C.Fix p (μ • (Y⁻¹ * ρb g * Y)).val) ∧
    ∀ A : GL (Fin n) (kl p), C.Fix p A.val → A.val.det = 1 →
      ∃ g ∈ Gal K ⊓ Gal (cyc p), ∃ μ : (kl p)ˣ, (ρb g).val = μ • (Y * A * Y⁻¹).val

def FontaineMazurBigImage : Prop := ∀ n : ℕ, n.Prime → n ≠ 2 → ∃ C : ℕ, ∀ (p : ℕ) [Fact p.Prime] (F : Fld) [NumberField F]
  [IsCMField F] (ι : Ql p ≃+* ℂ) (r : Rep n (Ol p)), C < p → ¬ p ≡ 1 [MOD n] →
  IsRep (Gal F) r → PolarisedDeformation.Pol (PolarisedDeformation.kp F) F (eps p) (gen r) →
  (∃ B : Finset ℕ, ∀ P : Ideal Zb, P.IsMaximal → Off B P → Unram F P r) →
  (∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∉ P →
    ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g ∈ Ine P ⊓ Gal F ⊓ Gal N, r g = 1) →
  (∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → PadicHodge.D.IsPotentiallyCrystalline₂ F P r ∧ PadicHodge.D.dR n p F P r (PolarisedDeformation.eta p n)) →
  PolarisedDeformation.Big F (red r) → HasBigProjectiveRationalImage p F (red r) →
  ∃ π : Cusp F (Fin n), PolarisedDeformation.W0 π ∧ PolarisedDeformation.IsAttachedIntegerExponent π ι (PolarisedDeformation.hf n) r

def BigImageDisjointExtension : Prop := ∀ (l n : ℕ) [Fact l.Prime] (K : Fld) (R : Rep n (Ol l)), Fd K → IsRep (Gal K) R → Big K (red R) →
  ∃ X : Fld, FiniteDimensional ℚ X ∧ GalOver ⊥ X ∧ K ≤ X ∧ ∀ X' K', X ≤ X' → K ≤ K' → LinearlyDisjointFromGalois K K' X' →
    Big K' (red R)

structure BigMonodromyGoursatFq {N n u p l : ℕ} [Fact p.Prime] [Fact l.Prime] {jp : Qb →+* Ql p} {jl : Qb →+* Ql l}
    {Jp : Jac p jp} {Jl : Jac l jl} (Fp : Fam N n u p jp Jp) (Fl : Fam N n u l jl Jl) (q : ℕ) : Prop where
  rat : ∃ Y : GL (Fin n) (kl p), ∀ g, ScalesParameterByRootOfUnity N n u g → ∃ μ : (kl p)ˣ,
    C.Fix q ((μ : kl p) • (Y⁻¹.val * (Fp.rhob g).val * Y.val))
  sl : ∃ Y : GL (Fin n) (kl p), (∀ g, ScalesParameterByRootOfUnity N n u g → ∃ μ : (kl p)ˣ,
    C.Fix q ((μ : kl p) • (Y⁻¹.val * (Fp.rhob g).val * Y.val))) ∧
    ∀ A : GL (Fin n) (kl p), C.Fix q A.val → A.val.det = 1 → ∃ g, Geo g ∧
      C.inn (Fp.rhob g).val = C.inn (Y.val * A.val * Y⁻¹.val)
  goursat_joint_surjective : ∀ g₁ g₂, Geo g₁ → Geo g₂ → ∃ h, Geo h ∧ C.inn (Fp.rhob h).val = C.inn (Fp.rhob g₁).val ∧
    C.inn (Fl.rhob h).val = C.inn (Fl.rhob g₂).val
  irreducible_mod_p : ∀ M : Matrix (Fin n) (Fin n) (kl p), (∀ g, Geo g → M * (Fp.rhob g).val = (Fp.rhob g).val * M) →
    ∃ a : kl p, M = a • 1
  irreducible_mod_l : ∀ M : Matrix (Fin n) (Fin n) (kl l), (∀ g, Geo g → M * (Fl.rhob g).val = (Fl.rhob g).val * M) →
    ∃ a : kl l, M = a • 1
  residual_irreducible_at_p : ∀ V : Submodule (kl p) (Fin n → kl p), (∀ g, Geo g → ∀ v ∈ V, (Fp.rhob g).val *ᵥ v ∈ V) → V = ⊥ ∨ V = ⊤
  residual_irreducible_at_ell : ∀ V : Submodule (kl l) (Fin n → kl l), (∀ g, Geo g → ∀ v ∈ V, (Fl.rhob g).val *ᵥ v ∈ V) → V = ⊥ ∨ V = ⊤

end DworkFamily.F
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DworkFamily.F
open PolarisedDeformation DworkFamily

theorem bigl : DworkFamily.F.BigImageDisjointExtension := by
  intro l n _ K R hK hR hB
  obtain ⟨X, fX, gX, hKX, -, -, h⟩ := PolarisedDeformation.H.imUp l n K R hK hR
  refine ⟨X, fX, gX, hKX, fun X' K' hX hKK hd => ?_⟩
  obtain ⟨e, -, hi⟩ := h X' K' hX hKK hd
  obtain ⟨b1, b2, b3⟩ := hB
  exact ⟨hi b1, e ▸ b2, fun h2 z hz => hKK (b3 h2 z hz)⟩

end DworkFamily.F

end
end
