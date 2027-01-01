import ArtinConjecture.GaloisFields.AutomorphicForms.CoefficientLattice.WeylLatticeBound
import ArtinConjecture.GaloisFields.LocalFields.LocalNorm.NormRelation
import Functoriality.SmallRank.AutomorphicForms.UnitaryDefinitions.AscentDescent
set_option autoImplicit false

open NumberField IsDedekindDomain AutomorphyLiftingStatement LocalLiftingRing
open scoped Matrix
noncomputable section
namespace ArtinGaloisProofs.CoefficientPlaceEmbedding
variable {p : ℕ} [hp : Fact p.Prime]

theorem map_diagonal_inv {R S : Type} [CommRing R] [CommRing S] {N : ℕ} (φ : R →+* S) (t : Fin N → Rˣ) :
    Matrix.GeneralLinearGroup.map φ (SymplecticTransfer.dg t)⁻¹ = SymplecticTransfer.dg (fun r => Units.map φ.toMonoidHom (t r)⁻¹) := by
  ext i j
  show (Matrix.diagonal fun i => ((t i)⁻¹ : Rˣ).val).map φ i j =
    Matrix.diagonal (fun r => (Units.map φ.toMonoidHom (t r)⁻¹).val) i j
  rw [Matrix.diagonal_map (map_zero φ)]
  rfl


theorem int_integralGLSubgroup {k : Type} [Field k] [NumberField k] {w : HeightOneSpectrum (𝓞 k)} {N : ℕ}
    (ex : w.adicCompletion k →+* Ql p) (hex : ∀ x, Valued.v x ≤ 1 ↔ ‖ex x‖ ≤ 1)
    (x : GL (Fin N) (w.adicCompletion k)) (hx : x ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin N)) :
    ∀ r s, ‖(Matrix.GeneralLinearGroup.map ex x).val r s‖ ≤ 1 ∧
      ‖((Matrix.GeneralLinearGroup.map ex x)⁻¹).val r s‖ ≤ 1 := by
  obtain ⟨h1, h2⟩ := SymplecticTransfer.mem_integralGLSubgroup.1 hx
  intro r s
  rw [← map_inv]
  refine ⟨(hex _).1 ?_, (hex _).1 ?_⟩
  · have := (ArtinGaloisProofs.LocalNormPrimesOver.vle w (x.val r s) 1).2 (by rw [norm_one]; exact h1 r s)
    rwa [map_one] at this
  · have := (ArtinGaloisProofs.LocalNormPrimesOver.vle w ((x⁻¹).val r s) 1).2 (by rw [norm_one]; exact h2 r s)
    rwa [map_one] at this

end ArtinGaloisProofs.CoefficientPlaceEmbedding
