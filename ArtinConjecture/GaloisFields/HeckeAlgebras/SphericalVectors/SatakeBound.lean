import ArtinConjecture.GaloisFields.Statements.UnramifiedComputations.SplitFunctionalPieces
import ArtinConjecture.GaloisFields.HeckeAlgebras.SphericalVectors.SatakeExistence
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SatakeParameterBound

variable {k : Type} [Field k] [NumberField k] {n : ℕ} {w : RamanujanSelberg.Pl k}

theorem T_ker (σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) n) (T : σ.V →ₗ[ℂ] (RamanujanSelberg.G k n → ℂ)) (hT0 : T ≠ 0)
    (hT : ∀ g y z, T (σ.π g y) z = T y (z * RamanujanSelberg.finitePlaceEmbedding w g)) : ∀ y, T y = 0 → y = 0 := by
  intro y hy0
  let W : Subrepresentation σ.π := ⟨LinearMap.ker T, fun g y' hy' => by
    rw [LinearMap.mem_ker] at hy' ⊢
    funext z
    rw [hT, hy']
    rfl⟩
  have hyW : y ∈ W.toSubmodule := LinearMap.mem_ker.2 hy0
  have := σ.irr
  rcases IsSimpleOrder.eq_bot_or_eq_top W with h | h
  · rw [h] at hyW
    exact (Submodule.mem_bot ℂ).1 hyW
  · exfalso
    apply hT0
    ext z : 1
    have hz : z ∈ W.toSubmodule := by rw [h]; exact Submodule.mem_top
    simpa using LinearMap.mem_ker.1 hz

theorem hecke_T (σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) n) (T : σ.V →ₗ[ℂ] (RamanujanSelberg.G k n → ℂ))
    (hT : ∀ g y z, T (σ.π g y) z = T y (z * RamanujanSelberg.finitePlaceEmbedding w g)) (y : σ.V) (t : (LocalCorrespondence.lf w).G n) (g : RamanujanSelberg.G k n) :
    RamanujanSelberg.hecke w t (T y) g =
      T (∑ᶠ h ∈ MulAction.orbit (RamanujanSelberg.KO (LocalCorrespondence.lf w).v n) ((t : (LocalCorrespondence.lf w).G n) : (LocalCorrespondence.lf w).G n ⧸ RamanujanSelberg.KO (LocalCorrespondence.lf w).v n),
        σ.π h.out y) g := by
  have hO := orb_fin (x := LocalCorrespondence.lf w) (n := n) t
  let L : σ.V →ₗ[ℂ] ℂ := (LinearMap.proj g).comp T
  have e : L (∑ᶠ h ∈ MulAction.orbit (RamanujanSelberg.KO (LocalCorrespondence.lf w).v n) ((t : (LocalCorrespondence.lf w).G n) : (LocalCorrespondence.lf w).G n ⧸ RamanujanSelberg.KO (LocalCorrespondence.lf w).v n),
        σ.π h.out y) = ∑ᶠ h ∈ MulAction.orbit (RamanujanSelberg.KO (LocalCorrespondence.lf w).v n)
          ((t : (LocalCorrespondence.lf w).G n) : (LocalCorrespondence.lf w).G n ⧸ RamanujanSelberg.KO (LocalCorrespondence.lf w).v n), L (σ.π h.out y) :=
    L.toAddMonoidHom.map_finsum_mem _ hO
  change _ = L _
  rw [e]
  unfold RamanujanSelberg.hecke
  refine finsum_mem_congr rfl fun h _ => ?_
  show _ = T (σ.π h.out y) g
  rw [hT]

end ArtinGaloisProofs.SatakeParameterBound
