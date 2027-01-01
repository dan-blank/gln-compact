import Mathlib
import ArtinConjecture.GaloisFields.Families.Statements.Defs
import ArtinConjecture.GaloisFields.Statements.Hypotheses.Compatibility
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Matrix
noncomputable section
namespace ArtinGaloisProofs.l4
open LocalCorrespondence (WD)

theorem q_gt (x : LocalCorrespondence.LF) : (1 : ℝ) < x.q := by
  have := HeightOneSpectrum.one_lt_absNorm x.v
  unfold LocalCorrespondence.LF.q
  exact_mod_cast this

theorem norm_unif {x : LocalCorrespondence.LF} (ϖ : x.Kˣ) (h : RamanujanSelberg.Unif x.v ϖ) : ‖(ϖ : x.K)‖ = (x.q : ℝ) ^ (-1 : ℤ) := by
  rw [FinitePlace.norm_def]
  unfold RamanujanSelberg.Unif at h
  rw [h, WithZeroMulInt.toNNReal_neg_apply _ (by simp)]
  simp only [LocalCorrespondence.LF.q]
  erw [WithZero.unzero_coe]
  simp

def degHom (x : LocalCorrespondence.LF) : x.W →* Multiplicative ℤ := (MonoidHom.snd _ _).comp x.W.subtype

theorem deg_eq {x : LocalCorrespondence.LF} (w : x.W) : LocalCorrespondence.LF.deg w = (degHom x w).toAdd := rfl

theorem deg_mul {x : LocalCorrespondence.LF} (w w' : x.W) : LocalCorrespondence.LF.deg (w * w') = LocalCorrespondence.LF.deg w + LocalCorrespondence.LF.deg w' := by
  simp [deg_eq]

theorem deg_zpow {x : LocalCorrespondence.LF} (w : x.W) (k : ℤ) : LocalCorrespondence.LF.deg (w ^ k) = k * LocalCorrespondence.LF.deg w := by
  simp [deg_eq, map_zpow]

theorem deg_Phi {a : LocalCorrespondence.ArtinMapFamily} (ha : LocalCorrespondence.IsArt a) {x : LocalCorrespondence.LF} (ϖ : x.Kˣ) (hϖ : RamanujanSelberg.Unif x.v ϖ) (Φ : x.W)
    (hΦ : (a x Φ : x.K) = ϖ) : LocalCorrespondence.LF.deg Φ = -1 := by
  have h1 := (ha x).2.1 Φ
  rw [hΦ, norm_unif ϖ hϖ] at h1
  have hq := q_gt x
  exact (zpow_right_injective₀ (by linarith) (ne_of_gt hq) h1).symm

end ArtinGaloisProofs.l4

namespace ArtinGaloisProofs.l4
open LocalCorrespondence (WD)

theorem scalar1_eq_one (c : ℂ) : Matrix.scalar (Fin 1) c = 1 ↔ c = 1 :=
  ⟨fun h => by simpa using congrFun (congrFun h 0) 0, fun h => by simp [h]⟩

def ofChar {x : LocalCorrespondence.LF} (θ : x.W →* ℂ) (hs : IsOpen {w | θ w = 1}) : WD x 1 where
  ρ := (Matrix.scalar (Fin 1) : ℂ →+* LocalCorrespondence.Mat 1).toMonoidHom.comp θ
  N := 0
  smooth := by
    convert hs using 1
    ext w
    exact scalar1_eq_one (θ w)
  nil := IsNilpotent.zero
  rel := fun w => by simp
  ss := fun w => by
    have : (Matrix.scalar (Fin 1) (θ w)).mulVecLin = θ w • (LinearMap.id : Module.End ℂ (Fin 1 → ℂ)) := by
      ext v j; simp [Matrix.mulVecLin_apply, Pi.single_apply]
    simp only [MonoidHom.coe_comp, Function.comp_apply, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe]
    rw [this]
    exact Module.End.IsSemisimple_smul _ Module.End.isSemisimple_id

end ArtinGaloisProofs.l4
