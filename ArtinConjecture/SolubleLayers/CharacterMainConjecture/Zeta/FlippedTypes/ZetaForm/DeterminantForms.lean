import ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.ZetaForm.Frames
import ArtinConjecture.SolubleLayers.SelmerGroups.Cochains.Continuity
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.MixedTypes.Points
noncomputable section
namespace ArtinSoluble.C.Zeta.Flip.Join
open Z Mix Filter Ultra
open PadicHodge (Qp Γ)
variable {p : ℕ} [Fact p.Prime] {B : Base p} {t : Typ B} {star : Bool} {K : LimitField p} {T : Set (Place p)}
variable {W : Type} [CommRing W] [IsDomain W] [Algebra ℤ_[p] W] [Algebra W (𝕌 p)] [CA.IsCNL W] [PComplete p W] [Coef p W]
open Iwasawa IsLocalRing Topology

section
variable {G H : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] [CommGroup H] [TopologicalSpace H]

variable (p W) in
def lam (inc : G →ₜ* H) : Iwasawa ℤ_[p] G →+* Iwasawa W H := (push W inc).toRingHom.comp (mapCoeff G (algebraMap _ W))

theorem lam_of (inc : G →ₜ* H) (g) : lam p W inc (of _ g) = of W (inc g) := by simp [lam]

instance [IsFiniteZpModule p H] (inc : G →ₜ* H) : IsLocalHom (lam p W inc) := ⟨fun x u => by
  have := IsLocalHom.of_surjective (aug ℤ_[p] G).toRingHom fun a => ⟨_, AlgHom.commutes _ a⟩
  refine isUnit_of_map_unit (aug ℤ_[p] G).toRingHom _ (by_contra fun n => ?_)
  obtain ⟨b, e⟩ := (show IsUnit (algebraMap _ W (aug ℤ_[p] G x)) by simpa [lam] using u.map (aug W H)).exists_right_inv
  refine (mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg (algebraMap W (𝕌 p) (algebraMap _ W (aug ℤ_[p] G x)))) ?_ (Coef.le (p := p) b)).ne
    (by rw [← norm_mul, ← map_mul, e, map_one, norm_one])
  rw [Coef.zp]
  exact ((norm_const _).trans (norm_algebraMap' ℂ_[p] (aug ℤ_[p] G x : ℚ_[p]))).trans_lt (PadicInt.mem_nonunits.1 n)⟩
end

theorem continuous_pt {A X : Type} [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [TopologicalSpace X] (f : A →+* 𝕌 p) (le : ∀ x, ‖f x‖ ≤ 1)
    (lt : ∀ x, ¬ IsUnit x → ‖f x‖ < 1) {h : X → A} (c : IsCont A h) : Continuous fun x => f (h x) := Metric.continuous_iff'.2 fun x r r0 => by
  obtain ⟨k, l⟩ := Ideal.exists_pow_le_of_le_radical_of_fg (I := maximalIdeal A) (J := small f le r0)
    (fun a n => (exists_pow_lt_of_lt_one r0 (lt a n)).imp fun n h => show ‖_‖ < r by simpa using h) (IsNoetherian.noetherian _)
  exact (isCont_self_iff.1 c k x).mono fun y h => by rw [dist_eq_norm, ← map_sub]; exact l h

variable {fr : Frame t K}

def MixedPrime.loc (i : MixedPrime fr) (χ : Twist K) (s : Γ p) : (Qp p)ˣ := χ (Lines.inK _ (decAt B i.base s))

end ArtinSoluble.C.Zeta.Flip.Join
