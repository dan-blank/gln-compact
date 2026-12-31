import Reciprocity.RegularWeight.GaloisRepresentations.CongruenceRelation.CentralCharacters
import Reciprocity.RegularWeight.GaloisRepresentations.RefinementsAtP.WeilDeligneFrobenius
import ArtinConjecture.SolubleLayers.PadicPeriods.CharacterPeriod
noncomputable section
namespace ArtinSoluble.P.Slope
open scoped TensorProduct
open PadicHodge EichlerShimuraIwahori.CyclotomicPeriodFrobenius EichlerShimuraIwahori.RankOneUnitPeriod
variable {p : ℕ} [hp : Fact p.Prime] {H H' : Subgroup (Γ p)} {α β : LRep p 1} {f : ℕ} {c d : Qp p}

def chr (α : LRep p 1) (g : Γ p) : (Qp p)ˣ := Matrix.GeneralLinearGroup.det (α g)
theorem val_chr (g) : (chr α g : Qp p) = (α g).val 0 0 := Matrix.det_fin_one _

theorem isChar (h : IsRepL H α) : IsChar H (chr α) :=
  ⟨fun a ha b hb => by simp only [chr, h.2.1 a ha b hb, map_mul], continuous_id.matrix_det.comp_continuousOn h.2.2⟩

theorem isCrys (h : Crys H α) : IsCrys H (ofChar (chr α)) :=
  ⟨1, α, ⟨.singleton _ _, fun g _ => by
    ext i j; simp [Subsingleton.elim i 0, Subsingleton.elim j 0, ofChar, twist, val_chr]⟩, h⟩

theorem norm_eq (ra : IsRepL H α) (rb : IsRepL H β) (ha : HasUnitPeriodEigenvalue H α f c) (hb : HasUnitPeriodEigenvalue H β f d) (l : H' ≤ H)
    (o : IsOpen (H' : Set (Γ p))) (h : ¬ Generic H' (ofChar (chr α / chr β))) : ‖c‖ * ‖(p : Qp p)‖ ^ f = ‖d‖ := by
  obtain ⟨b, b0, bφ, bσ⟩ := exists_period (LinearMap.ringLmapEquivSelf (Qp p) (Qp p) (Qp p))
    (χ := fun g => epsL g * (chr α / chr β) g⁻¹) (fun g u => by
      rw [mul_smul]; exact LinearMap.ext fun x => congrArg ((epsL g : Qp p) * ·) (u.map_smul ((chr α / chr β) g⁻¹ : Qp p) x)) (not_not.1 h)
  obtain ⟨m, hm⟩ := SemistableCompatibility.LocalGlobalCompatOfFlag.exists_residueDegree_of_isOpen EichlerShimuraIwahori.rDw o
  obtain ⟨u, uσ, uφ⟩ := hasUnitPeriodEigenvalue_pow ha m
  obtain ⟨w, wσ, wφ⟩ := hasUnitPeriodEigenvalue_pow hb m
  have inv : ∀ {α}, IsRepL H α → ∀ g ∈ H, chr α g⁻¹ = (chr α g)⁻¹ := fun {α} r g hg =>
    (MonoidHom.mk' (fun g : H => chr α g) fun a b => (isChar r).1 _ a.2 _ b.2).map_inv ⟨g, hg⟩
  obtain ⟨x, hx⟩ := w.isUnit.dvd (a := b * u.1 * cyclotomicPeriodBcris)
  have xφ := (EichlerShimuraIwahori.fixPhi p H' m o hm).1 x fun g hg => w.isUnit.mul_left_cancel <| by
    have h1 := congrArg (algClosureTensorMap (σB g)) hx
    rw [map_mul, map_mul, map_mul, lt_sig] at h1
    have h2 : (epsL g * (chr α / chr β) g⁻¹ : Qp p) * (α g).val 0 0 = epsL g * (β g).val 0 0 := by
      simp [← val_chr, inv ra g (l hg), inv rb g (l hg)]; field_simp
    replace h2 := congrArg (algebraMap _ (Qp p ⊗[ℤ_[p]] Bcris p)) h2
    rw [map_mul, map_mul _ _ ((β g).val 0 0)] at h2
    have alg : ∀ {R : Type} [CommRing R] {b u t w x b' u' w' x' k a c e : R}, b * u * t = w * x → b' * u' * (e * t) = w' * x' →
        k * a = e * c → k * b' = b → a * u' = u → c * w' = w → w * x' = w * x := by
      rintro R _ b u t w x b' u' w' x' k a c e h0 h1 h2 rfl rfl rfl
      linear_combination h0 - c * h1 - b' * u' * t * h2
    exact alg hx h1 h2 ((Algebra.smul_def ..).symm.trans (bσ g hg)) (uσ g (l hg)) (wσ g (l hg))
  have tφ : ∀ n : ℕ, (coeffTensorMap (Qp p) (φB (p := p)))^[n] cyclotomicPeriodBcris = cyclotomicPeriodBcris * algebraMap (Qp p) _ (p ^ n) := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply, lt_phi, iter_mul, iter_alg, ih, pow_succ, map_mul]; ring
  have e := congrArg (coeffTensorMap (Qp p) (φB (p := p)))^[f * m] hx
  rw [iter_mul, iter_mul, iter_mul, uφ, wφ, tφ, (Function.IsPeriodicPt.const_mul xφ f).eq,
    Function.iterate_fixed (f := coeffTensorMap (Qp p) (φB (p := p))) bφ] at e
  have : c ^ m * p ^ (f * m) = d ^ m := smul_left_injective (Qp p) (m := b * u.1 * cyclotomicPeriodBcris)
    (mt lt_unit.mul_left_eq_zero.1 (mt u.mul_left_eq_zero.1 b0)) (by
      simp only [Algebra.smul_def, map_mul]; linear_combination e - algebraMap (Qp p) (Qp p ⊗[ℤ_[p]] Bcris p) (d ^ m) * hx)
  exact (pow_left_inj₀ (by positivity) (by positivity) hm.1.ne').1 (by simpa [mul_pow, pow_mul] using congrArg norm this)

end ArtinSoluble.P.Slope
