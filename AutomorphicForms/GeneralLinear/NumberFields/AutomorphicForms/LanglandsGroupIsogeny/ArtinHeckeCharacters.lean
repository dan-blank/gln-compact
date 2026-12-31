import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupIsogeny.HilbertNinetyIdeleClasses
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupUniqueness.ModelOverNumberField
import GaussianModel.Corollaries.CentralCharacter.Character
import GaussianModel.Corollaries.Basic
import GaussianModel.Corollaries.Galois.Main
import GaussianModel.LanglandsGroup.Models.Main

open Filter Function NumberField GaussianFoundations.Ideles SteinbergRankThree Matrix
open ModelCorollaries.Statement (Rep)

noncomputable section
namespace GeneralLinearForms.Unique.IsArtinParameterOf

section
variable {G : Type} [Group G] [TopologicalSpace G] {d : ℕ}
theorem norm_det (U : unitaryGroup (Fin d) ℂ) : U.1.det ∈ Submonoid.unitSphere ℂ :=
  mem_sphere_zero_iff_norm.2 (CStarRing.norm_of_mem_unitary (det_of_mem_unitary U.2))
def detCharacter₃ (ρ : Rep G d) : G →ₜ* Circle where
  toFun g := ⟨(ρ g).1.det, norm_det _⟩
  map_one' := Subtype.ext (by simp)
  map_mul' g h := Subtype.ext (by simp; rfl)
  continuous_toFun := (continuous_mats ρ).matrix_det.subtype_mk fun _ => norm_det _
def rep (η : G →ₜ* Circle) : Rep G 1 :=
  mkRep (.refl _) ((scalar (Fin 1)).toMonoidHom.comp (Circle.coeHom.comp η.toMonoidHom))
    (Continuous.matrix_diagonal (continuous_pi fun _ => continuous_subtype_val.comp η.continuous)) fun g => by
      ext i j; simp [Subsingleton.elim i j]; exact (Complex.inv_eq_conj (η g).norm_coe).symm
theorem rep_apply (η : G →ₜ* Circle) (g) : (rep η g).1 = diagonal fun _ => (η g : ℂ) := rfl
end

variable {E : Type} [Field E] [NumberField E]

theorem ext_primes {χ ψ : HCh E} (h : ∀ᶠ w in cofinite, χ (primeClass w) = ψ (primeClass w)) : χ = ψ := by
  obtain ⟨N, z, k⟩ := exists_U_le_ker (χ / ψ)
  have g := eventually_cofinite.1 (h.and (eventually_atFin_mem_U E z))
  refine ContinuousMonoidHom.ext fun c => ?_
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective c
  refine div_eq_one.1 (eq_one ((χ / ψ).comp (proj _)) (fun a => ?_) g.toFinset (fun v m a => ?_) x)
  · exact (congrArg (χ / ψ) ((QuotientGroup.eq_one_iff _).2 ⟨a, rfl⟩)).trans (map_one _)
  · rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_not] at m
    exact IdeleClassHilbertNinety.kill_local (fun b q => k _ (m.2 b q)) (div_eq_one.2 m.1) a

variable {M : Model} (Λ : LanglandsGroupTheory.Labels M.N E)
def R (χ : HCh E) (η : Λ.group →ₜ* Circle) : Prop := ∀ᶠ w in cofinite, ∀ u, Λ.IsFrob w u → η u = χ (primeClass w)

theorem exists_right (χ) : ∃ η, R Λ χ η := by
  obtain ⟨d, ρ, h⟩ := ((M.equipped.character M.Θ ⟨χ, rfl⟩).absolute M.absolute).2 Λ
  refine ⟨detCharacter₃ ρ, ?_⟩
  filter_upwards [h, LanglandsGroupTheory.eventually_charAt χ] with w a b u f
  refine Subtype.ext (show (ρ u).1.det = _ from ?_)
  rw [det_eq_prod_roots_charpoly, a u f, Multiset.prod_singleton, b]

variable {Λ}
theorem R.right {χ η η'} (a : R Λ χ η) (b : R Λ χ η') : η = η' := ContinuousMonoidHom.ext fun z => by
  have := ModelCorollaries.Statement.chebotarev (ModelCorollaries.Statement.isChar_mat (rep η)) (ModelCorollaries.Statement.isChar_mat (rep η')) (by
    filter_upwards [a, b] with w a b u m
    rw [rep_apply, rep_apply, a u m, b u m]) z
  exact Subtype.ext (by simpa [rep_apply] using this)

theorem R.left {χ χ' η} (a : R Λ χ η) (b : R Λ χ' η) : χ = χ' := ext_primes <| by
  filter_upwards [a, b, Λ.eventually_exists] with w a b ⟨u, m⟩
  rw [← a u m, b u m]

theorem R.mul {χ χ' η η'} (a : R Λ χ η) (b : R Λ χ' η') : R Λ (χ * χ') (η * η') := by
  filter_upwards [a, b] with w a b u m
  exact congrArg₂ (· * ·) (a u m) (b u m)

end GeneralLinearForms.Unique.IsArtinParameterOf
