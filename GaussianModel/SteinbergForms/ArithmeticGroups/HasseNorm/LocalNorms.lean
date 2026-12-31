import GaussianModel.SteinbergForms.ArithmeticGroups.HasseNorm.Norm
import GaussianModel.SteinbergForms.ArithmeticGroups.HasseNorm.NormValuations
import GaussianModel.SteinbergRankThree.ArithmeticGroup.HasseSchilling.CongruentToOne
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.FieldTheory.Finite.GaloisField

noncomputable section
namespace SteinbergForms.Hasse
open NumberField IsDedekindDomain Filter Topology Module TensorProduct
open GaussianFoundations.Ideles hiding ord
open scoped Pointwise
set_option linter.unusedSectionVars false

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K] {v : Place F} {a b : F}

variable (K) in
abbrev IsNormAt (v : Place F) (b : F) : Prop := IsNorm K (v.adicCompletion F) b

theorem exists_norm_near {S : Set (Place F)} (f : S.Finite) (h : ∀ v ∈ S, IsNormAt K v b) {ε : Place F → ℝ} (p : ∀ v, 0 < ε v) :
    ∃ x : K, ∀ v ∈ S, ‖algebraMap F (v.adicCompletion F) (Algebra.norm F x) - algebraMap F _ b‖ < ε v := by
  choose! t e using h
  let w := finBasis F K
  choose c s using fun v => exists_eq_sum w.span_eq (t v)
  obtain ⟨a, h⟩ := (DenseRange.piMap fun _ : Fin (finrank F K) => SteinbergRankThree.Hasse.denseRange_places (K := F)).exists_mem_open
    (f.isOpen_biInter fun v _ => isOpen_lt (f := fun y : _ → ∀ v : Place F, v.adicCompletion F => ‖Algebra.norm (v.adicCompletion F) (∑ i, y i v ⊗ₜ[F] w i) - algebraMap F _ b‖)
      (((continuous_norm_sum w).comp (by fun_prop)).sub continuous_const).norm (continuous_const (y := ε v)))
    ⟨fun i v => c v i, Set.mem_iInter₂.2 fun v m => by simpa only [Set.mem_ofPred, s, e v m, sub_self, norm_zero] using p v⟩
  refine ⟨∑ i, a i • w i, fun v m => lt_of_eq_of_lt ?_ (Set.mem_iInter₂.1 h v m)⟩
  have := norm_tmul (F := F) (1 : v.adicCompletion F) (∑ i, a i • w i)
  simp only [tmul_sum, ← smul_tmul, ← Algebra.algebraMap_eq_smul_one, one_pow, one_mul] at this
  rw [← this]; rfl

variable [IsGalois F K]

theorem IsNorm.dvd (h : IsNormAt K v b) : (deg K v : ℤ) ∣ ord v b := by
  obtain rfl | z := eq_or_ne b 0
  · simp
  obtain ⟨x, l⟩ := exists_norm_near (K := K) (b := b) (Set.finite_singleton v) (by rintro _ rfl; exact h)
    (ε := fun v => ‖algebraMap F (v.adicCompletion F) b‖) fun _ => norm_pos_iff.2 ((map_ne_zero _).2 z)
  exact ord_eq_of_lt (l v rfl) ▸ deg_dvd v x

local notation "N" => Algebra.intNorm (𝓞 F) (𝓞 K)

theorem algebraMap_intNorm (x : 𝓞 K) : algebraMap _ (𝓞 K) (N x) = ∏ g : Gal(K/F), g • x := RingOfIntegers.coe_injective <| by
  rw [map_prod]; exact (congrArg (algebraMap F K) (coe_intNorm x)).trans (Algebra.norm_eq_prod_automorphisms F _)

end SteinbergForms.Hasse
