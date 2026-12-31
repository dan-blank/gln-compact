import Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.GoodModelTransport
import Functoriality.SmallRank.PadicGroups.JacquetExponents.PolynomialRoots
import Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.CasimirEigenvalue
import Functoriality.SmallRank.AutomorphicForms.RamanujanSelbergGL2.Converse
import Functoriality.SmallRank.PadicGroups.TemperedGL2.Main
import Functoriality.SmallRank.AutomorphicForms.ModerateGrowthGL2.Defs
import Functoriality.SmallRank.AutomorphicForms.RamanujanSelbergGL2.StatementComparison
import Functoriality.SmallRank.AutomorphicForms.ModerateGrowthGL2.BoundedAndSmooth
import Functoriality.SmallRank.AutomorphicForms.AdelicDefinitionsGL2.Main
import Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.IntermediateStatements
import Functoriality.SmallRank.AutomorphicForms.Temperedness.JacquetShalikaExponents
import Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.CentralCharacter
section
open scoped Classical
open NumberField IsDedekindDomain Matrix Complex
open NumberField.InfinitePlace.Completion
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
noncomputable section
namespace TotallyRealModularity
open AutomorphicRepresentationsGL (Cusp Hecke)
namespace Up
open SymplecticTransfer (IntegralGLSubgroup IsIntegralMatrix₃ mem_integralGL_iff_norm_det)
open AdelicSymplecticBasics (Pl Fv)

variable {F : Type} [Field F] [NumberField F] {v : Pl F}

theorem lev_open {e : GT.G F ≃ₜ* GT.AdelicGLTwo₄ F} (hE : GT.IsE e) {π : Cusp F (Fin 2)} {ψ : GT.AdelicGLTwo₄ F → ℂ} (h : ψ ∈ π.fin) :
    IsOpen {k | ∀ g, (fun g => ψ (e g)) (g * GT.jAf k) = (fun g => ψ (e g)) g} := by
  obtain ⟨D⟩ := LocalHarmonicAnalysis.NumberFieldFlath.dat π
  obtain ⟨U, hU, hf⟩ := GT.Bd.lev D LocalHarmonicAnalysis.NumberFieldFlath.tp (φ := ⟨ψ, h.1⟩) h
  exact Subgroup.isOpen_mono (H₁ := U) (H₂ := GT.ModerateCuspFormSmoothing.lv fun g => ψ (e g)) (fun u hu g => by
    show ψ (e (g * GT.jAf u)) = ψ (e g)
    rw [map_mul, GT.ModerateCuspFormSmoothing.e_jAf hE]
    exact hf u hu _) hU
end Up

end TotallyRealModularity
end
end
section
open NumberField Complex
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace TotallyRealModularity.CentralCharacterSatake
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
variable {K : Type} [Field K] [NumberField K]
theorem dim_pos (c : SymmetricPowerDeduction.RI) : 1 ≤ SymmetricPowerDeduction.RI.dim c := by
  rcases c with c | c <;> simp [SymmetricPowerDeduction.RI.dim]
theorem dim_sum_zero {φ : Multiset (SymmetricPowerDeduction.RI × ℝ)} (h : (φ.map fun a => SymmetricPowerDeduction.RI.dim a.1).sum = 0) : φ = 0 := by
  induction φ using Multiset.induction_on with
  | empty => rfl
  | cons a φ _ =>
    have := dim_pos a.1
    simp only [Multiset.map_cons, Multiset.sum_cons] at h
    omega
theorem dim_sum_one {φ : Multiset (SymmetricPowerDeduction.RI × ℝ)} (h : (φ.map fun a => SymmetricPowerDeduction.RI.dim a.1).sum = 1) :
    ∃ c x, φ = {(.inl c, x)} := by
  induction φ using Multiset.induction_on with
  | empty => simp at h
  | cons a φ _ =>
    simp only [Multiset.map_cons, Multiset.sum_cons] at h
    obtain ⟨c | c, x⟩ := a
    · have h' : 1 + (φ.map fun a => SymmetricPowerDeduction.RI.dim a.1).sum = 1 := h
      have e : φ = 0 := dim_sum_zero (by omega)
      exact ⟨c, x, by simp [e]⟩
    · have h' : 2 + (φ.map fun a => SymmetricPowerDeduction.RI.dim a.1).sum = 1 := h
      omega
theorem dim_sum_two {φ : Multiset (SymmetricPowerDeduction.RI × ℝ)} (h : (φ.map fun a => SymmetricPowerDeduction.RI.dim a.1).sum = 2) :
    (∃ c x, φ = {(.inr c, x)}) ∨ ∃ c c' x x', φ = (.inl c, x) ::ₘ {(.inl c', x')} := by
  induction φ using Multiset.induction_on with
  | empty => simp at h
  | cons a φ _ =>
    simp only [Multiset.map_cons, Multiset.sum_cons] at h
    obtain ⟨c | c, x⟩ := a
    · have h' : 1 + (φ.map fun a => SymmetricPowerDeduction.RI.dim a.1).sum = 2 := h
      obtain ⟨c', x', e⟩ := dim_sum_one (φ := φ) (by omega)
      exact Or.inr ⟨c, c', x, x', by rw [e]⟩
    · have h' : 2 + (φ.map fun a => SymmetricPowerDeduction.RI.dim a.1).sum = 2 := h
      have e : φ = 0 := dim_sum_zero (by omega)
      exact Or.inl ⟨c, x, by simp [e]⟩
theorem parR_dim (π : Cusp K (Fin 2)) (w) : ((π.parR w).map fun a => SymmetricPowerDeduction.RI.dim a.1).sum = 2 := by
  obtain ⟨β, a, ε, h1, -, h2, -⟩ := (LocalHarmonicAnalysis.parR_iff π w _).2 rfl
  rw [h2, Multiset.map_map]
  show ∑ i, SymmetricPowerDeduction.RI.dim (a i).1 = 2
  simp_rw [← h1]
  rw [← Fintype.card_sigma, Fintype.card_congr (Equiv.sigmaFiberEquiv β.blk)]
  simp
theorem inf_real (π : Cusp K (Fin 2)) (w : RP K) :
    π.inf w.1.embedding = pz (restrictRealParameterToComplex (π.parR w)) := by
  have hr : (InfinitePlace.mk w.1.embedding).IsReal := by
    rw [InfinitePlace.mk_embedding]; exact w.2
  have e : (⟨_, hr⟩ : RP K) = w := Subtype.ext (InfinitePlace.mk_embedding _)
  rw [Cusp.inf, dif_pos hr, e]
theorem pz_resRC_inr (c : ℕ+ × ℝ) (x : ℝ) : pz (restrictRealParameterToComplex {((.inr c : SymmetricPowerDeduction.RI), x)}) =
    ((x : ℂ) + c.2 * I + ((c.1 : ℕ) : ℂ) / 2) ::ₘ {(x : ℂ) + c.2 * I - ((c.1 : ℕ) : ℂ) / 2} := by
  simp [pz, restrictRealParameterToComplex, sub_eq_add_neg, neg_div]
theorem pz_resRC_inl_pair (c c' : Bool × ℝ) (x x' : ℝ) : pz (restrictRealParameterToComplex (((.inl c : SymmetricPowerDeduction.RI), x) ::ₘ {((.inl c' : SymmetricPowerDeduction.RI), x')})) =
    ((x : ℂ) + c.2 * I) ::ₘ {(x' : ℂ) + c'.2 * I} := by
  simp [pz, restrictRealParameterToComplex]
theorem pz_resRC_weightTwo_eq : pz (restrictRealParameterToComplex {((.inr (1, 0) : SymmetricPowerDeduction.RI), (0 : ℝ))}) = ({1 / 2, -1 / 2} : Multiset ℂ) := by
  rw [pz_resRC_inr]
  norm_num [neg_div]
theorem weightTwo_iff_infinitesimalCharacter [IsTotallyReal K] (π : Cusp K (Fin 2)) (hu : π.Unitary) :
    QuaternionJacquetLanglands.IsWeightTwo π ↔ ∀ τ, π.inf τ = {1 / 2, -1 / 2} := by
  constructor
  · rintro ⟨-, h⟩ τ
    have hr : (InfinitePlace.mk τ).IsReal := IsTotallyReal.isReal _
    rw [Cusp.inf, dif_pos hr, h, pz_resRC_weightTwo_eq]
  · intro h
    refine ⟨hu, fun w => ?_⟩
    have hz := RamanujanSelberg.JacquetShalikaExponentZero.expR (K := K) ⟨⟨2, π⟩, two_pos, hu⟩ (fun τ z hz => by
      have : z ∈ ({1 / 2, -1 / 2} : Multiset ℂ) := h τ ▸ hz
      simp at this
      rcases this with rfl | rfl
      · exact ⟨1, by norm_num⟩
      · exact ⟨-1, by norm_num⟩) w
    have hw := h w.1.embedding
    rw [inf_real] at hw
    rcases dim_sum_two (parR_dim π w) with ⟨c, x, e⟩ | ⟨c, c', x, x', e⟩
    · obtain rfl : x = 0 := hz (.inr c, x) (by rw [e]; simp)
      rw [e, pz_resRC_inr] at hw
      have s := congrArg Multiset.sum hw
      have m : ((0 : ℝ) : ℂ) + c.2 * I + ((c.1 : ℕ) : ℂ) / 2 ∈ ({1 / 2, -1 / 2} : Multiset ℂ) := hw ▸ by simp
      have t0 : c.2 = 0 := by
        have := congrArg Complex.im s
        simp at this
        linarith
      have k1 : (c.1 : ℕ) = 1 := by
        have p := c.1.pos
        have p' : (0 : ℝ) < (c.1 : ℕ) := by exact_mod_cast p
        simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at m
        rcases m with m | m
        · have := congrArg Complex.re m
          simp at this
          have e2 : ((c.1 : ℕ) : ℝ) = 1 := by linarith
          exact_mod_cast e2
        · have := congrArg Complex.re m
          simp at this
          linarith
      have ec : c = (1, 0) := Prod.ext (PNat.eq k1) t0
      rw [e, ec]
    · have m : (1 / 2 : ℂ) ∈ pz (restrictRealParameterToComplex (π.parR w)) := hw ▸ by simp
      rw [e, pz_resRC_inl_pair] at m
      have x0 := hz (.inl c, x) (by rw [e]; simp)
      have x1 := hz (.inl c', x') (by rw [e]; simp)
      simp only at x0 x1
      subst x0 x1
      simp only [Multiset.mem_cons, Multiset.mem_singleton] at m
      rcases m with m | m <;> simpa using congrArg Complex.re m
end TotallyRealModularity.CentralCharacterSatake
end
end
section
namespace TotallyRealModularity
theorem cc : CentralCharacterFromSatake := fun _ _ _ _ π _ _ h => CentralCharacterSatake.cc0 π h
theorem weightTwoIffInfinitesimalCharacter_holds : WeightTwoIffInfinitesimalCharacter := fun _ _ _ _ π hu => CentralCharacterSatake.weightTwo_iff_infinitesimalCharacter π hu
end TotallyRealModularity
end
