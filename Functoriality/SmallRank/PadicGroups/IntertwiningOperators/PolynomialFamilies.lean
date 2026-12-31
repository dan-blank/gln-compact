import Functoriality.SmallRank.PadicGroups.IntertwiningOperators.LiftedRadicals
import Functoriality.SmallRank.PadicGroups.IntertwiningOperators.UnipotentModulus
import Functoriality.SmallRank.PadicGroups.MetaplecticCover.SiegelCharacter
import Functoriality.SmallRank.PadicGroups.WhittakerAsymptotics.GeneralLinearBounds
import Functoriality.SmallRank.LFunctions.LocalFactors.ConeSum
import Functoriality.SmallRank.PadicGroups.MetaplecticCover.SignedPermutations
import Functoriality.SmallRank.PadicGroups.MetaplecticCover.ParabolicSubgroups
import Functoriality.SmallRank.LFunctions.LocalZetaIntegrals.UnramifiedComputation
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
noncomputable section
namespace SymplecticTransfer.PolynomialSectionFamilies.K
open AdelicSymplecticBasics G1
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F}

section mat
variable {A : Type} [CommRing A] (α β : Fin n)
def SymmetricElementaryMatrix : Matrix (Fin n) (Fin n) A := of fun a b => if (a = α ∧ b = β) ∨ (a = β ∧ b = α) then 1 else 0
def PP : Matrix (Fin n) (Fin n) A := diagonal fun a => if a = α ∨ a = β then 1 else 0
theorem transpose_EE : (SymmetricElementaryMatrix α β : Matrix _ _ A)ᵀ = SymmetricElementaryMatrix α β := by
  ext a b; simp only [SymmetricElementaryMatrix, transpose_apply, of_apply]; congr 1; exact propext (by tauto)
def bE (t : A) : Sym n A := ⟨t • SymmetricElementaryMatrix α β, by
  change (t • SymmetricElementaryMatrix α β)ᵀ = _; rw [transpose_smul, transpose_EE]⟩
end mat
variable (α β : Fin n)
end SymplecticTransfer.PolynomialSectionFamilies.K
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
noncomputable section
namespace SymplecticTransfer.PolynomialSectionFamilies.K
open AdelicSymplecticBasics G1
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F}
variable {ψ : AddChar (Fv F v) Circle}
theorem lf (hc : Continuous ψ) (h : OddUnram v ψ) : LocalFactorsTheory.LF (localFieldHaar v) (qv v) ψ :=
  ⟨one_lt_residueCard₇ v, fun b => exists_norm_zpow, fun j => by
      have : Metric.closedBall (0 : Fv F v) (qv v ^ j) = {x | ‖x‖ ≤ qv v ^ j} := by ext; simp
      rw [this, Measure.real, localVolume_ball, ENNReal.toReal_ofReal (zpow_pos (residueCard_pos₃ v) _).le],
    h.1, hc, h.2.1, by
      obtain ⟨b, h1, h2⟩ := h.2.2
      exact ⟨b, h1.antisymm ((one_lt_norm_iff b).1 (not_le.1 fun h' => h2 (h.2.1 b h'))), h2⟩⟩
variable (ψ) in
def GG (α β : Fin n) (t : Fv F v) : ℂ :=
  ∫ x in {x | ‖x‖ ≤ 1}, (ψ ((x ᵥ* (bE α β t).1) ⬝ᵥ x / 2) : ℂ) ∂integralVectorHaar n v
theorem quad (α β : Fin n) (t : Fv F v) (x : Fin n → Fv F v) : (x ᵥ* (bE α β t).1) ⬝ᵥ x / 2 =
    if α = β then t * x α ^ 2 / 2 else t * x α * x β := by
  have e : (SymmetricElementaryMatrix α β : Matrix _ _ (Fv F v)) = if α = β then single α α 1 else single α β 1 + single β α 1 := by
    refine Matrix.ext fun a b => ?_
    split_ifs with h
    · subst h; simp [SymmetricElementaryMatrix, single, eq_comm]
    · simp only [SymmetricElementaryMatrix, single, of_apply, Matrix.add_apply, eq_comm (a := a), eq_comm (a := b)]
      split_ifs <;> simp_all
  have s : ∀ a b : Fin n, (x ᵥ* single a b (1 : Fv F v)) ⬝ᵥ x = x a * x b := fun a b => by
    rw [← dotProduct_mulVec, single_mulVec, one_mul]; exact dotProduct_single _ _ _
  simp only [bE, vecMul_smul, smul_dotProduct, e]
  split_ifs
  · rw [s, smul_eq_mul]; ring
  · rw [vecMul_add, add_dotProduct, s, s]; simp; ring
end SymplecticTransfer.PolynomialSectionFamilies.K
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
noncomputable section
namespace SymplecticTransfer.PolynomialSectionFamilies
open AdelicSymplecticBasics LocalFactorsTheory
theorem cancel_line {D I R : ℂ → ℂ} (hD : Differentiable ℂ D) (h0 : ∃ s, D s ≠ 0) (hI : ContinuousAt I 0)
    (hR : ContinuousAt R 0) (e : ∀ᶠ s in 𝓝 0, D s * I s = D s * R s) : I 0 = R 0 := by
  have a := hD.differentiableOn.analyticOnNhd isOpen_univ
  rcases (a 0 trivial).eventually_eq_zero_or_eventually_ne_zero with h | h
  · obtain ⟨s, hs⟩ := h0
    exact (hs (a.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ trivial h trivial)).elim
  · refine tendsto_nhds_unique_of_eventuallyEq (l := 𝓝[≠] 0) (hI.tendsto.mono_left nhdsWithin_le_nhds)
      (hR.tendsto.mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [h, e.filter_mono nhdsWithin_le_nhds] with s a b using mul_left_cancel₀ a b
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F} {ψ : AddChar (Fv F v) Circle}
  {M : Mp n v ψ} {𝔣 : Fam n v} {l l' l'' : 𝔣.Ch}
end SymplecticTransfer.PolynomialSectionFamilies
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
noncomputable section
namespace SymplecticTransfer.PolynomialSectionFamilies
open AdelicSymplecticBasics LocalFactorsTheory
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F} {ψ : AddChar (Fv F v) Circle}
  {M : Mp n v ψ} {𝔣 : Fam n v} {l l' l'' : 𝔣.Ch}
theorem cs_uniq {y} {W W' : GL (Fin n) (Fv F v) → ℂ} (h : IsCasselmanShalika ψ y W) (h' : IsCasselmanShalika ψ y W') : W = W' :=
  funext fun g => by
    obtain ⟨u, μ, k, hk, hu, rfl⟩ := iwasawa_GL g
    rw [h u μ k hk hu, h' u μ k hk hu]
theorem schur_perm (π : Equiv.Perm (Fin n)) (μ) (y : Fin n → ℂ) : schur μ (y ∘ π) = schur μ y := by
  have : ∀ k, hc (y ∘ π) k = hc y k := fun k => by
    simp only [hc, ← MvPolynomial.eval_rename, MvPolynomial.rename_hsymm]
  simp only [schur, this]
  rw [← Equiv.prod_comp π y]; rfl
end SymplecticTransfer.PolynomialSectionFamilies
end
end
