import ArtinConjecture.AllFields.Lifts.PrincipalSeries.Defs
import ArtinConjecture.AllFields.Assembly.StageAnnihilator.Specialisation
import ArtinConjecture.AllFields.Assembly.StageAnnihilator.WeylAction
import ArtinConjecture.AllFields.Assembly.StageAnnihilator.LocalUnits
noncomputable section
open scoped Classical Pointwise
namespace ArtinAllFields.GaloisLifts.Fn.IwahoriGrading
open Function ArtinAllFields.Loc ArtinAllFields.Top
variable {N : ℕ} {F Λ A B : Type} [NormedField F] [IsUltrametricDist F] [ProperSpace F] [CommRing Λ] [CommGroup A] [CommRing B] [Algebra Λ B]
  {U : Subgroup Fˣ} {q : (Fin N → Fˣ) →* A} (hU : IsDeep Λ U) (hq : ∀ t, q t = 1 ↔ ∀ i, t i ∈ U)
local notation "𝔾" => GL (Fin N) F
local notation "𝕍" => (GL (Fin N) F ⧸ iwahoriSubgroupWithDiagonal (Fin N) U →₀ Λ)
include hU hq

theorem exists_frame : ∃ θ : 𝔾 → A, IsLocallyConstant θ ∧ (∀ g, ∀ n ∈ unip (Fin N) F, θ (g * n) = θ g) ∧ (∀ g t, θ (g * diag t) = θ g * q t) ∧
    ∃ C, IsCompact C ∧ ∀ g, θ g = 1 → g ∈ C * unip (Fin N) F := by
  have dec (g : 𝔾) : ∃ t w, ∃ a ∈ iwahoriSubgroupWithDiagonal (Fin N) U, ∃ n ∈ unip (Fin N) F, g = a * (perm w * diag t) * n := by
    obtain ⟨a, ha, _, ⟨t, w, rfl⟩, n, hn, e⟩ := iwasawa hU.1 g
    exact ⟨t ∘ w, w, a, ha, n, hn, by rwa [← IwahoriSchwartzHecke.diag_mul_perm]⟩
  obtain ⟨θ, key⟩ : ∃ θ : 𝔾 → A, ∀ t w, ∀ a ∈ iwahoriSubgroupWithDiagonal (Fin N) U, ∀ n ∈ unip (Fin N) F, θ (a * (perm w * diag t) * n) = q t := by
    choose T h using dec
    refine ⟨fun g => q (T g), fun t w a ha n hn => ?_⟩
    obtain ⟨w', a', ha', n', hn', e⟩ := h (a * (perm w * diag t) * n)
    dsimp only
    generalize T _ = t' at e ⊢
    obtain ⟨s, hs, k⟩ := monomial_unique hU.1 (mul_mem (inv_mem ha') ha) (.inr (IwahoriSchwartzHecke.unip_mul hn' (IwahoriSchwartzHecke.unip_inv hn))) ⟨_, _, IwahoriSchwartzHecke.perm_mul_diag t w⟩
      ⟨_, _, IwahoriSchwartzHecke.perm_mul_diag t' w'⟩ (by rw [mul_assoc a'⁻¹, eq_mul_inv_of_mul_eq e]; group)
    have col (w t j) : ∑ i, (perm w * diag t : 𝔾).val i j = t j := by simp only [IwahoriSchwartzHecke.mul_diag_apply]; simp [perm]
    rw [mul_assoc, ← map_mul] at k
    rw [show t' = t * s from funext fun j => Units.ext (by rw [← col w', k, col]), map_mul, (hq s).2 hs, mul_one]
  refine ⟨θ, (IsLocallyConstant.iff_eventually_eq _).2 ?_, ?_, ?_, _, (isCompact_maxCompact.mul ((Set.finite_range perm).isCompact.mul isCompact_maxCompact)), ?_⟩ <;>
    intro g <;> obtain ⟨t, w, a, ha, n, hn, rfl⟩ := dec g <;> rw [key t w a ha n hn]
  · filter_upwards [(continuous_mul_const (perm w * diag t * n)⁻¹).tendsto' (a * (perm w * diag t) * n) a (by group) ((isOpen_iwahori₈ hU.1).mem_nhds ha)] with x m
    exact (congrArg θ (by group)).trans (key t w _ m n hn)
  · exact fun _ m => by rw [mul_assoc _ n, key t w a ha _ (IwahoriSchwartzHecke.unip_mul hn m)]
  · exact fun s => by rw [← map_mul q, ← key (t * s) w a ha _ (IwahoriSchwartzHecke.unip_conj' s hn), map_mul]; congr 1; group
  · exact fun e => Set.mul_mem_mul (Set.mul_mem_mul (iwahori_le_maxCompact hU.1 ha) (Set.mul_mem_mul ⟨w, rfl⟩ (iwahori_le_maxCompact hU.1 (IwahoriSchwartzHecke.diag_mem_iwahori_of_isTame hU.1 ((hq t).1 e))))) hn

variable [Module B (GL (Fin N) F ⧸ iwahoriSubgroupWithDiagonal (Fin N) U →₀ Λ)] [IsScalarTower Λ B (GL (Fin N) F ⧸ iwahoriSubgroupWithDiagonal (Fin N) U →₀ Λ)] {τ : A →* B}
  (hτ : ∀ t (v : GL (Fin N) F ⧸ iwahoriSubgroupWithDiagonal (Fin N) U →₀ Λ), τ (q t) • v = tor Λ U t v)
include hτ

end ArtinAllFields.GaloisLifts.Fn.IwahoriGrading
