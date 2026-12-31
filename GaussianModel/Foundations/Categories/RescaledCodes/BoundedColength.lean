import GaussianModel.Foundations.Categories.FirstLimit.DirectSums
import GaussianModel.Foundations.Categories.RescaledCodes.Lengths

noncomputable section
namespace GaussianFoundations.Cat
open CategoryTheory Limits MonoidalCategory Filter Topology Function Statement Bridge
variable {C : ℕ → Type} [∀ n, SmallCategory (C n)] [∀ n, Abelian (C n)] {ξ : ℕ → ℝ}

variable [∀ n, MonoidalCategory (C n)] [∀ n, SymmetricCategory (C n)] [∀ n, Numbers (C n)] [∀ n, Statement.Rules (C n)]
  {I : ∀ n, UnitSubobject (C n)} {E F : TameSeq C ξ} {X : ∀ n, SumSubobject (F.obj n) Unit}

def Shallow (ξ : ℕ → ℝ) (I : ∀ n, UnitSubobject (C n)) : Prop := (∀ n, rnk (I n) = 1) ∧ ∃ c, ∀ᶠ n in hyperfilter ℕ, c ≤ dgr (I n) / (ξ n).exp

theorem Shallow.tame (h : Shallow ξ I) {X : ∀ n, Subobject (F.obj n)} (l : ∀ n, act (I n) ⊤ ≤ auxiliaryTransform (X n)) : IsTame C ξ fun n => X n := by
  obtain ⟨⟨r, c, hc⟩, b, ⟨s, hs⟩, tame⟩ := And.intro h F.2
  have b' n := (isQuot_coe (X n)).bundle_iff.2 (sat_bot (b n) _)
  have full n (Y : SumSubobject (F.obj n) Unit) : rnk Y ≤ rnk (auxiliaryTransform (X n)) := (subobjectRank_mono le_top).trans (by simpa only [subobjectRank_act (b n), r, one_mul] using subobjectRank_mono (l n))
  refine ⟨b', ⟨s, hs.mono fun n => le_trans (by simpa using subobjectRank_mono (le_top (a := auxiliaryTransform (X n))))⟩, fun ε e => ?_⟩
  obtain ⟨a, ha⟩ := tame ε e
  refine ⟨a - c, (ha.and hc).mono fun n ⟨ha, hc⟩ => le_trans (add_le_add ?_ ?_) ha⟩ <;> rw [le_div_iff₀ (ξ n).exp_pos] at hc
  · obtain ⟨Y, -, -, e⟩ := (isQuot_coe (X n)).exists_h₀ (b' n) (-(a * (ξ n).exp))
    exact (h₀_mono (b' n) (by linarith [dgr_nonpos_of_isConstant Spectator.unit.const (I n)])).trans (e.trans_le ((isQuot_top _).le_h₀ (b n) _ bot_le le_top))
  refine (h₁_anti (b' n) (a := a * (ξ n).exp - dgr (I n)) (by linarith)).trans ?_
  obtain ⟨Y, -, le, e⟩ := (isQuot_coe (X n)).exists_h₀ (b' n) (a * (ξ n).exp - dgr (I n))
  obtain ⟨Y', le', rk, sat⟩ := exists_sat (le_top (a := Y))
  have one := degree_sup_le_of_sat (b n) (r n) sat (l n) ⊤
  have two := (isQuot_top _).le_h₀ (Y := Y') (b n) (a * (ξ n).exp) bot_le le_top
  rw [h₁_eq (b' n), h₁_eq (b n), e, ← size_ofSubobject degree, ← size_ofSubobject rank, (subobjectRank_mono le_top).antisymm (full n ⊤), ← rk]
  simp only [top_sup_eq, sup_top_eq, size_top, size_bot, Nat.card_unique, Nat.cast_one] at one two ⊢
  linarith [size_modular degree Y' (auxiliaryTransform (X n)), dgr_le_of_le_of_rnk_le (le_inf le' le) (rk ▸ subobjectRank_mono inf_le_left)]

end GaussianFoundations.Cat
