import AnabelianGeometry.ProPGrothendieckConjecture.OpenImageReduction.Assembly
import AnabelianGeometry.ProPGrothendieckConjecture.OpenImageReduction.SurfaceOpenSubgroups
import AnabelianGeometry.ProPGrothendieckConjecture.OpenImageReduction.SchreierFormula
import AnabelianGeometry.ProPGrothendieckConjecture.Part07.Part05
import AnabelianGeometry.ProPGrothendieckConjecture.HomConjecture.ElementaryQuotients

noncomputable section
namespace ProPGrothendieck.ProPGroupsOfCurves
open AbsoluteGrothendieck ProPGrothendieck.OpenImageReduction ProPGrothendieck.FinitelyGeneratedFields PadicInt Multiplicative
variable {p : ℕ} [Fact p.Prime] {Q I : Type} [Group Q] [TopologicalSpace Q] {γ : I → Q}
def isAbelianizationBasis (p : ℕ) (γ : I → Q) : Prop := ∀ (A : Type) [CommGroup A] [Finite A] (n : ℕ), Nat.card A = p ^ n → ∀ α : I → A,
  ∃! t : Q →* A, IsLocallyConstant t ∧ t ∘ γ = α
theorem exists_padic_character_of_isAbelianizationBasis (H : isAbelianizationBasis p γ) (α : I → ℤ_[p]) : ∃ l : Q →* Multiplicative ℤ_[p], Continuous l ∧ ∀ i, (l (γ i)).toAdd = α i := by
  have h := fun n => H (Multiplicative (ZMod (p ^ n))) n (Nat.card_zmod _) fun i => ofAdd (toZModPow n (α i))
  choose t t1 t2 using fun n => (h n).exists
  choose z hz using fun q : Q => et_lim (fun n => (t n q).toAdd) fun n => congrArg toAdd (DFunLike.congr_fun ((h n).unique
    (y₁ := (AddMonoidHom.toMultiplicative (ZMod.castHom (pow_dvd_pow p n.le_succ) (ZMod (p ^ n))).toAddMonoidHom).comp (t (n + 1)))
    ⟨(t1 (n + 1)).comp _, by
      rw [MonoidHom.coe_comp, Function.comp_assoc, t2]
      exact funext fun i => congrArg ofAdd (cast_toZModPow n (n + 1) n.le_succ _)⟩ ⟨t1 n, t2 n⟩) q)
  refine ⟨.mk' (fun q => ofAdd (z q)) fun q r => congrArg ofAdd (show z _ = z q + z r from ext_of_toZModPow.1 fun n => by simp [hz]),
    continuous_ofAdd.comp ((et_cont_iff z).2 fun n => ?_), fun i => ext_of_toZModPow.1 fun n => (hz _ n).trans (congrArg toAdd (congrFun (t2 n) i))⟩
  simp only [hz]
  exact (t1 n).comp _
def multiplicativeToZMod (p : ℕ) [Fact p.Prime] : Multiplicative ℤ_[p] →* Multiplicative (ZMod p) := AddMonoidHom.toMultiplicative (toZMod (p := p)).toAddMonoidHom
theorem isLocallyConstant_multiplicativeToZMod : IsLocallyConstant (multiplicativeToZMod p) := (IsLocallyConstant.iff_eventually_eq _).2 fun x => by
  filter_upwards [continuous_toAdd.continuousAt.eventually (Metric.ball_mem_nhds x.toAdd one_pos)] with y hy
  refine congrArg ofAdd ((RingHom.sub_mem_ker_iff toZMod).1 ?_)
  rw [ker_toZMod]
  exact mem_nonunits.2 (by rwa [← dist_eq_norm])
end ProPGrothendieck.ProPGroupsOfCurves
