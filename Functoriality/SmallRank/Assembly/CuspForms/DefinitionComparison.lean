import Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.LatticeQuotientMeasure
import Functoriality.SmallRank.Statements.CuspForms.Converses
import Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.UnitaryHeckeCharacter
import Functoriality.SmallRank.Assembly.CuspForms.Main
import Functoriality.SmallRank.PadicGroups.JacquetExponents.Converse
import Functoriality.SmallRank.AutomorphicForms.Temperedness.LocalConverse
import Functoriality.SmallRank.Assembly.CuspForms.VectorForm
import Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.FiniteAndInfinitePlaces
import Functoriality.SmallRank.Assembly.CuspForms.FunctionForm
import Functoriality.SmallRank.AutomorphicForms.Temperedness.GlobalConverse
section
open NumberField IsDedekindDomain MeasureTheory Matrix Complex Filter
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace RamanujanSelberg
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicComparison (Rp GLv)
namespace CuspFormWellDefinedness
theorem exists_pi (K : Type) [Field K] [NumberField K] (n : ℕ) (hn : 0 < n) :
    ∃ (π : Cusp K (Fin n)) (v : Pl K), π.Unitary ∧ ∀ w, w ≠ v → (π.loc w).Sph := by
  obtain ⟨v⟩ : Nonempty (Pl K) := inferInstance
  have sf := SimpleTraceFormula.soft K n
  have lv := sf.hasCompactOpenSubgroupBasis_local
  obtain ⟨μ, uμ⟩ : ∃ μ : Measure (GLv (Fin n) v), SimpleTraceFormula.IsTwoSidedHaarMeasure μ := ⟨Measure.haar, sf.localHaarTwoSided v _ inferInstance⟩
  obtain ⟨⟨t⟩, h⟩ := SimpleTraceFormula.simpleSupercuspidal_types K v n μ hn
  obtain ⟨a, -, b⟩ := h t
  obtain ⟨ρ, g, i, -⟩ := a 1 one_ne_zero
  obtain ⟨-, sc, -⟩ := (b ρ g).2 1 i
  let R : ∀ w : Pl K, Rp (GLv (Fin n) w) := Function.update (fun _ => Classical.arbitrary _) v ρ
  obtain ⟨π, -, hU, -, hs⟩ := SimpleTraceFormula.supercuspidalGlobalises_holds K n 1 {v} R hn one_pos ⟨v, by simp⟩ fun w hw => by
    rw [Finset.mem_singleton.1 hw]
    show AutomorphicRepresentationsGL.SC (R v)
    rw [show R v = ρ from Function.update_self ..]
    exact sc
  exact ⟨π, v, hU, fun w hw => hs w (by simpa using hw)⟩
end CuspFormWellDefinedness
open CuspFormWellDefinedness in
theorem cuspFormExistsEveryRank_holds : CuspFormExistsEveryRank := fun F _ _ n hn => by
  obtain ⟨π, v, hU, hs⟩ := exists_pi F n hn
  obtain ⟨f, hf, h1, h2⟩ := up F ⟨⟨n, π⟩, hn, hU⟩
  refine ⟨f, hf, ?_, fun τ => ⟨_, h2 τ⟩⟩
  filter_upwards [eventually_cofinite_ne v] with w hw
  exact ⟨_, h1 w (hs w hw)⟩
end RamanujanSelberg
end
end
section
open NumberField IsDedekindDomain MeasureTheory Matrix Complex Filter
open scoped Classical
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace RamanujanSelberg
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open CharactersWithLocalConditions (Fld)
namespace CuspFormFaithfulness
variable {K : Type} [Field K] [NumberField K]
theorem uniq {n : ℕ} (π π' : Cusp K (Fin n)) (n0 : 0 < n) (h : ∀ᶠ v in cofinite, satR π v = satR π' v) : π = π' := by
  obtain ⟨e, k⟩ := RankinSelbergTheory.Main.isobaric_strong_multiplicity_one K 1 1 (fun _ => n) (fun _ => n) (fun _ => π) (fun _ => π') (fun _ => n0) (fun _ => n0) rfl (by
    filter_upwards [h, (LocalHarmonicAnalysis.flathAll K n π).unr, (LocalHarmonicAnalysis.flathAll K n π').unr] with v e a b
    obtain ⟨-, l, s, t⟩ := satakeLocalComponentProperties_holds K n π v
    obtain ⟨-, l', s', t'⟩ := satakeLocalComponentProperties_holds K n π' v
    obtain ⟨α, p⟩ := s.1 (a _ l)
    obtain ⟨α', p'⟩ := s'.1 (b _ l')
    exact ⟨fun _ => α, fun _ => α', fun _ => p, fun _ => p', by simp only [← t α p, ← t' α' p', e]⟩)
  obtain ⟨_, u⟩ := k 0
  exact LocalHarmonicAnalysis.multiplicityOne₄ K n _ _ u
end CuspFormFaithfulness
open CuspFormFaithfulness
end RamanujanSelberg
end
end
