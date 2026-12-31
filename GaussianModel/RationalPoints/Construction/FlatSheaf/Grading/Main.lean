import GaussianModel.RationalPoints.Construction.FlatSheaf.Grading.NeutralChain
import GaussianModel.RationalPoints.Construction.FlatSheaf.Grading.Limit
import GaussianModel.RationalPoints.Construction.FlatSheaf.Grading.Subquotient
import GaussianModel.RationalPoints.Construction.FlatSheaf.Sheaf

noncomputable section
namespace GaussianFoundations.Points.Construction.Flat.Stages.Limit.Gives
open Lin.Sub Filter Topology FlatSheaf
open scoped NNReal ENNReal
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} [c.Spectral] [c.spectrum.Growth] {U I ι : Type} [AddCommGroup U]
  [Module ℝ U] [ShiftRightModule c.spectrum U] [FiniteDimensional ℝ U] [Finite ι] {k : Type} [Field k] [Module k L.M] [Scalars k L] [c.C.toClass.HasScalars k]
  {W : Stages c U I} {𝒰 : Ultrafilter I} {K : Lin} [Ranked K] [Module k K.M] [Linear k K] {Λ : W.Limit 𝒰 k K} {F : FlatSheaf k U K} {x : U}
  [Unbounded (𝒰 : Filter I)] {M : Type} {B : ℝ≥0∞} (g : Λ.Gives F) (sw : c.C.HasSwaps)
include g sw

theorem exists_tends {G : ℕ → K.Sub Unit} (m : Monotone G) (n : ∀ l x, F.Neutral x (G l)) : ∃ C : W.Chain, C.Keeps 𝒰 ∧ C.Tends Λ F G :=
  (g.exists_neutral_chain sw m n).imp fun _ h => ⟨h.1, g, n, fun l => (h.2.2 l).1, fun l => (h.2.2 l).2⟩

theorem exists_exact (G : F.Grading) : ∃ C : W.Chain, C.Keeps 𝒰 ∧ C.Tends Λ F G.step ∧ ∀ n j, C.step 0 n j = (W n j).lo ∧ C.step G.n n j = (W n j).hi :=
  (g.exists_neutral_chain sw G.mono G.neutral).imp fun _ h =>
    ⟨h.1, ⟨g, G.neutral, fun l => (h.2.2 l).1, fun l => (h.2.2 l).2⟩, by simp [(h.2.1 _).1 G.zero, (h.2.1 _).2 G.last]⟩

theorem exists_subquot (h : W.IsWeaklyFlat 𝒰) (Q : Subquot K Unit) (bot : ∀ x, F.Neutral x Q.bot) (top : ∀ x, F.Neutral x Q.top) :
    ∃ (W' : Stages c U I) (Λ' : W'.Limit 𝒰 k Q.lin) (F' : _), Λ'.Gives F' ∧ F.IsSubquot Q F' ∧ W'.sites = W.sites ∧ W'.IsWeaklyFlat 𝒰 ∧
      ∀ B, W.IsFlat 𝒰 B → W'.IsFlat 𝒰 (.ofReal Q.size⁻¹ * B) := by
  obtain ⟨C, keeps, t⟩ := g.exists_tends sw (G := fun l => if l = 0 then Q.bot else Q.top)
    (monotone_nat_of_le_succ fun l => by cases l <;> simp [Q.lt.le]) fun l x => by split <;> simp [bot, top]
  have r : Q.size⁻¹.toNNReal * Q.size = 1 := by simp [Q.size_pos.le, Q.size_pos.ne']
  obtain ⟨Λ', e⟩ := t.exists_limit r
  obtain ⟨F', g'⟩ := (keeps.isWeaklyFlat_chain_stages Λ'.tendsto_size h).exists_gives sw Λ'
  exact ⟨_, Λ', F', g', t.isSubquot r g' e, rfl, keeps.isWeaklyFlat_chain_stages Λ'.tendsto_size h, fun _ => keeps.isFlat Λ'.tendsto_size⟩

end GaussianFoundations.Points.Construction.Flat.Stages.Limit.Gives
