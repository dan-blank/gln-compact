import AutomorphicForms.GeneralLinear.NumberFields.RealGroups.InfinitePlaces.HarishChandraBoundSteps
import AutomorphicForms.GeneralLinear.NumberFields.Statements.Conjunction.FivePartsStatement
import AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.ArtinType.Main
import AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RiemannHypothesis.GrandRiemannHypothesis
import AutomorphicForms.GeneralLinear.Assembly.Theorems.AllNumberFields
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Towers.Main

open NumberField IsDedekindDomain Filter RamanujanSelberg Matrix

noncomputable section
namespace GeneralLinearForms.Link.A
open LanglandsGroupStatements GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.Main.Top

def Geo : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsCyclotomicExtension {4} ℚ k] (n : ℕ) (f : FormsOfAllRanks.Statement.Eigenform n k),
  3 ≤ n → FormsAsCovers.Summit.Main.Allowed f → FormsAsCovers.Close.Geometry f

def Alw : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsTotallyComplex k], Module.finrank ℚ k = 2 → HalfIntegralAtInfinity k → AllAllowed k

section
open AutomorphicGLn.Statement R
def Real : Prop := ∀ (Q : RationalCuspForms) (F : AllForms), AllSatisfyClassicalTheorems Q F → FormsAsCovers.Statement.Complete Q →
  ∀ {L : GaussianFoundations.Lin} [GaussianFoundations.World L] [GaussianFoundations.Integers.Large L] {Θ : GaussianFoundations.Integers.Theta L} {Z : GaussianFoundations.Flow} {N : GaussianFoundations.Integers.Cover Θ Z},
    LanglandsGroupTheory.Equipped L → LanglandsGroupTheory.Labels N (CyclotomicField 4 ℚ) → ∀ π, (LanglandsGroupTheory.Represents Θ fun p : Place ℚ => Q.α π (ResidueFieldSize p)) → Eig fun p : Place ℚ => Q.α π (ResidueFieldSize p)

theorem real (ind : St_ind) (hI : WeakInduction ℚ GaussianRationalField) : Real := by
  intro Q F hK hC L _ _ Θ Z N hE Λ π hπ
  have := FormsAsCovers.Close.cyclotomic
  have : IsImaginaryQuadratic (CyclotomicField 4 ℚ) := FormsAsCovers.Close.isImaginaryQuadratic
  obtain ⟨⟨hP, V, hV⟩, hB⟩ := hK.2 (CyclotomicField 4 ℚ)
  have known : (sub (F _) fun σ => Eig ((F (CyclotomicField 4 ℚ)).α σ)).SatisfiesClassicalTheorems :=
    ⟨sequenceTheoremsPassToClosedSubfamily_holds _ _ _ (s_cl _) hP, _, adelicHypothesesRestrictToSubfamily_holds _ _ V _ (s_vec s_cusp s_sat _ _ V hP hV) hV⟩
  have hr : LanglandsGroupTheory.Represents Θ (R.res (CyclotomicField 4 ℚ) (Q.α π)) :=
    hπ.restrict Λ (.of_forall fun p w hw v hv => by rw [R.res, placeOverPrimeBelowAndNorm_holds _ p w hw v hv])
  obtain ⟨l, -, hl⟩ := FormsAsCovers.Close.exists_forms hE known hr
  obtain ⟨δ, hδ, e⟩ := ind _ hI (Q.α π) ⟨l.map fun σ => (F _).α σ.1, fun c hc => by
    obtain ⟨σ, -, rfl⟩ := Multiset.mem_map.1 hc
    exact σ.2, hl.mono fun v h => by rw [Multiset.bind_map]; exact h⟩
  exact s_mem _ Q _ hK.1 hB hC π δ (FormsAsCovers.Close.tempered_of_represents hπ).1 hδ e
end

end GeneralLinearForms.Link.A
