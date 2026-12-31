import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.ProPSurfaceExtensions.Defs
import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.FreeProPQuotients.Steps.Part02
import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.FreeProPQuotients.CentralExtension
import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.FreeProPQuotients.CommutingElements
import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.Centralizers.Averages
import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Jets.PolynomialDegree
import AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.PrimitiveRootExponent
import AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CoveringCorrespondences.CountRootOfUnity
import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.FreeProPQuotients.CanonicalSubgroupNorm

noncomputable section
namespace ProPGrothendieck.SO.D
open MulAction Subgroup Topology Filter Function AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.SO.V
open scoped Classical
section
variable {p : ℕ} {B M I : Type} [Group B] [TopologicalSpace B] [IsTopologicalGroup B] [AddCommGroup M] {ρ : Representation ℤ B M} {F : Subgroup B}
section
variable (x : I → F)
def ee (q : B ⧸ F) (j : Option I) : Module.End ℤ (LocallyConstant (V.Sc F) M) := j.elim 1 fun j => rr M q (x j) - 1
theorem cosetOperator_commute_action {q r : B ⧸ F} (h : q ≠ r) (j) (v : F) : Commute (ee (M := M) x q j) (rr M r v) := by cases j; exacts [.one_left _, (rr_commute_of_ne h _ _).sub_left (.one_left _)]
theorem cosetOperator_commute_cosetOperator {q r : B ⧸ F} (h : q ≠ r) (i j) : Commute (ee (M := M) x q i) (ee (M := M) x r j) := by cases j; exacts [.one_right _, (cosetOperator_commute_action x h _ _).sub_right (.one_right _)]
variable [Fintype (B ⧸ F)]
def dd (a : B ⧸ F → Option I) : Module.End ℤ (LocallyConstant (V.Sc F) M) := Finset.univ.noncommProd (fun q => ee (M := M) x q (a q)) fun _ _ _ _ h => cosetOperator_commute_cosetOperator x h _ _
def sz (a : B ⧸ F → Option I) : ℕ := (Finset.univ.filter (a · ≠ none)).card
variable [CompactSpace (V.Sc F)] (de : Dense (Subgroup.closure (Set.range x) : Set F)) (tM : ∀ f : LocallyConstant (V.Sc F) M, ∃ k, p ^ k • f = 0)
  (fz : ∀ τ : Representation ℤ F (LocallyConstant (V.Sc F) M), IsSmoothPrimaryTorsion p τ → ∀ j φ, ∃ d, Z1 ⊤ τ d ∧ d ∘ x = fun i => if i = j then φ else 0)
include de tM fz
end
variable [Fintype (B ⧸ F)] {n : Set (Option I)}
def nm (a : B ⧸ F → Option I) (y : V.Sc F) : V.Sc F := ⟨fun q => if a q = none then q.out else y.1 q, fun q => by dsimp only; split_ifs; exacts [q.out_eq, y.2 q]⟩
variable (F n) in
def FixedCosetCell (m : ℕ) := {c : (B ⧸ F → Option I) × V.Sc F // (sz c.1 = m ∧ ∀ q, c.1 q ∈ n) ∧ nm c.1 c.2 = c.2}
def ce {m} (a : B ⧸ F → Option I) (h : sz a = m ∧ ∀ q, a q ∈ n) (y : V.Sc F) : FixedCosetCell F n m := ⟨(a, nm a y), h, Subtype.ext (funext fun q => by simp only [nm]; split_ifs <;> rfl)⟩
omit [TopologicalSpace B] [IsTopologicalGroup B] in
theorem size_comp_smul₂ (b : B) (a : B ⧸ F → Option I) : sz (fun q => a (b • q)) = sz a := Finset.card_equiv (toPerm b) (by simp)
omit [TopologicalSpace B] [IsTopologicalGroup B] [Fintype (B ⧸ F)] in
theorem normalize_smul₂ (b : B) (a : B ⧸ F → Option I) (y) : nm (fun q => a (b⁻¹ • q)) (b • nm a y) = nm (fun q => a (b⁻¹ • q)) (b • y) := Subtype.ext (funext fun q => by
  change ite _ _ (b * ite _ _ _) = ite _ _ (b * _); split_ifs <;> rfl)
instance (m) : MulAction B (FixedCosetCell F n m) where
  smul b c := ce (fun q => c.1.1 (b⁻¹ • q)) ⟨(size_comp_smul₂ _ _).trans c.2.1.1, fun _ => c.2.1.2 _⟩ (b • c.1.2)
  one_smul c := Subtype.ext (show (fun q => c.1.1 (1⁻¹ • q), nm (fun q => c.1.1 (1⁻¹ • q)) (1 • c.1.2)) = _ by simp [c.2.2])
  mul_smul a b c := Subtype.ext (show (fun q => c.1.1 ((a * b)⁻¹ • q), nm (fun q => c.1.1 ((a * b)⁻¹ • q)) ((a * b) • c.1.2)) = (fun q => c.1.1 (b⁻¹ • a⁻¹ • q), nm (fun q => c.1.1 (b⁻¹ • a⁻¹ • q)) (a • nm (fun q => c.1.1 (b⁻¹ • q)) (b • c.1.2))) by
    rw [normalize_smul₂ a fun q => c.1.1 (b⁻¹ • q)]; simp [mul_smul])
attribute [local irreducible] dd
end
attribute [local irreducible] dd
end ProPGrothendieck.SO.D
