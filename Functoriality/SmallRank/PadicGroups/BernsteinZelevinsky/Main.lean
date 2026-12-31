import Functoriality.SmallRank.PadicGroups.BernsteinZelevinsky.UnlinkedSegments
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped TensorProduct Pointwise NNReal
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalHarmonicAnalysis.BernsteinZelevinskyTheory
open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo mem_parabolicInducedSpace)
open SymplecticTransfer hiding IndS dualP
open SymplecticTransfer.GeometricLemmaDoubleCoset SymplecticTransfer.G1 AdelicSymplecticBasics WhittakerFunctionals AutomorphicRepresentationsGL.Red LB PiTensorProduct
open AutomorphicRepresentationsGL.Lc hiding rec_iso rec_reidx rec_tw rec_triv emb_sc exists_isCuspidalSupport_sum_of_subquotient std cs_seg cs_uniq cs_sup supp rec_nu
open LocalHarmonicAnalysis.Jac hiding act AA
open SymmetricPowerDeduction.Loc
open WeilDeligneTheory hiding shift
open AutomorphicRepresentationsGL (RecFun rec' WeilGroupTheorems LocalLanglandsGL reidx SCusp IsDual rhoB)
variable {x : Pt} {n : ℕ} {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] {r : RecFun x}
open AutomorphicRepresentationsGL (reindexToFin parabolicProduct)
open AutomorphicRepresentationsGL.Lt (good_fin)
theorem ex_psi (x : Pt) (W : WeilGroupTheorems) : ∃ ψ, GoodPsi x ψ := ⟨psi x, (W.psi.std x).2⟩
theorem seg_par (P : Rc x r) {β : Blocks n} {π : ∀ i, Rp (GLv (β.B i) x.v)} {Δ : Fin β.r → AutomorphicRepresentationsGL.Sg x.v} (s : AutomorphicRepresentationsGL.IsSegmentQuotientFamily β π Δ) :
    ∃ a : Fin β.r → Sg x, (∀ i, (π i).Good ∧ r _ (π i) = {a i}) ∧
      ∀ i, (Δ i).k = (a i).1.2 ∧ r _ (Δ i).σ = {(((a i).1.1, 0), (a i).2)} := by
  choose a t e using fun i => sc_rec P (Δ i)
  have gi := fun i => good_fin (s i).2.1
  exact ⟨fun i => ((a i, (Δ i).k), t i), fun i => ⟨gi i, (P.rx _ (gi i)).symm.trans (seg_rec P (s i) (e i))⟩, fun i => ⟨rfl, e i⟩⟩
end LocalHarmonicAnalysis.BernsteinZelevinskyTheory
namespace LocalHarmonicAnalysis
open BernsteinZelevinskyTheory AutomorphicRepresentationsGL WeilDeligneTheory SymmetricPowerDeduction.Loc
open AutomorphicComparison (Rp GLv ParabolicInducedSpace)
theorem zelevinskySegmentProducts_of_localLanglandsGL (W : WeilGroupTheorems) (H : LocalLanglandsGL) : ZelevinskySegmentProducts := fun x _ _ _ =>
  ⟨fun _ _ h => ex_quo fun i => (h i).1, fun _ h _ => ⟨ex_quo fun i => (h i).1,
    let ⟨_, G⟩ := ex_psi x W; (prod_seg W (rc_of W (Lc.isRec H x)) G h).1⟩⟩
theorem zelevinskyGenericUnlinked_of_localLanglandsGL (W : WeilGroupTheorems) (H : LocalLanglandsGL) : ZelevinskyGenericUnlinked := fun x _ _ _ g G =>
  have P := rc_of W (Lc.isRec H x)
  Red.gen_iff.trans ((show _ ↔ IsGenericRepresentation _ _ from Iff.rfl).trans ((generic_iff_isGenericParameter P g).trans (GP_iff_unlinked W P G)))
theorem z98 (W : WeilGroupTheorems) (H : LocalLanglandsExistsPerField) : SegmentProductWhittakerType := fun x _ β π ψ G s => by
  obtain ⟨r, R⟩ := H x
  have P := rc_of' W R
  choose m σ k s using s
  obtain ⟨a, h, -⟩ := seg_par P (Δ := fun i => ⟨m i, σ i, k i, (s i).1⟩) s
  obtain ⟨-, ⟨l, l0, hl⟩, w⟩ := prod_seg W P G h
  exact ⟨l, l0, hl, fun l' h' => w l l' hl h' l0⟩
end LocalHarmonicAnalysis
