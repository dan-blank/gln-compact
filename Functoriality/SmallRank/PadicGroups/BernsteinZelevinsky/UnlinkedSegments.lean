import Functoriality.SmallRank.PadicGroups.BernsteinZelevinsky.GenericEmbedding
import Functoriality.SmallRank.AutomorphicForms.GeneralLinearGroups.ZelevinskyTheorems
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
open AutomorphicRepresentationsGL (IsSeg reindexToFin parabolicProduct)
open AutomorphicRepresentationsGL.Lt (SegmentPoints SegmentPrecedes₃ add_mem_segmentPoints_iff segmentPoints_linked_of_precedes of_start prec_iff good_fin)
open AutomorphicRepresentationsGL.CM (good_iso)
variable {m : ℕ} {β : Blocks n} {π π' : ∀ i, Rp (GLv (β.B i) x.v)}
theorem ex_quo {z} (g : ∀ i, (π i).Good) : ∃ ρ, Rp.Good ρ ∧ Quo (ParabolicInducedSpace β π z) ρ := by
  have g' := fun i => good_tw (g i) (z i)
  have := Submodule.nontrivial_iff_ne_bot.2 (ind_ne (z := 0) g')
  obtain ⟨ρ, a, T, b, c, -⟩ := exists_quo g' (I := ⊥) (fun _ _ h => by simp_all) bot_ne_top
  exact ⟨ρ, a, induced_twist_zero_eq π z ▸ quo_of _ b c⟩
theorem irr_fn : AutomorphicRepresentationsGL.IrrFn (ParabolicInducedSpace β π 0) ↔ Irred (BlockInducedRepresentation π) := ⟨fun h => rep_irr _ h.1 h.2, fun i =>
  ⟨Submodule.nontrivial_iff_ne_bot.1 i.1, fun I l hI => (i.2 (I.comap (Submodule.subtype _)) fun g f hf => hI g f.1 hf).imp
    (fun e => eq_bot_iff.2 fun f hf => congrArg Subtype.val (show (⟨f, l hf⟩ : ParabolicInducedSpace β π 0) = 0 from e.le hf))
    fun e => l.antisymm fun f hf => e.ge (Submodule.mem_top (x := ⟨f, hf⟩))⟩⟩
theorem irr_dual (g : ∀ i, (π i).Good) (g' : ∀ i, (π' i).Good) (d : ∀ i, IsDual (π i) (π' i)) (h : Irred (BlockInducedRepresentation π)) : Irred (BlockInducedRepresentation π') := by
  obtain ⟨B, inv, nd, nd'⟩ := ind_pair g g' d
  refine ⟨Submodule.nontrivial_iff_ne_bot.2 (ind_ne g'), fun C hC => ?_⟩
  let A : Submodule ℂ (ParabolicInducedSpace β π 0) := ⨅ c : C, LinearMap.ker (B.flip c.1)
  have mA : ∀ y, y ∈ A ↔ ∀ c ∈ C, B y c = 0 := by simp [A]
  refine ((h.2 A fun k y hy => (mA _).2 fun c hc => by
    rw [← pi_inv' (π := BlockInducedRepresentation π') k c, inv, (mA _).1 hy _ (hC _ c hc)]).imp (fun z => ?_) fun z => ?_).symm
  · exact perf (B := B.flip) LocalHarmonicAnalysis.GelfandKazhdan.small_GL smooth_induced_rep (admissible_IX_of_good g) (fun k y y' => inv k y' y) nd' hC fun y hy => z.le ((mA y).2 hy)
  · exact eq_bot_iff.2 fun c hc => nd' c (LinearMap.ext fun y => (mA y).1 (z.ge trivial) c hc)
variable (W : WeilGroupTheorems) (P : Rc x r)
section
variable {ψ : AddChar x.K Circle} (G : GoodPsi x ψ)
include W P G
def AllEmbeddedGeneric (r : RecFun x) (ψ : AddChar x.K Circle) (l : List (Sg x)) : Prop := ∀ φ, EmbedsInInducedParameters r φ (l.map s1) → IsGenericParameter r ψ φ
theorem AllEmbeddedGeneric.base {A B : List (Sg x)} {c d} (h : AllEmbeddedGeneric r ψ (A ++ c :: d :: B)) : ¬ BernsteinZelevinskyTheory.SegmentPrecedes c d := fun k => by
  have l2 := langlands_embedsInInduced_of_pairwise_not_precedes W P (l := [c, d]) (List.pairwise_pair.2 fun k' => (prec_lt k).not_gt (prec_lt k'))
  obtain ⟨φ, e⟩ := exists_embedsInInduced P (L := A.map s1 ++ ml [c, d] :: B.map s1) (List.forall_mem_append.2 ⟨dims W A,
    List.forall_mem_cons.2 ⟨by rw [(l2.dim P).1]; have := dim_segmentParameter_pos W c; simp only [List.map_cons, List.sum_cons]; omega, dims W B⟩⟩)
  exact (GP_iff_unlinked W P G).1 (e.sq.gp P G (h φ (by simpa using e.ins P l2)) (ml [c, d]) (by simp)) c (by simp) d (by simp) k
theorem AllEmbeddedGeneric.swap {A B : List (Sg x)} {c d} (h1 : ¬ BernsteinZelevinskyTheory.SegmentPrecedes c d) (h2 : ¬ BernsteinZelevinskyTheory.SegmentPrecedes d c) (h : AllEmbeddedGeneric r ψ (A ++ c :: d :: B)) :
    AllEmbeddedGeneric r ψ (A ++ d :: c :: B) := fun φ e => by
  obtain ⟨α, a, b⟩ := EmbedsInInducedParameters.grp P (φ := φ) (A := A.map s1) (B := B.map s1) (M := [d, c].map s1) (by simpa using e) (by simp)
  have u : Unlinked (ml [d, c]) := fun p hp q hq => by
    simp only [Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hp hq
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
    exacts [fun k => (prec_lt k).false, h2, h1, fun k => (prec_lt k).false]
  obtain rfl := a.eq W P G u ((GP_iff_unlinked W P G).2 u)
  have k : EmbedsInInducedParameters r (ml [d, c]) [s1 c, s1 d] := (show ml [c, d] = ml [d, c] from Multiset.cons_swap _ _ 0) ▸
    langlands_embedsInInduced_of_pairwise_not_precedes W P (List.pairwise_pair.2 h2)
  exact h φ (by simpa using b.ins P k)
theorem AllEmbeddedGeneric.far {B : List (Sg x)} {c d} (u : List (Sg x)) : ∀ A, AllEmbeddedGeneric r ψ (A ++ c :: (u ++ d :: B)) →
    AllEmbeddedGeneric r ψ ((A ++ c :: (u ++ d :: B)).map dl1) → ¬ BernsteinZelevinskyTheory.SegmentPrecedes c d ∧ ¬ BernsteinZelevinskyTheory.SegmentPrecedes d c := by
  have b : ∀ {A B c d}, AllEmbeddedGeneric r ψ (A ++ c :: d :: B) → AllEmbeddedGeneric r ψ ((A ++ c :: d :: B).map dl1) → ¬ BernsteinZelevinskyTheory.SegmentPrecedes c d ∧ ¬ BernsteinZelevinskyTheory.SegmentPrecedes d c :=
    fun {A B c d} h h' => ⟨h.base W P G, fun k => AllEmbeddedGeneric.base W P G (A := A.map dl1) (B := B.map dl1) (by simpa using h')
      (segmentPrecedes_of_segmentDual W (by rwa [segmentDual_segmentDual W, segmentDual_segmentDual W]))⟩
  induction u with
  | nil => exact fun _ => b
  | cons e u ih =>
    intro A h h'
    obtain ⟨k1, k2⟩ := b h h'
    refine ih (A ++ [e]) (by simpa using h.swap W P G k1 k2) ?_
    simpa using AllEmbeddedGeneric.swap W P G (A := A.map dl1) (B := (u ++ d :: B).map dl1) (fun k => k2 (segmentPrecedes_of_segmentDual W k)) (fun k => k1 (segmentPrecedes_of_segmentDual W k))
      (by simpa using h')
theorem Dat.ag {l : List (Sg x)} (d : Dat r β π (l.map s1)) (i : Irred (BlockInducedRepresentation π)) : AllEmbeddedGeneric r ψ l := by
  rintro _ e
  obtain ⟨m, ρ, β', π', g, rfl, d', -⟩ := id e
  obtain rfl : m = n := (d'.sum P).symm.trans (d.sum P)
  have gi : (parabolicProduct β π).Good := ⟨smooth_induced_rep, i⟩
  rw [← P.reciprocity_eq_of_iso gi (sq_iso gi g ((sq_iff _).1 (e.any P g d).subquotient_of_embedding))]
  exact (generic_iff_isGenericParameter P gi).1 (d.gn P G (List.forall_mem_map.2 fun c _ => isGenericParameter_segment W P G c))
theorem prod_seg {a : Fin β.r → Sg x} (h : ∀ i, (π i).Good ∧ r _ (π i) = {a i}) :
    (AutomorphicRepresentationsGL.IrrFn (ParabolicInducedSpace β π 0) ↔ Unlinked (l := locOf x) (∑ i, {a i})) ∧ IsGenericRepresentation ψ (BlockInducedRepresentation π) ∧ W1 ψ (BlockInducedRepresentation π) := by
  have d : Dat r β π ((List.ofFn a).map s1) := ⟨fun i => (h i).1, by simp only [(h _).2, List.map_ofFn]; rfl⟩
  refine ⟨?_, d.gn P G (List.forall_mem_map.2 fun c _ => isGenericParameter_segment W P G c), d.w1 W P G⟩
  rw [show ∑ i, ({a i} : Par x) = ml (List.ofFn a) from (AutomorphicComparison.sum_sing a).trans (Fin.univ_val_map a), irr_fn]
  refine ⟨fun i => ?_, fun u => d.irr W P G u ((GP_iff_unlinked W P G).2 u)⟩
  choose π' g' d' using fun i => exists_dual (d.1 i)
  have h1 := d.ag W P G i
  have h2 := Dat.ag W P G (l := (List.ofFn a).map dl1) (π := π') ⟨g', by
    simp only [P.dual _ _ _ (d.1 _) (g' _) (d' _), (h _).2, List.map_ofFn]; rfl⟩ (irr_dual d.1 g' d' i)
  generalize List.ofFn a = l at h1 h2
  have : l.Pairwise fun c d => ¬ BernsteinZelevinskyTheory.SegmentPrecedes c d ∧ ¬ BernsteinZelevinskyTheory.SegmentPrecedes d c := List.pairwise_iff_forall_sublist.2 fun {c d} s => by
    obtain ⟨A, t, rfl, hc, s'⟩ := List.cons_sublist_iff.1 s
    obtain ⟨A, u, rfl⟩ := List.append_of_mem hc
    obtain ⟨w, B, rfl⟩ := List.append_of_mem (List.singleton_sublist.1 s')
    exact AllEmbeddedGeneric.far W P G (u ++ w) A (by simpa using h1) (by simpa using h2)
  exact fun c hc d hd => List.Pairwise.forall_of_forall_of_flip (R := fun c d => ¬ BernsteinZelevinskyTheory.SegmentPrecedes c d)
    (fun c _ k => (prec_lt k).false) (this.imp And.left) (this.imp And.right) hc hd
end
include P
theorem seg_rec {σ : Rp (GLv (Fin m) x.v)} {k} {Δ : Rp (GLv (Fin n) x.v)} {a t} (h : IsSeg σ k Δ)
    (e : r _ σ = {((a, 0), t)}) : r _ Δ = {((a, k), t)} := by
  obtain ⟨s, g, β, π, d, f, q⟩ := h
  obtain ⟨b, -⟩ := β.surj ⟨0, by omega⟩
  rw [P.seg n β π a t Δ b.pos (fun i => by
    obtain ⟨f, hf⟩ := f i; rw [hf]; exact ⟨good_reidx _ s.2.1, (P.rx _ s.2.1).trans e⟩) g q, d]; rfl
theorem sc_rec (Δ : AutomorphicRepresentationsGL.Sg x.v) : ∃ a t, r _ Δ.σ = {((a, 0), t)} :=
  (P.sc _ _ ⟨⟨0, Δ.sc.1⟩⟩ Δ.sc.2.1).1 Δ.sc.2.2
include W
end LocalHarmonicAnalysis.BernsteinZelevinskyTheory
