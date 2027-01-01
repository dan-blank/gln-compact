import Mathlib
import Functoriality.SmallRank.RealGroups.LanglandsClassification.MeasureLemmas
import Functoriality.SmallRank.RealGroups.LanglandsClassification.SmoothIwasawa
import Functoriality.SmallRank.RealGroups.LanglandsClassification.StandardModuleCoefficients
import Functoriality.SmallRank.LFunctions.RankinSelberg.Defs
import Functoriality.SmallRank.LFunctions.RankinSelberg.EqualRankStatements
import Functoriality.SmallRank.LFunctions.RankinSelberg.Seminorms
import Functoriality.SmallRank.LFunctions.RankinSelbergUnfolding.InverseTranspose
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped ComplexConjugate InnerProductSpace Classical
noncomputable section
namespace RankinSelbergTheory.RankinSelbergArchimedeanGL2
open SymplecticTransfer LocalHarmonicAnalysis LocalHarmonicAnalysis.NumberFieldFlath LocalHarmonicAnalysis.GlobalFlathSymplectic AutomorphicRepresentationsGL RankinSelbergTheory.WhittakerModels
open AutomorphicRepresentationsGL.Loc (arch_core maps_comp isCompact_adelicMaximalCompact₄)
open LocalHarmonicAnalysis.Lr (MaximalCompactGL hm)
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {π : Cusp K (Fin n)}
variable {𝕜 : Type} [RCLike 𝕜] {j0 : GL (Fin n) 𝕜 →* ArchimedeanGL₃ K n} {p : ArchimedeanGL₃ K n →* GL (Fin n) 𝕜}
theorem exists_arch_unitary_hom_ne_bot_and_maps (P : InfinitePlaceEmbedding₂ j0 p) (D : Dat π) (h : D.s.re = 0) {M : Submodule ℂ (GL (Fin n) 𝕜 → ℂ)} (gk : IsGK M)
    (m : Maps ((MonoidHom.inl _ _).comp j0) M π.1) :
    ∃ (A : URep (GL (Fin n) 𝕜)) (a : A.E), a ≠ 0 ∧ BoundedIntertwiners A (ur (tE D h)) ((MonoidHom.inl _ _).comp j0) ≠ ⊥ ∧
      Maps (MonoidHom.id _) M (LinearMap.range (cf A 1 a)) := by
  obtain ⟨e, he⟩ := P.he
  obtain ⟨A, χ, a, hA, e1, hχ, a0, hs⟩ := UnitaryTraceComparison.Arc.arch' D tp j0 p P.cj P.cp P.pj P.cm P.k1 P.k2 he
  have cj : Continuous ((MonoidHom.inl _ (GF K n)).comp j0) := (Continuous.prodMk_left 1).comp P.cj
  obtain rfl : χ = ((cS D.s h).comp _ cj).c := funext e1
  refine ⟨twU A ((cS D.s h).comp _ cj), a, a0, hom_tw cj (cS D.s h) hA, ?_⟩
  rw [range_cf_twU _ _ hχ.K]
  obtain ⟨φ, h1, h0⟩ := D.ex tp
  refine (arch_core heckeAbs AutomorphicRepresentationsGL.inv π _ cj (StandardMaximalCompactAdelic K n ⊓ (p.comp (MonoidHom.fst (ArchimedeanGL₃ K n) (GF K n))).ker) (isCompact_adelicMaximalCompact₄.isClosed.inter
    (isClosed_singleton.preimage (P.cp.comp continuous_fst))) inf_le_left (fun g k hk => Prod.ext (P.cm g k.1 hk.2) (by simp))
    (fun k hk => ⟨p k.1, P.k2 _ (mem_KA'.1 hk).1, (StandardMaximalCompactAdelic K n).mul_mem hk ((StandardMaximalCompactAdelic K n).inv_mem (mem_KA'.2 ⟨P.k1 _ (P.k2 _ (mem_KA'.1 hk).1),
      one_mem _⟩)), by simp [P.pj]⟩) ⟨φ.1, h1, fun e => h0 (Subtype.ext e)⟩ (irrGK_range_coefficient A hχ a0) hs gk).1 m
end RankinSelbergTheory.RankinSelbergArchimedeanGL2
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped ComplexConjugate Classical Matrix.Norms.Operator
noncomputable section
namespace RankinSelbergTheory.RankinSelbergArchimedeanGL2
open SymplecticTransfer LocalHarmonicAnalysis LocalHarmonicAnalysis.NumberFieldFlath AutomorphicRepresentationsGL RankinSelbergTheory.A1 RankinSelbergTheory.S1
open LocalHarmonicAnalysis.Lr (MaximalCompactGL hm)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (IsNondegenerateAdeleCharacter)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem fac_op {b : Bool} {π : Cusp K (Fin n)} (hu : π.Unitary) {w : ArchimedeanGL₃ K n → ℂ} {T : Op K n} (h : Fac b π w)
    (g : GoodOp T) : Fac b π (T w) := fun W a => by
  obtain ⟨φ, m, s, e⟩ := h W a
  refine ⟨lift T φ, g.mem π hu φ m s, g.sc φ s, ?_⟩
  rw [g.wk _ _ _ (RankinSelbergTheory.WhittakerModels.additiveCharacter_property b) s, e]
  funext x
  simp only [lift, pW]
  have : (fun y => w y * ∏ᶠ v, W v (Loc.cp v x.2)) = (∏ᶠ v, W v (Loc.cp v x.2)) • w := by
    funext y; simp [mul_comm]
  rw [this, g.hom]; simp [mul_comm]
end RankinSelbergTheory.RankinSelbergArchimedeanGL2
end
end
