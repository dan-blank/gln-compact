import Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.IntermediateStatements
import Functoriality.SmallRank.EllipticCurves.TateModule.ReductionDefs
import Functoriality.SmallRank.NumberFields.Towers.CMFields
import Functoriality.SmallRank.ClassFieldTheory.AlgebraicCharacters.HodgeTateCharacters
import Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.FrobeniusFixedPoints
import Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.DoubleCosetCount
import Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.GoodModelTransport
import Functoriality.SmallRank.PadicGroups.TransportOfStructure.WhittakerModels
import Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.NormCharacters
import Functoriality.SmallRank.ClassFieldTheory.ArtinMap.TraceNormFormulas
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement IsLocalRing NumberField Polynomial Filter
open AutomorphicRepresentationsGL (Cusp Hecke UC)
open PolarisedDeformation (pt Sph)
open AutomorphicTensorProduct (Isob CF cf satI WBC IsWeakAutomorphicInduction twI)
open CMBaseChange (IsTemperedAlmostEverywhere₃)
noncomputable section
namespace TotallyRealModularity
def tw {R : Type} [CommRing R] (A B δ : R) : WeierstrassCurve R := ⟨0, 0, 0, A * δ ^ 2, B * δ ^ 3⟩
def GoodModelsStableSplitExtension : Prop := ∀ (k K : Fld) [NumberField k] [NumberField K] (h : k ≤ K) (W : WeierstrassCurve k) P hP b,
  loc k P ≤ Gal K → q (pl k P hP) = q (pl K P hP) ∧
    (GoodM W (pl k P hP) b ↔ GoodM (W.map (AutomorphicRepresentationsGL.incl h)) (pl K P hP) b)
def QuadraticTwistAlmostAllPlaces : Prop := ∀ (K : Fld) [NumberField K], (∀ (W : WeierstrassCurve K) (C : WeierstrassCurve.VariableChange K) v b,
    GoodM (C • W) v b ↔ GoodM W v b) ∧
  ∀ (A B δ : K) (y : Qb), δ ≠ 0 → (tw A B 1).Δ ≠ 0 → y ^ 2 = δ → ∃ S : Finset ℕ, ∀ P hP, Off S P → ∀ φ, IsFrob K P φ →
    ∀ b, GoodM (tw A B 1) (pl K P hP) b → GoodM (tw A B δ) (pl K P hP) (if φ y = y then b else -b)
def ExS : Prop := ∀ (k K : Fld) [NumberField k] [NumberField K] (h : k ≤ K) (A : Isob k) (A' : Isob K), TotallyRealFunctoriality.IsTotallyRealOrCM₂ k → TotallyRealFunctoriality.IsTotallyRealOrCM₂ K →
  AutomorphicTensorProduct.Unit A → AutomorphicTensorProduct.Unit A' → WBC h A A' → ∀ P hP, loc k P ≤ Gal K → AutomorphicTensorProduct.SphI A' (pt K P hP).v →
    AutomorphicTensorProduct.SphI A (pt k P hP).v ∧ sI A P hP = sI A' P hP
end TotallyRealModularity
end
end
section
open WeierstrassCurve EllipticTateModule NumberField IsDedekindDomain IsLocalRing Polynomial
open scoped Classical
noncomputable section
namespace TotallyRealModularity.FrobeniusFixedPoints₃
variable {K : Type} [Field K] [NumberField K] (w : Pl K)

def rho : 𝓞 K →+* ResidueField (w.adicCompletionIntegers K) := (residue _).comp (algebraMap _ _)

end TotallyRealModularity.FrobeniusFixedPoints₃
end
end
section
open WeierstrassCurve IsLocalRing NumberField IsDedekindDomain
open CharactersWithLocalConditions AutomorphyLiftingStatement
noncomputable section
namespace TotallyRealModularity.SplitPlaceGoodReduction

variable {k F : Type} [Field k] [NumberField k] [Field F] [NumberField F]

def completionIntegersEquiv {u : Pl k} {v : Pl F} (c : u.adicCompletion k ≃+* v.adicCompletion F)
    (hv : ∀ x, Valued.v (c x) = Valued.v x) : u.adicCompletionIntegers k ≃+* v.adicCompletionIntegers F :=
  have m : ∀ x, x ∈ u.adicCompletionIntegers k ↔ c x ∈ v.adicCompletionIntegers F := fun x => by
    rw [HeightOneSpectrum.mem_adicCompletionIntegers, HeightOneSpectrum.mem_adicCompletionIntegers, hv]
  { toFun := fun x => ⟨c x.1, (m _).1 x.2⟩
    invFun := fun y => ⟨c.symm y.1, (m _).2 (by simp [y.2])⟩
    left_inv := fun x => Subtype.ext (by simp)
    right_inv := fun y => Subtype.ext (by simp)
    map_mul' := fun x y => Subtype.ext (by simp)
    map_add' := fun x y => Subtype.ext (by simp) }

theorem q_eq {u : Pl k} {v : Pl F} (c : u.adicCompletion k ≃+* v.adicCompletion F)
    (hv : ∀ x, Valued.v (c x) = Valued.v x) : q u = q v := by
  have := Nat.card_congr (ResidueField.mapEquiv (completionIntegersEquiv c hv)).toEquiv
  rwa [AutomorphyLiftingStatement.card_res, AutomorphyLiftingStatement.card_res] at this

theorem good {u : Pl k} {v : Pl F} (c : u.adicCompletion k ≃+* v.adicCompletion F)
    (hv : ∀ x, Valued.v (c x) = Valued.v x) (W : WeierstrassCurve k) (W' : WeierstrassCurve F)
    (hW : (W.baseChange (u.adicCompletion k)).map (c : _ →+* _) = W'.baseChange (v.adicCompletion F))
    (b : ℤ) (hb : GoodM W u b) : GoodM W' v b := by
  obtain ⟨V, C, hV, hC, rfl⟩ := hb
  let φ := completionIntegersEquiv c hv
  let d : u.adicCompletion k →+* v.adicCompletion F := (c : _ ≃+* _)
  have e2 : (V.map φ.toRingHom).baseChange (v.adicCompletion F) =
      (V.baseChange (u.adicCompletion k)).map d := by
    simp only [baseChange, map_map]
    rfl
  refine ⟨V.map φ.toRingHom, C.map d, ?_, ?_, ?_⟩
  · rw [map_Δ]; exact hV.map _
  · rw [← hW, map_variableChange, hC, e2]
  · let r := ResidueField.mapEquiv φ
    have e3 : (V.map φ.toRingHom).map (residue (v.adicCompletionIntegers F)) =
        (V.map (residue (u.adicCompletionIntegers k))).map r.toRingHom := by
      simp only [map_map]
      rfl
    rw [e3, ← q_eq c hv]
    exact congrArg (fun n : ℕ => (q u : ℤ) + 1 - n) (Nat.card_congr (GoodModelTransport.ptEquiv r _))

theorem exists_completion_equiv_of_split {k K : Fld} [NumberField k] [NumberField K] (h : k ≤ K) {P : Ideal Zb} (hP : P.IsMaximal)
    (s : loc k P ≤ Gal K) :
    ∃ e : (pl k P hP).adicCompletion k ≃+* (pl K P hP).adicCompletion K, BaseChangeAndInduction.IsSplitCompletionIso (AutomorphicRepresentationsGL.incl h) (pl k P hP) (pl K P hP) e := by
  have l : (PolarisedDeformation.pt k P hP).IsLocalExtension (PolarisedDeformation.pt K P hP) := ⟨h, rfl⟩
  obtain ⟨f, hf, -⟩ := WeilDeligneTheory.F.ext _ _ l
  have d := (WeilDeligneTheory.locDeg l hf).trans (Subgroup.relIndex_eq_one.2 fun g hg => ⟨hg.1, s hg⟩)
  exact ⟨RingEquiv.ofBijective f ⟨f.injective, AutomorphicTensorProduct.surj_of_finrank_one f d⟩, (WeilDeligneTheory.F.isExt_iff h).1 hf⟩

end TotallyRealModularity.SplitPlaceGoodReduction
namespace TotallyRealModularity
theorem gSpl : GoodModelsStableSplitExtension := fun k K _ _ h W P hP b s => by
  obtain ⟨e, he⟩ := SplitPlaceGoodReduction.exists_completion_equiv_of_split h hP s
  have hv : ∀ x : (pl k P hP).adicCompletion k, Valued.v (e x) = Valued.v x := BaseChangeAndInduction.valuation_isSplitCompletionIso he
  have hv' : ∀ x, Valued.v (e.symm x) = Valued.v x := fun x => by
    have := hv (e.symm x)
    rw [RingEquiv.apply_symm_apply] at this
    exact this.symm
  have hW : (W.baseChange ((pl k P hP).adicCompletion k)).map (e : _ →+* _) =
      (W.map (AutomorphicRepresentationsGL.incl h)).baseChange ((pl K P hP).adicCompletion K) := by
    simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_map]
    congr 1
    exact RingHom.ext he.2
  refine ⟨SplitPlaceGoodReduction.q_eq e hv, SplitPlaceGoodReduction.good e hv _ _ hW b, SplitPlaceGoodReduction.good e.symm hv' _ _ ?_ b⟩
  rw [← hW, WeierstrassCurve.map_map]
  simp
end TotallyRealModularity
end
end
