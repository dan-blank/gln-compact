module

public import AbcConjecture.Foundations.Heights.Variables.MostPrimes
public import AbcConjecture.Foundations.Heights.ShearDivision.Residues

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators ENNReal

namespace AbcFoundations.Heights.PairSizes
open JetTheory (nm coord)

theorem unif_coords {π : Type} [Fintype π] [DecidableEq π] (q : π → ℕ) [∀ p, NeZero (q p)] (hq : ∀ p, 2 ≤ q p)
    (idx : π ↪ ℕ) : Unif fun ω p => coord (q p) (idx p) ω := by
  have h₁ : ∀ p, Unif (coord (q p) (idx p)) := fun p =>
    (JetTheory.unif_pi_iff.1 (JetTheory.unif_coord (hq p) (σ := Unit) ⟨fun _ => idx p, fun _ _ _ => rfl⟩)).1 ()
  refine JetTheory.unif_pi_iff.2 ⟨h₁, fun p => (h₁ p).1, fun c => ?_⟩
  have hinj : Function.Injective fun p => nm (q p) (idx p) := fun p p' h => idx.injective (congrArg Prod.snd h)
  have hind : iIndepFun (fun (n : Name) (ω : NameSampleSpace) => ω n) UniformNameMeasure :=
    iIndepFun_infinitePi (X := fun _ x => x) fun _ => measurable_id
  have h := (hind.precomp hinj).measure_inter_preimage_eq_mul Finset.univ
    (sets := fun p => {a | ((a : ℕ) : ZMod (q p)) = c p}) fun _ _ => MeasurableSet.of_discrete
  simp only [pr, measureReal_def, ← ENNReal.toReal_prod]
  refine congrArg ENNReal.toReal (Eq.trans (congrArg UniformNameMeasure ?_) h)
  ext ω
  simp [coord]

variable {κ σ ι : Type} [Fintype κ] [Fintype σ] [DecidableEq ι] (blk : σ → ι) (c : κ → ι) {Q : κ → ℕ}

end AbcFoundations.Heights.PairSizes
