import ArtinConjecture.SolubleLayers.TwistPolynomials.CanonicalMatrices.AbelianLayers.Characters
import ArtinConjecture.SolubleLayers.TwistPolynomials.FieldsChebotarev
import ArtinConjecture.SolubleLayers.FittingIdeals.Points.GrunwaldWang
import ArtinConjecture.SolubleLayers.FittingIdeals.Tower.AnticyclotomicLayers
namespace ArtinSoluble.G.Can.Exp
open R
variable {p : ℕ} [hp : Fact p.Prime] {D : Setting p}

theorem exists_probes_card_ge_splits_union {M : D.Layer} (ab : M.Abelian) (P : Finset D.Probe) (n : ℕ) :
    ∃ Q₀, M.Splits Q₀ ∧ n ≤ Q₀.card ∧ ∀ L Q, M ≤ L → Q ⊆ P → L.Splits Q → L.Splits (Q ∪ Q₀) := by
  obtain ⟨z, inj, hz⟩ := Fld.exists_family (fun q : D.Probe => q.w) (P := fun q => q.w.Split D.K M.U) (fun F hF => by
    obtain ⟨q, h1, h2, h3, -⟩ := Fld.exists_new_probe_cl_eq_one (D := D) (L := M.U) ⟨fun _ h => D.setting_le_conjugationFixedField (M.le_K h), M.conj_mem⟩ M.le_K M.N_le
      ((ab.exists_rot (-1)).imp fun _ h => ⟨h.1, M.le_Kω h.1, h.2.1⟩) hF
    exact ⟨q, h1, q.isDeep.isFrob.D_le M.U.isClosed (inf_le_left.trans h2) h3⟩) (PlaceDescent.bdd_range fun q : P => q.1.w) (Fin n)
  have key : ∀ L Q, M ≤ L → Q ⊆ P → L.Splits Q → L.Splits (Q ∪ Finset.univ.image z) := fun L Q le hP hQ => by
    constructor <;> simp only [Finset.mem_union, Finset.mem_image]
    · rintro q (hq | ⟨i, -, rfl⟩) q' (hq' | ⟨j, -, rfl⟩) h
      exacts [hQ.distinct q hq q' hq' h, ((hz j).1 _ ⟨⟨q, hP hq⟩, rfl⟩ (PlaceDescent.pchar h).symm).elim,
        ((hz i).1 _ ⟨⟨q', hP hq'⟩, rfl⟩ (PlaceDescent.pchar h)).elim, congrArg z (inj _ _ (PlaceDescent.pchar h).symm)]
    · rintro q (hq | ⟨i, -, rfl⟩)
      exacts [hQ.split q hq, fun g hg => le ((hz i).2 hg)]
  exact ⟨_, by simpa using key M ∅ le_rfl (by simp) ⟨by simp, by simp⟩,
    by rw [Finset.card_image_of_injective _ fun i j e => inj i j (by rw [e])]; simp, key⟩

end ArtinSoluble.G.Can.Exp
