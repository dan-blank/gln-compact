import AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.DiscBasis.SeriesEmbedding
import AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.DiscBasis.AlmostInvariantQuotients

namespace AbsoluteGrothendieck.LeafAlmostInvariantDescent.DiscBasis
open AbsoluteGrothendieck.LeafAlmostInvariantDescent AbsoluteGrothendieck.T0 AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm AbsoluteGrothendieck.LeafAlmostInvariantDescent.LevelZeroModule AbsoluteGrothendieck.LeafAlmostInvariantDescent.M1 MvPowerSeries
noncomputable section

variable {p : ℕ} [Fact p.Prime] {m : ℕ}

section
variable {CC : Type} [NontriviallyNormedField CC] {h R f : ℕ} {L : LeafModule₂ p CC m h R f} {L1 : LeafModule₂ p CC 0 h R f}

theorem nabla_fractionEmbedding (hw : L.w 0 = L1.w 0) (hT : ∀ i j, L.T i j = firstVariableInclusion₂ m (L1.T i j)) (φ : Fin R → LeafSeriesFractionField 0 CC) :
    L.na (fun i => firstVariableFractionInclusion m (φ i)) = fun i => firstVariableFractionInclusion m (L1.na φ i) := by
  funext r
  simp only [LeafModule₂.na, LeafModule₂.LeafThetaConnection, Pi.smul_apply, smul_eq_mul, map_mul, map_inv₀, map_sub, map_sum, emK_s,
    fractionEmbedding_toFraction, hT, fractionEuler_fractionEmbedding L1.w L.w hw]

theorem firstVariableFractionInclusion_mem_coboundaries (hd : ∀ i, L.d i = firstVariableInclusion₂ m (L1.d i)) {φ : Fin R → LeafSeriesFractionField 0 CC} (hφ : φ ∈ L1.W0) :
    (fun i => firstVariableFractionInclusion m (φ i)) ∈ L.W0 := by
  obtain ⟨c, rfl⟩ := (mem_leafCoboundaries_iff L1 φ).1 hφ
  refine (mem_leafCoboundaries_iff L _).2 ⟨firstVariableFractionInclusion m c, funext fun i => ?_⟩
  simp only [LeafModule₂.dK, Pi.smul_apply, smul_eq_mul, map_mul, fractionEmbedding_toFraction, hd]

theorem firstVariableFractionInclusion_mem_cocycles (hρ : ∀ k i, L.ρ k i = firstVariableInclusion₂ m (L1.ρ k i)) {φ : Fin R → LeafSeriesFractionField 0 CC} (hφ : φ ∈ L1.W1) :
    (fun i => firstVariableFractionInclusion m (φ i)) ∈ L.W1 := by
  refine (mem_W1 L _).2 fun k => ?_
  have h1 := congrArg (firstVariableFractionInclusion m) ((mem_W1 L1 φ).1 hφ k)
  simpa only [map_sum, map_mul, map_zero, fractionEmbedding_toFraction, hρ] using h1

theorem linearIndependent_sub_smul_of_cons {K V : Type} [Field K] [AddCommGroup V] [Module K V] {n : ℕ} (d : V) (x : Fin n → V) (c : Fin n → K)
    (hx : LinearIndependent K (Fin.cons d x : Fin (n + 1) → V)) : LinearIndependent K fun k => x k - c k • d := by
  rw [Fintype.linearIndependent_iff] at hx ⊢
  intro g hg k
  refine hx (Fin.cons (-∑ k, g k * c k) g) ?_ k.succ
  rw [Fin.sum_univ_succ, ← hg]
  simp only [Fin.cons_zero, Fin.cons_succ, smul_sub, Finset.sum_sub_distrib, neg_smul, Finset.sum_smul, mul_smul]
  abel
end

variable (Z : LeafData₂ p m)

theorem levelExponent_map_add : ∀ i a b, lev Z.j Z.β i (a + b) = lev Z.j Z.β i a + lev Z.j Z.β i b :=
  beta_add_of_lin _ fun i => ((lev_lin Z).2 i).2

end
end AbsoluteGrothendieck.LeafAlmostInvariantDescent.DiscBasis
