import AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.LevelDescent.LevelRings


namespace AbsoluteGrothendieck.LeafAlmostInvariantDescent.LevelDescent
open AbsoluteGrothendieck.LeafAlmostInvariantDescent AbsoluteGrothendieck.T0 AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm AbsoluteGrothendieck.LeafAlmostInvariantDescent.LevelZeroModule AbsoluteGrothendieck.LeafAlmostInvariantDescent.M1
noncomputable section

section
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] [CharZero CC]
  {m h R f : ℕ} (L : LeafModule₂ p CC m h R f) {r : Fin (m + 1) → ℝ}
  (hth : ∀ k, ∑ l, L.T l k * L.d l = WeightedEulerOperator L.w (L.d k))
include hth

theorem fractionEuler_dK_eq_sum (k : Fin R) : EulerDerivationFractionField L.w (L.dK k) = ∑ l, ik (L.T l k) * L.dK l := by
  have := congrArg (ik : PS m CC →+* LeafSeriesFractionField m CC) (hth k)
  simp only [map_sum, map_mul] at this
  simp only [LeafModule₂.dK, fractionEuler_toFraction, ← this]

theorem leaf_cross_difference_identity (ψ : Fin R → LeafSeriesFractionField m CC) (i j : Fin R) : L.na ψ i * L.dK j - L.na ψ j * L.dK i =
    (sK m CC)⁻¹ * (EulerDerivationFractionField L.w (ψ i * L.dK j - ψ j * L.dK i) -
      ∑ l, (ik (L.T l j) * (ψ i * L.dK l - ψ l * L.dK i) - ik (L.T l i) * (ψ j * L.dK l - ψ l * L.dK j))) := by
  simp only [LeafModule₂.na, Pi.smul_apply, smul_eq_mul, LeafModule₂.LeafThetaConnection, fractionEuler_sub, fractionEuler_mul, fractionEuler_dK_eq_sum L hth]
  have e : ∑ l, (ik (L.T l j) * (ψ i * L.dK l - ψ l * L.dK i) - ik (L.T l i) * (ψ j * L.dK l - ψ l * L.dK j)) =
      ψ i * ∑ l, ik (L.T l j) * L.dK l - (∑ l, ψ l * ik (L.T l j)) * L.dK i - ψ j * ∑ l, ik (L.T l i) * L.dK l +
        (∑ l, ψ l * ik (L.T l i)) * L.dK j := by
    simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ => by ring
  rw [e]; ring

variable (hr : ∀ i, 0 < r i) (hβ : ∀ i a b, L.β i (a + b) = L.β i a + L.β i b) (hw : L.w 0 = 1)
  (hB : ∃ B, ∀ i a, ‖(L.w i : CC) * L.β i a‖ * r i ≤ B) (hT : ∀ l k, L.T l k ∈ HolomorphicFunctions L.β r)
include hr hβ hw hB hT

theorem exists_bd_nabla {ψ : Fin R → LeafSeriesFractionField m CC} (hψ : ∃ K, L.Bd r ψ K) : ∃ K, L.Bd r (L.na ψ) K := by
  have hr' : ∀ i, 0 ≤ r i := fun i => (hr i).le
  obtain ⟨K, hK⟩ := hψ
  obtain ⟨B, hB⟩ := hB
  replace hK := classNormLe_mono L (hr' 0) hK (le_max_left K 0)
  choose t ht using hT
  have htT : ∀ l k, NLe L.β r (ik (L.T l k)) (∑ x : Fin R × Fin R, |t x.1 x.2|) := fun l k =>
    NLe_mono (hr' 0) (NLe_of_HLe (ht l k)) ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun x : Fin R × Fin R => |t x.1 x.2|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ (l, k))))
  exact ⟨_, fun i j => leaf_cross_difference_identity L hth ψ i j ▸
    NLe_sK_inv_mul (hr 0) (NLe_sub hr' (nle_fractionEuler_max_mul hr' L.w hw hB (le_max_right K 0) (hK i j))
      (NLe_sum hr' _ _ fun l _ => NLe_sub hr' (NLe_mul hr' hβ (htT l j) (hK i l))
        (NLe_mul hr' hβ (htT l i) (hK j l))))⟩

end

variable {p : ℕ} [Fact p.Prime] {m : ℕ} (Z : LeafData₂ p m) (a : Fin m → ℕ∞)

theorem specializedExponent_eq_sum_single : ∀ i x, zb a Z.β i x = ∑ l, Z.G.io (GaussFieldAbelConverse.zc p (x l)) * zb a Z.β i (Pi.single l 1) := fun i x => by
  refine Fin.cases (leafExponent_eq_sum_single Z 0 x) (fun i => ?_) i
  by_cases hi : a i = ⊤
  · simp [zb, hi]
  · simpa [zb, hi] using leafExponent_eq_sum_single Z i.succ x

theorem specializedExponent_add : ∀ i x y, zb a Z.β i (x + y) = zb a Z.β i x + zb a Z.β i y :=
  beta_add_of_lin Z.G.io (specializedExponent_eq_sum_single Z a)

end
end AbsoluteGrothendieck.LeafAlmostInvariantDescent.LevelDescent
