import AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.FormCompletion.LatticeBasis

namespace AbsoluteGrothendieck.LeafAlmostInvariantDescent.FormCompletion
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.L0 AbsoluteGrothendieck.T0 AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem ex_lin {CC : Type} [Field CC] {h : ℕ} {io : ℂ_[p] →+* CC} {β : (Fin h → ℤ_[p]) → CC}
    (hβ : ∀ a, β a = ∑ i, io (GaussFieldAbelConverse.zc p (a i)) * β (Pi.single i 1)) :
    β 0 = 0 ∧ (∀ a b, β (a + b) = β a + β b) ∧ (∀ a, β (-a) = -β a) ∧
      ∀ (t : ℤ_[p]) a, β (t • a) = io (GaussFieldAbelConverse.zc p t) * β a := by
  refine ⟨by rw [hβ]; simp, fun a b => ?_, fun a => ?_, fun t a => ?_⟩
  · rw [hβ (a + b), hβ a, hβ b, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by simp [add_mul]
  · rw [hβ (-a), hβ a, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ => by simp
  · rw [hβ (t • a), hβ a, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by simp [mul_assoc]

def powerDivisibleExponentsSubmodule {CC : Type} [NontriviallyNormedField CC] {m h : ℕ} {io : ℂ_[p] →+* CC} (j : ℕ)
    (β : Fin (m + 1) → (Fin h → ℤ_[p]) → CC)
    (hβ : ∀ a, β 0 a = ∑ i, io (GaussFieldAbelConverse.zc p (a i)) * β 0 (Pi.single i 1)) : Submodule ℤ_[p] (Fin h → ℤ_[p]) where
  carrier := PowerDivisibleExponents j β
  add_mem' := by
    rintro a b ⟨a', ha⟩ ⟨b', hb⟩
    exact ⟨a' + b', by rw [(ex_lin hβ).2.1, (ex_lin hβ).2.1, ha, hb, mul_add]⟩
  zero_mem' := ⟨0, by rw [(ex_lin hβ).1, mul_zero]⟩
  smul_mem' := by
    rintro t a ⟨a', ha⟩
    exact ⟨t • a', by rw [(ex_lin hβ).2.2.2, (ex_lin hβ).2.2.2, ha, mul_left_comm]⟩

theorem exponent_zero_prime_pow_smul {CC : Type} [NontriviallyNormedField CC] {m h : ℕ} {io : ℂ_[p] →+* CC} (j : ℕ)
    (β : Fin (m + 1) → (Fin h → ℤ_[p]) → CC)
    (hβ : ∀ a, β 0 a = ∑ i, io (GaussFieldAbelConverse.zc p (a i)) * β 0 (Pi.single i 1)) (a : Fin h → ℤ_[p]) :
    β 0 ((p : ℤ_[p]) ^ j • a) = (p : CC) ^ j * β 0 a := by
  rw [(ex_lin hβ).2.2.2]
  simp

theorem ex_common {h : ℕ} (act : OpenInertiaAction p h) {ι : Type} [Finite ι] (u : ι → Fin h → ℂ_[p]) (w : ι → ℤ)
    (hu : ∀ i, WtF p act (w i) (u i)) :
    ∃ H : Subgroup (padicInertiaSubgroup p), IsOpen (H : Set (padicInertiaSubgroup p)) ∧ H ≤ act.G ∧ ∀ i, ex_Wt act H (w i) (u i) := by
  choose H h1 h2 h3 using hu
  refine ⟨act.G ⊓ ⨅ i, H i, ?_, inf_le_left, fun i σ hσ => h3 i σ (Subgroup.mem_iInf.1 hσ.2 i)⟩
  rw [Subgroup.coe_inf, Subgroup.coe_iInf]
  exact act.G_open.inter (isOpen_iInter_of_finite h1)

theorem ex_ker_st {h : ℕ} {act : OpenInertiaAction p h} {H : Subgroup (padicInertiaSubgroup p)} {ι : Type} {u : ι → Fin h → ℂ_[p]}
    {w : ι → ℤ} (hu : ∀ i, ex_Wt act H (w i) (u i)) : ∀ σ ∈ H, ∀ a ∈ formsCommonKernel u, acZ p act σ a ∈ formsCommonKernel u :=
  fun σ hσ a ha i => by
    rw [hu i σ hσ, ha i]
    exact mul_eq_zero_of_right _ (smul_zero (σ : padicAbsGaloisGroup p))

theorem ex_eqv (M : Dat p) {g m : ℕ} (G : GaussField₂ p g) (c : Fin g → Fin M.h → ℂ_[p]) (b : Fin m → Fin M.h → ℂ_[p])
    (w : Fin m → ℤ) (H : Subgroup (padicInertiaSubgroup p)) (hcw : ∀ k, ex_Wt M.act H 1 (c k))
    (hbw : ∀ i, ex_Wt M.act H (w i) (b i)) (Y : Gal G H) (σ : Y.Γ) (i : Fin (m + 1)) (a : Fin M.h → ℤ_[p]) :
    M.bt G c b i (acZ p M.act (Y.res σ) a) =
      Y.ch σ ((Fin.cons 1 w : Fin (m + 1) → ℤ) i) * σ • M.bt G c b i a := by
  refine Fin.cases ?_ (fun i => ?_) i
  · simp only [pointForm_zero, Fin.cons_zero, Finset.smul_sum, Finset.mul_sum, smul_mul', Y.θ_fix, Y.galoisEmbeddingEquivariant, Gal.ch]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hcw k _ (Y.res_mem σ), map_mul, map_zpow₀, mul_left_comm]
  · simp only [pointForm_succ, Fin.cons_succ, Y.galoisEmbeddingEquivariant, Gal.ch]
    rw [hbw i _ (Y.res_mem σ), map_mul, map_zpow₀]

end
end AbsoluteGrothendieck.LeafAlmostInvariantDescent.FormCompletion
