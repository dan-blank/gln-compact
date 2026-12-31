import AbelianVarieties.PadicPeriodBound.JetModuleSystems.SubstitutionMatrices.WeightPreserving

open Filter Topology Matrix Fintype NumberField Metric
open scoped NNReal Kronecker
noncomputable section
namespace JetModuleSystems.S
open AbcFoundations HCone HeightLimitLattices PeriodBoundConeSystems Classical MumfordTateTateForms.AH
open JetTheory (NameSampleSpace Ren coord iv nm FZ)
open MumfordTateTateForms.V (UniversalCover₂)
open MumfordTateTateForms.N (mx)
open PeriodBoundJetGap (Fld)
variable {m n k l : ℕ} {Δ : Fam m n k} {A : Arith} {T : Δ.Tower l} {x : UniversalCover₂ Δ.x}
open MumfordTateTateForms.AW MvPolynomial
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
section
variable {R S σ : Type} [CommRing R] [CommRing S] [Fintype σ] {q w ν : ℕ}
variable [hq : Fact q.Prime]
omit hq in
theorem aff_fil (g : ℕ → Matrix σ σ R) (a : ℕ → σ → R) {d : ℕ → AddSubgroup R} (δ : ℕ) (hd : Fil d)
    (h : ∀ r < w, ∀ y, a r y ∈ d (δ * q ^ r) ∧ ∀ z, g r y z ∈ d (δ * q ^ r)) (e e') : (aff w g a (monomial e 1)).coeff e' ∈ d (δ * Finsupp.weight (wt q w) e) := by
  rw [aff, aeval_monomial, map_one, one_mul]
  exact Fil.mono (isFiltration_coeffFiltrationSubgroup _ hd) _ (wt q w) δ (fun y => add_mem (sum_mem fun z _ => by
    rw [X, C_mul_monomial, mul_one]; exact monomial_mem_coeffFiltrationSubgroup ((h _ y.2.2 _).2 _) _) (monomial_mem_coeffFiltrationSubgroup (h _ y.2.2 _).1 0)) e e'
end
section
variable {R S : Type} [CommRing R] [CommRing S] {J : ℕ} [NeZero J]
theorem scalarBlockMatrix_mul (u u' : R) (g g' : Matrix (Fin n) (Fin n) R) : dm u g * dm u' g' = dm (u * u') (g * g') := by
  ext (_ | a) (_ | a') <;> simp [dm, mul_apply]
theorem Cen.comm {h : BlockAffineMaps n J R} (c : Cen h) (g) : h * frm 1 g = frm 1 g * h := let ⟨b, u, u', e⟩ := c
  Aff.ext (by simp [frm, e, Matrix.add_mul, Matrix.mul_add, ← mul_kronecker_mul, scalarBlockMatrix_mul]) (by simp [frm, b])
end
namespace Cx
variable {c : Cx A T x} {v : Win c.F} {j : ℕ} {R S : Type} [CommRing R] [CommRing S]
theorem tauM_unit {h : BlockAffineMaps n (c.J j) (Wt v j R)} (u : IsUnit h) : IsUnit (tauM v j h) :=
  .of_mul_eq_one (tauM v j ↑u.unit⁻¹) (by rw [← tauM_mul, u.val_inv_mul, tauM_one])
theorem tauM_fil {h : BlockAffineMaps n (c.J j) (Wt v j R)} {d : ℕ → AddSubgroup R} (δ : ℕ) (hd : Fil d)
    (a : ∀ y, (∀ z, FD _ (2 * k) d δ (h.a y z)) ∧ ∀ z, FD _ (2 * k) d δ (h.b y z)) (e e') : tauM v j h e e' ∈ d (δ * c.wt (pw v 1) j) :=
  hd.1 (Nat.mul_le_mul_left _ (e'.wt_le.trans_eq (by simp [wt]))) (tau_fil _ _ d δ hd (fun y z => by
    rw [big, kronecker_apply, one_apply]; split_ifs; exacts [by simpa using (a _).1 _, fun i _ => by simp]) (fun _ => (a _).2 _) _ _)
end Cx

end JetModuleSystems.S
