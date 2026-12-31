import Functoriality.SmallRank.GaloisRepresentations.Automorphy.Recognition
import Functoriality.SmallRank.Assembly.GaloisComparison.AdequacyIrreducibility
import Functoriality.SmallRank.AutomorphicForms.PoincareSeries.FiniteIwasawaMinors
section
open NumberField IsDedekindDomain Matrix Filter
open scoped Pointwise Classical
noncomputable section
namespace AutomorphicRepresentationsGL
open CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphyLiftingStatement.World WeilDeligneTheory SymmetricPowerDeduction.Loc
variable {m l : ℕ} [Fact l.Prime] (K : GaloisRepresentationFacts) (P : GalP)
include K P
theorem isGaloisRep_of_polarized (hm : 0 < m) {π : C9 m} (h : (automorphicGaloisModel m).Pol π) (l : ℕ) [Fact l.Prime] (ι) :
    IsGal π.1 l ι (π.1.r l ι) := isGal P hm (.inl (pol_of K h)) l ι
omit P in
theorem conj_gal {F E₀ : Fld} (hF : TR F) (hE : ImaginaryQuadratic E₀) {s : G} (hs : s ∈ Gal F) (g : G) :
    g ∈ Gal (F ⊔ E₀) ↔ s * g * s⁻¹ ∈ Gal (F ⊔ E₀) := by
  obtain ⟨_, _, _, -, -, -, h, -⟩ := K.cmf F E₀ hF hE
  refine ⟨h s hs g, fun h' => ?_⟩
  simpa [mul_assoc] using h s⁻¹ (inv_mem hs) _ h'
end AutomorphicRepresentationsGL
end
end
section
open NumberField IsDedekindDomain Matrix Filter
open scoped Pointwise Classical
noncomputable section
namespace AutomorphicRepresentationsGL
open CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphyLiftingStatement.World WeilDeligneTheory
variable {m l : ℕ} [Fact l.Prime]
theorem proj_stable {k : Type} [Field k] {σ e : Matrix (Fin m) (Fin m) k} {α : k} {N : ℕ} (hN : (N : k) ≠ 0)
    (h1 : σ ^ N = 1) (h2 : e * σ = α • e) (h3 : ∀ v, σ *ᵥ v = α • v → e *ᵥ v = v)
    {V : Submodule k (Fin m → k)} (hV : ∀ v ∈ V, σ *ᵥ v ∈ V) : ∀ v ∈ V, e *ᵥ v ∈ V := by
  intro v hv
  by_cases h0 : e = 0
  · simp [h0]
  have p : ∀ i : ℕ, e * σ ^ i = α ^ i • e := fun i => by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ, ← mul_assoc, ih, smul_mul_assoc, h2, smul_smul, pow_succ]
  have hα : α ^ N = 1 := by
    have := p N
    rw [h1, mul_one] at this
    have h : (α ^ N - 1) • e = 0 := by rw [sub_smul, ← this, one_smul, sub_self]
    exact sub_eq_zero.1 ((smul_eq_zero.1 h).resolve_right h0)
  have N0 : N ≠ 0 := by rintro rfl; simp at hN
  have α0 : α ≠ 0 := by rintro rfl; simp [N0] at hα
  set τ := α⁻¹ • σ with hτ
  have hτN : τ ^ N = 1 := by rw [hτ, _root_.smul_pow, h1, inv_pow, hα, inv_one, one_smul]
  set w := (∑ i ∈ Finset.range N, τ ^ i) *ᵥ v with hw
  have m1 : w ∈ V := by
    rw [hw, Matrix.sum_mulVec]
    refine V.sum_mem fun i _ => ?_
    induction i with
    | zero => simpa
    | succ i ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, hτ, Matrix.smul_mulVec]
      exact V.smul_mem _ (hV _ (ih (by simp at *; omega)))
  have m2 : σ *ᵥ w = α • w := by
    have : τ * ∑ i ∈ Finset.range N, τ ^ i = ∑ i ∈ Finset.range N, τ ^ i := by
      have := mul_geom_sum τ N
      rw [hτN, sub_self, sub_mul, one_mul] at this
      exact sub_eq_zero.1 this
    have h : τ *ᵥ w = w := by rw [hw, Matrix.mulVec_mulVec, this]
    rw [← congrArg (α • ·) h, hτ, Matrix.smul_mulVec, smul_smul, mul_inv_cancel₀ α0, one_smul]
  have m3 : e *ᵥ w = (N : k) • e *ᵥ v := by
    rw [hw, Matrix.mulVec_mulVec, Finset.mul_sum, Finset.sum_congr rfl (g := fun _ => e) fun i _ => by
      rw [hτ, _root_.smul_pow, mul_smul_comm, p, smul_smul, ← mul_pow, inv_mul_cancel₀ α0, one_pow, one_smul]]
    simp [← Nat.cast_smul_eq_nsmul k, Matrix.smul_mulVec]
  have : e *ᵥ v = (N : k)⁻¹ • w := by rw [← h3 w m2, m3, smul_smul, inv_mul_cancel₀ hN, one_smul]
  rw [this]; exact V.smul_mem _ m1
theorem irr_of_adequate {H : Subgroup G} {r : Rep m (kl l)} (hr : IsHom H r) (h : Adequate (r '' H)) :
    Irr H r := fun V hV => by
  by_contra hne
  push Not at hne
  let W₀ : Submodule (kl l) (Matrix (Fin m) (Fin m) (kl l)) :=
    { carrier := {x | (∀ v, x *ᵥ v ∈ V) ∧ ∀ v ∈ V, x *ᵥ v = 0}
      add_mem' := fun a b => ⟨fun v => by rw [Matrix.add_mulVec]; exact V.add_mem (a.1 v) (b.1 v),
        fun v hv => by rw [Matrix.add_mulVec, a.2 v hv, b.2 v hv, add_zero]⟩
      zero_mem' := by simp
      smul_mem' := fun c x a => ⟨fun v => by rw [Matrix.smul_mulVec]; exact V.smul_mem _ (a.1 v),
        fun v hv => by rw [Matrix.smul_mulVec, a.2 v hv, smul_zero]⟩ }
  let St : Submodule (kl l) (Matrix (Fin m) (Fin m) (kl l)) → Prop := fun W =>
    ∀ g ∈ r '' H, ∀ x ∈ W, g.val * x * g⁻¹.val ∈ W
  have s0 : St W₀ := by
    rintro _ ⟨g, hg, rfl⟩ x hx
    refine ⟨fun v => ?_, fun v hv => ?_⟩
    · rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]; exact hV g hg _ (hx.1 _)
    · rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← hr.inv hg, hx.2 _ (hV _ (inv_mem hg) v hv),
        Matrix.mulVec_zero]
  have n0 : W₀ ≠ ⊥ := by
    obtain ⟨u, hu, u0⟩ := (Submodule.ne_bot_iff V).1 hne.1
    obtain ⟨f, f0, hf⟩ := V.exists_le_ker_of_lt_top hne.2.lt_top
    refine (Submodule.ne_bot_iff _).2 ⟨LinearMap.toMatrix' (f.smulRight u), ⟨fun v => ?_, fun v hv => ?_⟩, ?_⟩
    · rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']; exact V.smul_mem _ hu
    · rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
      simp [show f v = 0 from hf hv]
    · rw [Ne, LinearEquiv.map_eq_zero_iff]
      intro h0
      refine f0 (LinearMap.ext fun v => ?_)
      simpa [u0] using LinearMap.congr_fun h0 v
  obtain ⟨W, hW⟩ := exists_minimal_of_wellFoundedLT (fun W => W ≤ W₀ ∧ W ≠ ⊥ ∧ St W) ⟨W₀, le_rfl, n0, s0⟩
  obtain ⟨_, ⟨g, hg, rfl⟩, ho, α, e, -, -, e2, e3, x, hx, ht⟩ := h.2.2 W hW.1.2.1 hW.1.2.2
    fun V' le st => or_iff_not_imp_left.2 fun n => le.antisymm (hW.2 ⟨le.trans hW.1.1, n, st⟩ le)
  have hc : ((orderOf (r g) : ℕ) : kl l) ≠ 0 := by
    have : CharP (kl l) l := by
      refine (CharP.charP_iff_prime_eq_zero Fact.out).2 ?_
      rw [← map_natCast (IsLocalRing.residue (Ol l)), IsLocalRing.residue_eq_zero_iff,
        ValuationSubring.valuation_lt_one_iff, ← (Valuation.isEquiv_valuation_valuationSubring _).lt_one_iff_lt_one]
      show Valued.v ((l : ℕ) : Ql l) < 1
      rw [PadicAlgCl.valuation_p]
      have := (Fact.out : l.Prime).one_lt
      rw [one_div]; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast this)
    rwa [Ne, CharP.cast_eq_zero_iff (kl l) l]
  have st := proj_stable hc (by rw [← Units.val_pow_eq_pow_val, pow_orderOf_eq_one, Units.val_one])
    e2 e3 (hV g hg)
  have hx0 := hW.1.1 hx
  refine ht (Matrix.isNilpotent_trace_of_isNilpotent (M := e * x) ⟨2, ?_⟩).eq_zero
  refine Matrix.ext_iff_mulVec.2 fun v => ?_
  rw [pow_two, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    hx0.2 _ (st _ (hx0.1 v))]; simp
variable (K : GaloisRepresentationFacts) (P : GalP)
include K P
end AutomorphicRepresentationsGL
end
end
