import Functoriality.SmallRank.LFunctions.Asai.Statement
import Functoriality.SmallRank.LFunctions.EulerProducts.SatakeMultisets
import Functoriality.SmallRank.Adeles.ThetaSums.MirabolicUnfolding
import Functoriality.SmallRank.LFunctions.EulerProducts.BochnerFactorisation
import Functoriality.SmallRank.LFunctions.EulerProducts.ProductHaarMeasure
import Functoriality.SmallRank.AutomorphicForms.BaseChangeGL1.StrongMultiplicityOne
import Functoriality.SmallRank.LFunctions.EulerProducts.AdditiveEulerProduct
import Functoriality.SmallRank.LFunctions.RankinSelbergUnfolding.MinimalVectorTransference
import Functoriality.SmallRank.Analysis.IntegralTransforms.MeasurableEntireFamilies
import Functoriality.SmallRank.LFunctions.MirabolicIntegrals.HolomorphyRightOfOne
import Functoriality.SmallRank.LFunctions.MirabolicIntegrals.KirillovKernel
import Functoriality.SmallRank.LFunctions.MirabolicIntegrals.ConjugationBasic
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ENNReal ComplexOrder
noncomputable section
namespace CyclicBaseChange.A
open AutomorphicRepresentationsGL RankinSelbergTheory CMBaseChange
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Fv)
def DominatedFamilyContinuation : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (μ : Measure (G K n)) DP (μ₁ : Measure (G1 K (Fin n))) D₁
  (Y : Type) [TopologicalSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y] (ν : Measure Y) [SFinite ν]
  (F : Y → G K n → ℂ) (Φ : Y → AdelicRowVector K (Fin n) → ℂ) (z : ℂ) (L : ℕ), 0 < n → μ.IsHaarMeasure → IsRationalFundamentalDomain (n - 1) μ DP → μ₁.IsHaarMeasure →
  SymplecticTransfer.IsSubgroupFundamentalDomain (Γ1 K (Fin n)) D₁ μ₁ → 0 < L → z.re = 0 → (Continuous fun p : Y × G K n => F p.1 p.2) →
  (Continuous fun p : Y × AdelicRowVector K (Fin n) => Φ p.1 p.2) → (∀ y γ g, F y (rationalToAdelicGL₄ K _ γ * g) = F y g) →
  (∀ y (τ : ℝ) g, F y (scA (aI τ) * g) = Complex.exp (z * τ) * F y g) → (∀ y, RapidDecayWithFourier (Φ y) ∧ Φ y 0 = 0) →
  (∀ k : ℕ, ∃ α β : Y → ℝ, Integrable (fun y => β y * α y) ν ∧ ∀ y, (∀ g, ‖F y g‖ ≤ β y * m1 g ^ k) ∧
    Bd L k (α y) (Φ y) ∧ Bd L k (α y) (FT (Φ y))) →
  ∃ I : ℂ → ℂ, Differentiable ℂ I ∧ (∀ s : ℂ, 1 < s.re →
      IntegrableOn (fun g => (∫ y, F y g * Φ y (lr g) ∂ν) * (ad g : ℂ) ^ s) DP μ ∧
      I s = (nd K (Fin n) * (s - 1) + z) * ∫ g in DP, (∫ y, F y g * Φ y (lr g) ∂ν) * (ad g : ℂ) ^ s ∂μ) ∧
    ((∀ y, ∫ g in D₁, F y g.1 ∂μ₁ = 0) → I (1 - z / nd K (Fin n)) = 0)
def Per {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] (E : Emb K L) {n : ℕ} (π : Cusp L (Fin n)) : Prop :=
  ∃ (μ₁ : Measure (G1 K (Fin n))) (D₁ : Set (G1 K (Fin n))), μ₁.IsHaarMeasure ∧ SymplecticTransfer.IsSubgroupFundamentalDomain (Γ1 K (Fin n)) D₁ μ₁ ∧
    ∃ ψ ∈ π.1, RankinSelbergTheory.IsSmoothBoundedCuspidal ψ ∧ ∫ g in D₁, ψ (E.ι g.1) ∂μ₁ ≠ 0
def FlickerIntegralContinuation : Prop := ForAllEmbeddingData fun K L _ _ _ _ _ E => ∀ (n : ℕ) (π : Cusp L (Fin (n + 1))) (z : ℂ), z.re = 0 → Cen π.1 z →
  ∀ (μ : Measure (G K (n + 1))) DN, μ.IsHaarMeasure → IsRationalFundamentalDomain 0 μ DN → ∀ Ω ∈ 𝓝 (1 : ArchimedeanGL₃ L (n + 1)),
  ∃ f, IsKirillovTestFunction Ω f ∧ ∀ W (Φ : ∀ v : Pl K, (Fin (n + 1) → Fv K v) → ℂ), Adm true π W → AdmΦ Φ → ∃ I : ℂ → ℂ,
    Differentiable ℂ I ∧ (∀ s : ℂ, 1 < s.re →
      IntegrableOn (pW (fun h => f (E.κI h) * (adI h : ℂ) ^ s) fun v => E.Fl W (Φ v) s) DN μ →
      I s = (nd K (Fin (n + 1)) * (s - 1) + z) * ∫ g in DN, pW (fun h => f (E.κI h) * (adI h : ℂ) ^ s) (fun v => E.Fl W (Φ v) s) g ∂μ) ∧
    (I (1 - z / nd K (Fin (n + 1))) ≠ 0 → Per E π)
def HkE : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (π : Cusp K (Fin n)) (v : Pl K) α, 0 < n → π.Unitary → HeckeM (π.loc v) α →
  ∀ ψ ∈ π.1, RankinSelbergTheory.IsSmoothBoundedCuspidal ψ → (∀ k ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin n), SymplecticTransfer.rt (finitePlaceEmbeddingGL v k) ψ = ψ) → ∀ ϖ : (Fv K v)ˣ, ‖(ϖ : Fv K v)‖ = (SymplecticTransfer.qv v)⁻¹ → ∀ i ≤ n, ∀ g,
    ∑ᶠ h ∈ MulAction.orbit (SymplecticTransfer.IntegralGLSubgroup v (Fin n)) ((SymplecticTransfer.dg fun a : Fin n => if a.val < i then ϖ else 1 : GLv (Fin n) v) : _ ⧸ SymplecticTransfer.IntegralGLSubgroup v (Fin n)),
      ψ (g * finitePlaceEmbeddingGL v h.out) = (√(SymplecticTransfer.qv v) : ℂ) ^ (i * (n - i)) * (ms α).esymm i * ψ g
def Dist : Prop := ForAllEmbeddingData fun K L _ _ _ _ _ E => ∀ (n : ℕ) (π : Cusp L (Fin n)) (z : ℂ), 0 < n → z.re = 0 → Cen π.1 z → Per E π →
  ∀ᶠ v : Pl K in cofinite, Spl L v → ∀ w ∈ placesOver₃ L v, ∀ w' ∈ placesOver₃ L v, w ≠ w' → ∀ α β, HeckeM (π.loc w) α → HeckeM (π.loc w') β →
    ms β = (ms α).map fun a => (SymplecticTransfer.qv v : ℂ) ^ (-(z / nd K (Fin n))) * a⁻¹
end CyclicBaseChange.A
end
end
section
open Matrix Set
open scoped Classical
noncomputable section
namespace CyclicBaseChange.A.DistinguishedPeriods
open AutomorphicRepresentationsGL RankinSelbergTheory
open LocalHarmonicAnalysis.Sph (es)
section abs
variable {Γ Γ' : Type} [Group Γ] [Group Γ'] {K : Subgroup Γ} {K' : Subgroup Γ'}
theorem out_mem {t : Γ} {h : Γ ⧸ K} (hh : h ∈ MulAction.orbit K ((t : Γ) : Γ ⧸ K)) :
    ∃ a ∈ K, ∃ b ∈ K, h.out = a * t * b := by
  obtain ⟨k, rfl⟩ := hh
  show ∃ a ∈ K, ∃ b ∈ K, (((k.1 * t : Γ) : Γ ⧸ K)).out = a * t * b
  obtain ⟨b, hb⟩ := QuotientGroup.mk_out_eq_mul K (k.1 * t)
  exact ⟨k.1, k.2, b.1, b.2, hb⟩
theorem mem_orb {t : Γ} {a b : Γ} (ha : a ∈ K) (hb : b ∈ K) :
    ((a * t * b : Γ) : Γ ⧸ K) ∈ MulAction.orbit K ((t : Γ) : Γ ⧸ K) := by
  refine ⟨⟨a, ha⟩, ?_⟩
  show ((a * t : Γ) : Γ ⧸ K) = _
  exact QuotientGroup.eq.2 (by simpa [mul_assoc] using hb)
theorem card_congr (φ : Γ ≃ Γ') {t : Γ} {t' : Γ'} (h1 : ∀ x y, x⁻¹ * y ∈ K ↔ (φ x)⁻¹ * φ y ∈ K')
    (h2 : ∀ g, (∃ a ∈ K, ∃ b ∈ K, g = a * t * b) ↔ ∃ a ∈ K', ∃ b ∈ K', φ g = a * t' * b) :
    (MulAction.orbit K ((t : Γ) : Γ ⧸ K)).ncard = (MulAction.orbit K' ((t' : Γ') : Γ' ⧸ K')).ncard := by
  refine Set.ncard_congr (fun x _ => ((φ x.out : Γ') : Γ' ⧸ K')) ?_ ?_ ?_
  · intro x hx
    obtain ⟨a, ha, b, hb, e⟩ := out_mem hx
    obtain ⟨a', ha', b', hb', e'⟩ := (h2 _).1 ⟨a, ha, b, hb, e⟩
    show ((φ x.out : Γ') : Γ' ⧸ K') ∈ _
    rw [e']
    exact mem_orb ha' hb'
  · intro x y hx hy e
    have e2 := (h1 _ _).2 (QuotientGroup.eq.1 e)
    rw [← QuotientGroup.out_eq' x, ← QuotientGroup.out_eq' y]
    exact QuotientGroup.eq.2 e2
  · intro y hy
    obtain ⟨k, rfl⟩ := hy
    obtain ⟨a, ha, b, hb, e⟩ := (h2 (φ.symm (k.1 * t'))).2 ⟨k.1, k.2, 1, one_mem _, by simp⟩
    refine ⟨((φ.symm (k.1 * t') : Γ) : Γ ⧸ K), ?_, ?_⟩
    · rw [e]; exact mem_orb ha hb
    · show _ = ((k.1 * t' : Γ') : Γ' ⧸ K')
      obtain ⟨c, hc⟩ := QuotientGroup.mk_out_eq_mul K (φ.symm (k.1 * t'))
      have m : (φ.symm (k.1 * t'))⁻¹ * (φ.symm (k.1 * t') * c.1) ∈ K := by simp
      have := (h1 _ _).1 m
      show ((φ (QuotientGroup.mk (φ.symm (k.1 * t')) : Γ ⧸ K).out : Γ') : Γ' ⧸ K') = _
      rw [hc]
      refine (QuotientGroup.eq.2 ?_).symm
      simpa using this
theorem orbit_fin [TopologicalSpace Γ] [IsTopologicalGroup Γ] (hc : IsCompact (K : Set Γ)) (ho : IsOpen (K : Set Γ)) (t : Γ) :
    (MulAction.orbit K ((t : Γ) : Γ ⧸ K)).Finite := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hc
  have hs : IsOpen ((MulAction.stabilizer K ((t : Γ) : Γ ⧸ K) : Subgroup K) : Set K) := by
    have e : ((MulAction.stabilizer K ((t : Γ) : Γ ⧸ K) : Subgroup K) : Set K) =
        (fun k : K => t⁻¹ * k.1 * t) ⁻¹' (K : Set Γ) := by
      ext k
      show (((k.1 * t : Γ) : Γ ⧸ K) = _) ↔ _
      rw [QuotientGroup.eq]
      simp only [_root_.mul_inv_rev, Set.mem_preimage, SetLike.mem_coe]
      constructor
      · intro h
        have := inv_mem h
        simpa [mul_assoc] using this
      · intro h
        have := inv_mem h
        simpa [mul_assoc] using this
    rw [e]
    exact ho.preimage (by fun_prop)
  have := Subgroup.quotient_finite_of_isOpen _ hs
  have := Finite.of_equiv _ (MulAction.orbitEquivQuotientStabilizer K ((t : Γ) : Γ ⧸ K)).symm
  exact Set.toFinite _
theorem sum_orbit {t : Γ} (hf : (MulAction.orbit K ((t : Γ) : Γ ⧸ K)).Finite) (f : Γ → ℂ)
    (hl : ∀ a ∈ K, ∀ g, f (a * g) = f g) (hr : ∀ b ∈ K, ∀ g, f (g * b) = f g) :
    ∑ h ∈ hf.toFinset, f h.out = ((MulAction.orbit K ((t : Γ) : Γ ⧸ K)).ncard : ℂ) * f t := by
  rw [Finset.sum_congr rfl (g := fun _ => f t) fun h hh => ?_, Finset.sum_const, nsmul_eq_mul,
    Set.ncard_eq_toFinset_card _ hf]
  obtain ⟨a, ha, b, hb, e⟩ := out_mem (hf.mem_toFinset.1 hh)
  rw [e, hr b hb, hl a ha]
end abs
section sym
variable {n : ℕ}
theorem esymm_card_eq_prod₃ (β : Fin n → ℂ) : es n β = ∏ a, β a := by
  have : Finset.powersetCard n (Finset.univ : Finset (Fin n)) = {Finset.univ} := by
    simpa using Finset.powersetCard_self (Finset.univ : Finset (Fin n))
  simp [es, this]
theorem esymm_mul_inv_mul_esymm_card (β : Fin n → ℂ) (hβ : ∀ a, β a ≠ 0) (Y : ℂ) {i : ℕ} (hi : i ≤ n) :
    es i (fun a => Y * (β a)⁻¹) * es n β = Y ^ i * es (n - i) β := by
  rw [esymm_card_eq_prod₃, es, es, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_nbij' (fun S => Sᶜ) (fun S => Sᶜ) ?_ ?_ (by simp) (by simp) ?_
  · intro S hS
    rw [Finset.mem_powersetCard] at hS ⊢
    refine ⟨Finset.subset_univ _, ?_⟩
    rw [Finset.card_compl, Fintype.card_fin, hS.2]
  · intro S hS
    rw [Finset.mem_powersetCard] at hS ⊢
    refine ⟨Finset.subset_univ _, ?_⟩
    rw [Finset.card_compl, Fintype.card_fin, hS.2]; omega
  · intro S hS
    rw [Finset.mem_powersetCard] at hS
    rw [← Finset.prod_mul_prod_compl S β, Finset.prod_mul_distrib, Finset.prod_const, hS.2, Finset.prod_inv_distrib]
    have : ∏ a ∈ S, β a ≠ 0 := Finset.prod_ne_zero_iff.2 fun a _ => hβ a
    field_simp
theorem multiset_eq_map_inv_of_esymm (α β : Fin n → ℂ) (hβ : ∀ a, β a ≠ 0) {Y : ℂ} (hY : Y ≠ 0)
    (h : ∀ i ≤ n, es i α * es n β = Y ^ i * es (n - i) β) : ms β = (ms α).map fun a => Y * a⁻¹ := by
  have e0 : es n β ≠ 0 := by rw [esymm_card_eq_prod₃]; exact Finset.prod_ne_zero_iff.2 fun a _ => hβ a
  have e1 : ms α = ms fun a => Y * (β a)⁻¹ := RankinSelbergTheory.HeckeEigenvalueBound.multiset_eq_of_esymm_eq₂ fun k hk =>
    mul_right_cancel₀ e0 ((h k hk).trans (esymm_mul_inv_mul_esymm_card β hβ Y hk).symm)
  rw [e1, ms, ms, Multiset.map_map]
  refine Multiset.map_congr rfl fun a _ => ?_
  simp only [Function.comp]
  field_simp [hβ a]
end sym
end CyclicBaseChange.A.DistinguishedPeriods
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ENNReal ComplexOrder
noncomputable section
namespace CyclicBaseChange.BumpFriedbergIntegral
open AutomorphicRepresentationsGL RankinSelbergTheory CMBaseChange
open AutomorphicRepresentationsGL.Loc (cp)
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Fv)
open LocalHarmonicAnalysis.FlathNumberField (jG)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK IsArchimedeanUnitriangular psi GG)
section mat
variable {a b k : ℕ}
def IsInterleaving (σ : Fin a ⊕ Fin b ≃ Fin k) : Prop := (∀ i, (σ (.inl i)).val + 2 * a = k + 2 * i.val + 1) ∧
  ∀ j, (σ (.inr j)).val + 2 * b = k + 2 * j.val
def BlockEmbedding {A : Type} [CommRing A] (σ : Fin a ⊕ Fin b ≃ Fin k) (g : GL (Fin a) A) (g' : GL (Fin b) A) : GL (Fin k) A :=
  ⟨reindex σ σ (fromBlocks g.val 0 0 g'.val), reindex σ σ (fromBlocks g⁻¹.val 0 0 g'⁻¹.val),
    by simp [fromBlocks_multiply], by simp [fromBlocks_multiply]⟩
def ev2 (μ : Fin k → ℤ) : ℤ := ∑ i with Odd i.val, μ i
def lam (α : Fin k → ℂ) (z : ℂ) : ℂ := ∏ i, ∏ j ∈ Finset.Ioi i, (1 - α i * α j * z)
end mat
section defs
variable {K : Type} [Field K] [NumberField K] {a b k n : ℕ}
def AdelicBlockEmbedding (σ : Fin a ⊕ Fin b ≃ Fin k) (g : G K a) (g' : G K b) : G K k := LocalHarmonicAnalysis.FlathNumberField.tG (BlockEmbedding σ (jG g) (jG g'))
def InfiniteBlockEmbedding (σ : Fin a ⊕ Fin b ≃ Fin k) (h : ArchimedeanGL₃ K a) (h' : ArchimedeanGL₃ K b) : ArchimedeanGL₃ K k := (AdelicBlockEmbedding (K := K) σ (h, 1) (h', 1)).1
def IsUnitaryHeckeCharacter₃ (χ : Hecke K) : Prop := ∀ x, ‖(χ.χ x : ℂ)‖ = 1
def cD (χ : Hecke K) (g : G K n) : ℂ := χ.χ (adelicDet g)
def cL (χ : Hecke K) (v : Pl K) (x : (Fv K v)ˣ) : ℂ := χ.χ (localIdeleEmbedding₂ v x)
def lg (g : G K n) : ℝ := Real.log (ad g) / nd K (Fin n)
def Fl (σ : Fin a ⊕ Fin b ≃ Fin k) {v : Pl K} (W : GLv (Fin k) v → ℂ) (Φ : (Fin a → Fv K v) → ℂ) (c : (Fv K v)ˣ → ℂ) (s t : ℂ)
    (p : GLv (Fin a) v × GLv (Fin b) v) : ℂ := W (BlockEmbedding σ p.1 p.2) * Φ (SymplecticTransfer.eA a _ ᵥ* p.1.val) * ((‖p.1.val.det‖ : ℝ) : ℂ) ^ s *
  (c (GeneralLinearGroup.det p.2) * ((‖p.2.val.det‖ : ℝ) : ℂ) ^ t)
def fI (σ : Fin a ⊕ Fin b ≃ Fin k) (f : ArchimedeanGL₃ K k → ℂ) (χ : Hecke K) (s t : ℂ) (p : ArchimedeanGL₃ K a × ArchimedeanGL₃ K b) : ℂ :=
  f (InfiniteBlockEmbedding σ p.1 p.2) * (adI p.1 : ℂ) ^ s * (cD χ ((p.2, 1) : G K b) * (adI p.2 : ℂ) ^ t)
def pairPureTensor (f : ArchimedeanGL₃ K a × ArchimedeanGL₃ K b → ℂ) (F : ∀ v : Pl K, GLv (Fin a) v × GLv (Fin b) v → ℂ) (p : G K a × G K b) : ℂ :=
  f (p.1.1, p.2.1) * ∏ᶠ v, F v (cp v p.1.2, cp v p.2.2)
abbrev localPairMeasure (a b : ℕ) (v : Pl K) : Measure (GLv (Fin a) v × GLv (Fin b) v) := (LocalHarmonicAnalysis.MirabolicRankinSelberg.mN a v).prod (LocalHarmonicAnalysis.MirabolicRankinSelberg.mN b v)
end defs
def AllJ (P : ∀ (K : Type) [Field K] [NumberField K] (a b k : ℕ), (Fin a ⊕ Fin b ≃ Fin k) → Prop) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (a b k : ℕ) (σ : Fin a ⊕ Fin b ≃ Fin k), IsInterleaving σ → P K a b k σ
def InterleavingExists : Prop := (∀ a b, a = b ∨ a = b + 1 → ∃ σ : Fin a ⊕ Fin b ≃ Fin (a + b), IsInterleaving σ) ∧
  ∀ a b k (σ : Fin a ⊕ Fin b ≃ Fin k), IsInterleaving σ → k = a + b ∧ (a = b ∨ a = b + 1)
def CmM : Prop := ∀ (A : Type) [CommRing A] (a b k : ℕ) (σ : Fin a ⊕ Fin b ≃ Fin k), IsInterleaving σ →
  (∀ (g h : GL (Fin a) A) (g' h' : GL (Fin b) A), BlockEmbedding σ (g * h) (g' * h') = BlockEmbedding σ g g' * BlockEmbedding σ h h') ∧
  BlockEmbedding σ (1 : GL (Fin a) A) (1 : GL (Fin b) A) = 1 ∧
  (∀ (g : GL (Fin a) A) (g' : GL (Fin b) A), (BlockEmbedding σ g g').val.det = g.val.det * g'.val.det ∧
    (0 < a → SymplecticTransfer.eA k A ᵥ* (BlockEmbedding σ g g').val = fun r => Sum.elim (SymplecticTransfer.eA a A ᵥ* g.val) 0 (σ.symm r))) ∧
  ∀ (u : GL (Fin a) A) (u' : GL (Fin b) A), SymplecticTransfer.UniT u → SymplecticTransfer.UniT u' → SymplecticTransfer.UniT (BlockEmbedding σ u u') ∧ SymplecticTransfer.supA (BlockEmbedding σ u u').val = 0
def CmG : Prop := AllJ fun K _ _ a b k σ => (Continuous fun p : G K a × G K b => AdelicBlockEmbedding σ p.1 p.2) ∧
  (∀ (g h : G K a) (g' h' : G K b), AdelicBlockEmbedding σ (g * h) (g' * h') = AdelicBlockEmbedding σ g g' * AdelicBlockEmbedding σ h h') ∧ AdelicBlockEmbedding σ (1 : G K a) (1 : G K b) = 1 ∧
  (∀ γ γ', AdelicBlockEmbedding σ (rationalToAdelicGL₄ K (Fin a) γ) (rationalToAdelicGL₄ K (Fin b) γ') = rationalToAdelicGL₄ K _ (BlockEmbedding σ γ γ')) ∧
  (∀ z : IdeleGroup₃ K, AdelicBlockEmbedding σ (scA z : G K a) (scA z : G K b) = scA z) ∧
  (∀ (g : G K a) (g' : G K b), ad (AdelicBlockEmbedding σ g g') = ad g * ad g' ∧ iT (AdelicBlockEmbedding σ g g') = AdelicBlockEmbedding σ (iT g) (iT g') ∧ (AdelicBlockEmbedding σ g g').1 = InfiniteBlockEmbedding σ g.1 g'.1 ∧
    (∀ v, cp v (AdelicBlockEmbedding σ g g').2 = BlockEmbedding σ (cp v g.2) (cp v g'.2)) ∧ (0 < a → lr (AdelicBlockEmbedding σ g g') = fun r => Sum.elim (lr g) 0 (σ.symm r)) ∧
    (0 < a → mv (AdelicBlockEmbedding σ g g') ≤ mv g) ∧ (0 < b → mv (AdelicBlockEmbedding σ g g') ≤ mv g')) ∧
  (∀ N e (x : AdelicRowVector K (Fin a)), wt N e (fun r => Sum.elim x 0 (σ.symm r) : AdelicRowVector K (Fin k)) = wt N e x) ∧
  (∀ (u : ArchimedeanGL₃ K a) (u' : ArchimedeanGL₃ K b), IsArchimedeanUnitriangular u → IsArchimedeanUnitriangular u' → IsArchimedeanUnitriangular (InfiniteBlockEmbedding σ u u') ∧ cb true (InfiniteBlockEmbedding σ u u') = 1) ∧
  ∀ (χ : Hecke K), Continuous (cD χ : G K b → ℂ) ∧ (∀ g h : G K b, cD χ (g * h) = cD χ g * cD χ h) ∧ (∀ γ, cD χ (rationalToAdelicGL₄ K (Fin b) γ) = 1) ∧
    (∀ u : G K b, SymplecticTransfer.UniT (jG u) → cD χ u = 1) ∧ (∀ v, Continuous (cL χ v)) ∧
    (∀ᶠ v in cofinite, ∀ x : (Fv K v)ˣ, ‖(x : Fv K v)‖ = 1 → cL χ v x = 1) ∧
    (∀ g : G K b, cD χ g = cD χ ((g.1, 1) : G K b) * ∏ᶠ v, cL χ v (GeneralLinearGroup.det (cp v g.2))) ∧
    (IsUnitaryHeckeCharacter₃ χ → ∃ z : ℂ, z.re = 0 ∧ ∀ τ : ℝ, (χ.χ (aI τ) : ℂ) = Complex.exp (z * τ))
def CmS : Prop := ∀ (K : Type) [Field K] [NumberField K] (a b k : ℕ) (σ : Fin (a + 1) ⊕ Fin b ≃ Fin (k + 1)) (σ' : Fin b ⊕ Fin a ≃ Fin k),
  IsInterleaving σ → IsInterleaving σ' → (∀ (h : G K a) (h' : G K b), AdelicBlockEmbedding σ (em a.le_succ h) h' = em k.le_succ (AdelicBlockEmbedding σ' h' h)) ∧
    ∀ x : AdelicRowVector K (Fin a), AdelicBlockEmbedding σ (uu x) (1 : G K b) = uu fun r => Sum.elim 0 x (σ'.symm r)
def AveragedFourierExpansion₂ : Prop := ∀ (K : Type) [Field K] [NumberField K] (a b k m : ℕ) (σ : Fin (a + 1) ⊕ Fin b ≃ Fin (k + 1)) (σ' : Fin b ⊕ Fin a ≃ Fin k)
  (l : k < m) (φ : G K m → ℂ) (γ : {ξ : Fin b → K // ξ ≠ 0} → GL (Fin b) K), IsInterleaving σ → IsInterleaving σ' → 0 < b → RankinSelbergTheory.IsSmoothBoundedCuspidal φ →
  (∀ ξ, SymplecticTransfer.eA b K ᵥ* (γ ξ).val = ξ.1) → ∀ (h : G K a) (h' : G K b),
  ∫ u in AdelicVectorFundamentalDomain K (Fin a), PartialWhittakerCoefficient (χK K) (k + 1) φ (em l (AdelicBlockEmbedding σ (uu u * em a.le_succ h) h')) ∂μV K (Fin a) =
    ∑' ξ, PartialWhittakerCoefficient (χK K) k φ (em l.le (AdelicBlockEmbedding σ' (rationalToAdelicGL₄ K _ (γ ξ) * h') h))
def IntZ : Prop := AllJ fun K _ _ a b k σ => ∀ (μ : Measure (GG K a)) (μ' : Measure (GG K b)) D D' m (l : k < m) (φ : G K m → ℂ),
  μ.IsHaarMeasure → μ'.IsHaarMeasure → 0 < a → RankinSelbergTheory.IsSmoothBoundedCuspidal φ → IsNormOneFundamentalDomain (a - 1) μ D → IsNormOneFundamentalDomain b μ' D' →
  Integrable (fun p : GG K a × GG K b => PartialWhittakerCoefficient (χK K) k φ (em l.le (AdelicBlockEmbedding σ p.1.1 p.2.1))) ((μ.restrict D).prod (μ'.restrict D'))
def LittlewoodOddColumnsIdentity : Prop := ∀ (n : ℕ) (α : Fin n → ℂ) (x z : ℂ) (R ρ : ℝ), (∀ i, α i ≠ 0 ∧ ‖α i‖ ≤ R) → x ≠ 0 → z ≠ 0 → 0 < ρ → ρ < 1 →
  R * ‖x‖ ≤ ρ → R ^ 2 * ‖z‖ ≤ ρ ^ 2 →
  HasSum (fun μ : {μ : Fin n → ℤ // Antitone μ ∧ 0 ≤ SymplecticTransfer.lastZ μ} => SymplecticTransfer.schur μ.1 α * (x ^ (∑ i, μ.1 i - 2 * ev2 μ.1) * z ^ ev2 μ.1))
    ((∏ i, (1 - α i * x)) * lam α z)⁻¹ ∧ ∃ S ≤ (1 - ρ)⁻¹ ^ (n * n + n),
    HasSum (fun μ : {μ : Fin n → ℤ // Antitone μ ∧ 0 ≤ SymplecticTransfer.lastZ μ} =>
      ‖SymplecticTransfer.schur μ.1 α‖ * (‖x‖ ^ (∑ i, μ.1 i - 2 * ev2 μ.1) * ‖z‖ ^ ev2 μ.1)) S
def Arch : Prop := AllJ fun K _ _ a b k σ => ∀ (ν : Measure (ArchimedeanGL₃ K a)) (ν' : Measure (ArchimedeanGL₃ K b)) (χ : Hecke K) (s₀ t : ℂ), IsSec ν → IsSec ν' →
  ∃ Ω ∈ 𝓝 (1 : ArchimedeanGL₃ K k), ∀ f, IsKirillovTestFunction Ω f → (∀ s : ℂ, Integrable (fI σ f χ s t) (ν.prod ν')) ∧
    Differentiable ℂ (fun s : ℂ => ∫ p, fI σ f χ s t p ∂ν.prod ν') ∧ ∫ p, fI σ f χ s₀ t p ∂ν.prod ν' ≠ 0
def B1 : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (π : Cusp K (Fin n)) (χ : Hecke K), 2 ≤ n → π.Unitary → IsUnitaryHeckeCharacter₃ χ →
  ∃ (t : ℝ) (S₀ : Finset (Pl K)), ∀ S ⊇ S₀, ∀ α, Sat π S α → ∃ (f : ℂ → ℂ) (x₀ : ℝ), Differentiable ℂ f ∧ ∀ s : ℂ, x₀ < s.re → ∃ e,
    HasProd (fun v : {v // v ∉ S} => (lam (α v) (cL χ v (SymplecticTransfer.unif v.1) * (SymplecticTransfer.qv v.1 : ℂ) ^ (-s)))⁻¹) e ∧
    f s = (if Even n then s - 1 - t * Complex.I else 1) * e
end CyclicBaseChange.BumpFriedbergIntegral
end
end
section
open NumberField MeasureTheory Set Filter
open scoped ENNReal NNReal Classical
noncomputable section
namespace CyclicBaseChange.BumpFriedbergIntegral.BumpFriedbergEulerProduct
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Loc SymplecticTransfer AdelicSymplecticBasics RankinSelbergTheory.IntegralFactorisation
open AutomorphicComparison (GLv)
variable {K : Type} [Field K] [NumberField K] {a b : ℕ} {E : Type} [RCLike E]
abbrev Mx (a b : ℕ) := (Fin a → ℤ) × (Fin b → ℤ)
abbrev LocalPairFunctionFamily (K : Type) [Field K] [NumberField K] (a b : ℕ) (E : Type) := ∀ v : Pl K, GLv (Fin a) v × GLv (Fin b) v → E
def IsSphericalPairOutside (S : Finset (Pl K)) (F : LocalPairFunctionFamily K a b E) : Prop :=
  ∀ v ∉ S, F v 1 = 1 ∧ ∀ x ∈ IntegralGLSubgroup v (Fin a), ∀ y ∈ IntegralGLSubgroup v (Fin b), ∀ p, F v (p * (x, y)) = F v p
variable {S : Finset (Pl K)} {F : LocalPairFunctionFamily K a b E}
theorem IsSphericalPairOutside.one (h : IsSphericalPairOutside S F) {v} (hv : v ∉ S) {x y} (hx : x ∈ IntegralGLSubgroup v (Fin a)) (hy : y ∈ IntegralGLSubgroup v (Fin b)) :
    F v (x, y) = 1 := by
  have := (h v hv).2 x hx y hy 1
  rw [one_mul] at this
  exact this.trans (h v hv).1
abbrev mK (v : Pl K) (a b : ℕ) : Measure (IntegralGLSubgroup v (Fin a) × IntegralGLSubgroup v (Fin b)) :=
  (normalizedHaar (IntegralGLSubgroup v (Fin a)) univ).prod (normalizedHaar (IntegralGLSubgroup v (Fin b)) univ)
abbrev compactPairHaarMeasure (K : Type) [Field K] [NumberField K] (a b : ℕ) : Measure (Kf K (Fin a) × Kf K (Fin b)) :=
  (normalizedHaar (Kf K (Fin a)) univ).prod (normalizedHaar (Kf K (Fin b)) univ)
set_option synthInstance.maxHeartbeats 400000 in
instance (priority := high) pK (v : Pl K) (n : ℕ) : IsProbabilityMeasure (normalizedHaar (IntegralGLSubgroup v (Fin n)) univ) := haarN_univ_prob
set_option synthInstance.maxHeartbeats 400000 in
instance (priority := high) pKf (K : Type) [Field K] [NumberField K] (n : ℕ) : IsProbabilityMeasure (normalizedHaar (Kf K (Fin n)) univ) := haarN_univ_prob
instance (priority := high) fK (v : Pl K) (n : ℕ) : IsFiniteMeasure (normalizedHaar (IntegralGLSubgroup v (Fin n)) univ) :=
  ⟨(pK v n).measure_univ ▸ ENNReal.one_lt_top⟩
instance (priority := high) fKf (K : Type) [Field K] [NumberField K] (n : ℕ) : IsFiniteMeasure (normalizedHaar (Kf K (Fin n)) univ) :=
  ⟨(pKf K n).measure_univ ▸ ENNReal.one_lt_top⟩
set_option synthInstance.maxHeartbeats 400000 in
instance (priority := high) sK (v : Pl K) (n : ℕ) : SFinite (normalizedHaar (IntegralGLSubgroup v (Fin n)) univ) := inferInstance
set_option synthInstance.maxHeartbeats 400000 in
instance (priority := high) sKf (K : Type) [Field K] [NumberField K] (n : ℕ) : SFinite (normalizedHaar (Kf K (Fin n)) univ) := inferInstance
set_option synthInstance.maxHeartbeats 400000 in
instance (priority := high) lK (v : Pl K) (n : ℕ) : IsLocallyFiniteMeasure (normalizedHaar (IntegralGLSubgroup v (Fin n)) univ) := inferInstance
instance pmK (v : Pl K) (a b : ℕ) : IsProbabilityMeasure (mK v a b) := Measure.prod.instIsProbabilityMeasure _ _
instance isProbabilityMeasure_maximal_compact (K : Type) [Field K] [NumberField K] (a b : ℕ) : IsProbabilityMeasure (compactPairHaarMeasure K a b) :=
  Measure.prod.instIsProbabilityMeasure _ _
instance cmK (v : Pl K) (a b : ℕ) : IsFiniteMeasureOnCompacts (mK v a b) := ⟨fun _ _ => measure_lt_top _ _⟩
instance cmKf (K : Type) [Field K] [NumberField K] (a b : ℕ) : IsFiniteMeasureOnCompacts (compactPairHaarMeasure K a b) :=
  ⟨fun _ _ => measure_lt_top _ _⟩
set_option synthInstance.maxHeartbeats 400000 in
instance (priority := high) oK (v : Pl K) (a b : ℕ) : OpensMeasurableSpace (IntegralGLSubgroup v (Fin a) × IntegralGLSubgroup v (Fin b)) := inferInstance
set_option synthInstance.maxHeartbeats 400000 in
instance (priority := high) oKf (K : Type) [Field K] [NumberField K] (a b : ℕ) : OpensMeasurableSpace (Kf K (Fin a) × Kf K (Fin b)) :=
  inferInstance
def pr1 (z : Pl K →₀ Mx a b) : RankinSelbergTheory.Eu.IwasawaCellIndex K a := z.mapRange Prod.fst rfl
def pr2 (z : Pl K →₀ Mx a b) : RankinSelbergTheory.Eu.IwasawaCellIndex K b := z.mapRange Prod.snd rfl
theorem finsuppFst_apply (z : Pl K →₀ Mx a b) (v) : pr1 z v = (z v).1 := rfl
theorem finsuppSnd_apply (z : Pl K →₀ Mx a b) (v) : pr2 z v = (z v).2 := rfl
end CyclicBaseChange.BumpFriedbergIntegral.BumpFriedbergEulerProduct
end
end
section
open NumberField MeasureTheory Set Filter
open scoped ENNReal NNReal Classical
noncomputable section
namespace CyclicBaseChange.BumpFriedbergIntegral.BumpFriedbergEulerProduct
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Loc SymplecticTransfer AdelicSymplecticBasics RankinSelbergTheory.IntegralFactorisation
open AutomorphicComparison (GLv)
set_option synthInstance.maxHeartbeats 400000 in
instance (priority := high) bG {K : Type} [Field K] [NumberField K] (v : Pl K) (a b : ℕ) : BorelSpace (GLv (Fin a) v × GLv (Fin b) v) := by
  have i1 : SecondCountableTopology (GLv (Fin a) v) := SymplecticTransfer.glSecondCountable
  have i2 : SecondCountableTopology (GLv (Fin b) v) := SymplecticTransfer.glSecondCountable
  infer_instance
instance (priority := high) oG {K : Type} [Field K] [NumberField K] (v : Pl K) (a b : ℕ) : OpensMeasurableSpace (GLv (Fin a) v × GLv (Fin b) v) :=
  BorelSpace.opensMeasurable
section gen
variable {X Y A B ι κ : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace A] [MeasurableSpace B] [Countable κ]
theorem sum_form (P : Measure A) (P' : Measure B) [IsFiniteMeasure P] [IsFiniteMeasure P'] (φ : ι → A → X) (φ' : κ → B → Y)
    (hφ : ∀ i, Measurable (φ i)) (hφ' : ∀ j, Measurable (φ' j)) (w : ι → ℝ≥0∞) (w' : κ → ℝ≥0∞) (hw' : ∀ j, w' j ≠ ⊤) :
    (Measure.sum fun i => w i • P.map (φ i)).prod (Measure.sum fun j => w' j • P'.map (φ' j)) =
      Measure.sum fun p : ι × κ => (w p.1 * w' p.2) • (P.prod P').map fun z => (φ p.1 z.1, φ' p.2 z.2) := by
  have : ∀ j, SFinite (w' j • P'.map (φ' j)) := fun j => by
    have : IsFiniteMeasure (w' j • P'.map (φ' j)) := Measure.smul_finite _ (hw' j)
    infer_instance
  rw [Measure.prod_sum]
  refine congrArg Measure.sum (funext fun p => ?_)
  rw [Measure.prod_smul_left, Measure.prod_smul_right, Measure.map_prod_map _ _ (hφ _) (hφ' _), smul_smul]
  rfl
end gen
variable {K : Type} [Field K] [NumberField K] {a b : ℕ}
def eZ : (Pl K →₀ Mx a b) ≃ RankinSelbergTheory.Eu.IwasawaCellIndex K a × RankinSelbergTheory.Eu.IwasawaCellIndex K b where
  toFun z := (pr1 z, pr2 z)
  invFun p := Finsupp.zipWith Prod.mk rfl p.1 p.2
  left_inv z := Finsupp.ext fun v => by simp [finsuppFst_apply, finsuppSnd_apply]
  right_inv p := Prod.ext (Finsupp.ext fun v => by simp [finsuppFst_apply]) (Finsupp.ext fun v => by simp [finsuppSnd_apply])
theorem mN_eq_sum_map_haarN (n : ℕ) (v : Pl K) : LocalHarmonicAnalysis.MirabolicRankinSelberg.mN n v = Measure.sum fun m : Fin n → ℤ =>
    ENNReal.ofReal (δnh v m ^ 2)⁻¹ • (normalizedHaar (IntegralGLSubgroup v (Fin n)) univ).map fun k => tμ n v m * k.1 := by
  rw [LocalHarmonicAnalysis.MirabolicRankinSelberg.mN]
  refine congrArg Measure.sum (funext fun m => ?_)
  ext s hs
  rw [Measure.smul_apply, Measure.smul_apply, ENNReal.smul_def]
  rfl
theorem mNp (v : Pl K) : localPairMeasure a b v = Measure.sum fun m : Mx a b =>
    (ENNReal.ofReal (δnh v m.1 ^ 2)⁻¹ * ENNReal.ofReal (δnh v m.2 ^ 2)⁻¹) • (mK v a b).map
      fun k => (tμ a v m.1 * k.1.1, tμ b v m.2 * k.2.1) := by
  rw [localPairMeasure, mN_eq_sum_map_haarN, mN_eq_sum_map_haarN, sum_form _ _ _ _ (LocalHarmonicAnalysis.MirabolicRankinSelberg.mt) (LocalHarmonicAnalysis.MirabolicRankinSelberg.mt) _ _ fun j => ENNReal.ofReal_ne_top]
theorem mk2 (v : Pl K) (m : Mx a b) : Measurable fun k : IntegralGLSubgroup v (Fin a) × IntegralGLSubgroup v (Fin b) =>
    ((tμ a v m.1 * k.1.1, tμ b v m.2 * k.2.1) : GLv (Fin a) v × GLv (Fin b) v) :=
  ((continuous_const.mul (continuous_subtype_val.comp continuous_fst)).prodMk
    (continuous_const.mul (continuous_subtype_val.comp continuous_snd))).measurable
variable {F : LocalPairFunctionFamily K a b ℂ}
end CyclicBaseChange.BumpFriedbergIntegral.BumpFriedbergEulerProduct
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ENNReal ComplexOrder
noncomputable section
namespace CyclicBaseChange.BumpFriedbergIntegral.BumpFriedbergEmbedding
open LocalHarmonicAnalysis.MirabolicRankinSelberg (emb upperLeftEmbedMatrix emb_val upperLeftEmbedMatrix_apply xk xk_val_eq_xM xM_apply_eq_dite)
variable {a b k : ℕ} {A B : Type} [CommRing A] [CommRing B] (σ : Fin a ⊕ Fin b ≃ Fin k)

def ex {α : Type} (x : Fin a → α) (y : Fin b → α) : Fin k → α := fun r => Sum.elim x y (σ.symm r)
variable {σ}
end CyclicBaseChange.BumpFriedbergIntegral.BumpFriedbergEmbedding
namespace CyclicBaseChange.BumpFriedbergIntegral.BumpFriedbergEmbedding
open LocalHarmonicAnalysis.MirabolicRankinSelberg (emb upperLeftEmbedMatrix emb_val upperLeftEmbedMatrix_apply xk xk_val_eq_xM xM_apply_eq_dite)
section step
variable {a b k : ℕ} {A : Type} [CommRing A] {σ : Fin (a + 1) ⊕ Fin b ≃ Fin (k + 1)} {σ' : Fin b ⊕ Fin a ≃ Fin k}
def io : Fin b ⊕ Fin a → Fin (a + 1) ⊕ Fin b := Sum.elim .inr fun i => .inl i.castSucc
end step
end CyclicBaseChange.BumpFriedbergIntegral.BumpFriedbergEmbedding
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ENNReal ComplexOrder
noncomputable section
namespace CyclicBaseChange.BumpFriedbergIntegral.BumpFriedbergEmbedding
open AutomorphicRepresentationsGL RankinSelbergTheory CMBaseChange
open AutomorphicRepresentationsGL.Loc (cp)
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Fv)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG ideleToAdele eR eC tG jG_tG_eq_self isClosedEmbedding_jG adelicEmbedding_rational_eq_map)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (IsArchimedeanUnitriangular)
variable {K : Type} [Field K] [NumberField K] {a b k : ℕ} (σ : Fin a ⊕ Fin b ≃ Fin k)
theorem mF (g : G K a) : GeneralLinearGroup.map (RingHom.snd (ArchimedeanCompletionProduct K) (FiniteAdeles₄ K)) (jG g) = g.2 := Units.ext (Matrix.ext fun _ _ => rfl)
variable {σ}
end CyclicBaseChange.BumpFriedbergIntegral.BumpFriedbergEmbedding
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ENNReal ComplexOrder
noncomputable section
namespace CyclicBaseChange.BumpFriedbergIntegral.BumpFriedbergInterleaving
open AutomorphicRepresentationsGL RankinSelbergTheory
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Fv)
open SymplecticTransfer (IntegralGLSubgroup tμ qv unif dg diagonalGL_val mem_integralGLSubgroup δnh lastZ eA IsIntegralMatrix₃)
variable {K : Type} [Field K] [NumberField K] {a b k : ℕ} {v : Pl K}
def il (σ : Fin a ⊕ Fin b ≃ Fin k) : (Fin a → ℤ) × (Fin b → ℤ) ≃ (Fin k → ℤ) :=
  (Equiv.sumArrowEquivProdArrow (Fin a) (Fin b) ℤ).symm.trans (σ.arrowCongr (Equiv.refl ℤ))
theorem interleaveWeights_apply (σ : Fin a ⊕ Fin b ≃ Fin k) (m : (Fin a → ℤ) × (Fin b → ℤ)) (r : Fin k) :
    il σ m r = Sum.elim m.1 m.2 (σ.symm r) := rfl
theorem interleaveWeights_inl (σ : Fin a ⊕ Fin b ≃ Fin k) (m) (i : Fin a) : il σ m (σ (.inl i)) = m.1 i := by simp [interleaveWeights_apply]
theorem il_apply_inr (σ : Fin a ⊕ Fin b ≃ Fin k) (m) (j : Fin b) : il σ m (σ (.inr j)) = m.2 j := by simp [interleaveWeights_apply]
theorem sum_eq_sum_inl_add_sum_inr {M : Type} [AddCommMonoid M] (σ : Fin a ⊕ Fin b ≃ Fin k) (g : Fin k → M) :
    ∑ r, g r = ∑ i, g (σ (.inl i)) + ∑ j, g (σ (.inr j)) := by
  rw [← Equiv.sum_comp σ, Fintype.sum_sum_type]
theorem last_interleaveWeights {σ : Fin a ⊕ Fin b ≃ Fin k} (h : IsInterleaving σ) (m) : lastZ (il σ m) = lastZ m.1 := by
  simp only [lastZ, dotProduct]
  rw [sum_eq_sum_inl_add_sum_inr σ]
  simp only [interleaveWeights_inl, il_apply_inr, eA]
  have z : ∀ j : Fin b, (if ((σ (.inr j) : Fin k) : ℕ) + 1 = k then (1 : ℤ) else 0) * m.2 j = 0 := fun j => by
    have := h.2 j
    rw [if_neg (by omega), zero_mul]
  simp only [z, Finset.sum_const_zero, add_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := h.1 i
  congr 1
  by_cases e : i.val + 1 = a
  · rw [if_pos e, if_pos (by omega)]
  · rw [if_neg e, if_neg (by omega)]
theorem blockDiagonal_torus (σ : Fin a ⊕ Fin b ≃ Fin k) (m : (Fin a → ℤ) × (Fin b → ℤ)) :
    BlockEmbedding σ (tμ a v m.1) (tμ b v m.2) = tμ k v (il σ m) := Units.ext <| by
  show reindex σ σ (fromBlocks (tμ a v m.1).val 0 0 (tμ b v m.2).val) = (tμ k v (il σ m)).val
  simp only [tμ, diagonalGL_val, fromBlocks_diagonal, reindex_apply, submatrix_diagonal_equiv]
  congr 1
  funext r
  rw [interleaveWeights_apply]
  simp only [Function.comp]
  cases σ.symm r <;> simp
theorem integral_reindex_fromBlocks (σ : Fin a ⊕ Fin b ≃ Fin k) {M : Matrix (Fin a) (Fin a) (Fv K v)} {M' : Matrix (Fin b) (Fin b) (Fv K v)}
    (h : IsIntegralMatrix₃ v M) (h' : IsIntegralMatrix₃ v M') : IsIntegralMatrix₃ v (reindex σ σ (fromBlocks M 0 0 M')) := fun i j => by
  show ‖fromBlocks M 0 0 M' (σ.symm i) (σ.symm j)‖ ≤ 1
  rcases σ.symm i with x | x <;> rcases σ.symm j with y | y
  · exact h x y
  · simp
  · simp
  · exact h' x y
theorem blockEmbedding_mem_integralGL (σ : Fin a ⊕ Fin b ≃ Fin k) {x : GLv (Fin a) v} {y : GLv (Fin b) v} (hx : x ∈ IntegralGLSubgroup v (Fin a)) (hy : y ∈ IntegralGLSubgroup v (Fin b)) :
    BlockEmbedding σ x y ∈ IntegralGLSubgroup v (Fin k) := by
  obtain ⟨x1, x2⟩ := mem_integralGLSubgroup.1 hx
  obtain ⟨y1, y2⟩ := mem_integralGLSubgroup.1 hy
  exact mem_integralGLSubgroup.2 ⟨integral_reindex_fromBlocks σ x1 y1, integral_reindex_fromBlocks σ x2 y2⟩
end CyclicBaseChange.BumpFriedbergIntegral.BumpFriedbergInterleaving
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ENNReal ComplexOrder
noncomputable section
namespace CyclicBaseChange.BumpFriedbergIntegral.BumpFriedbergInterleaving
open AutomorphicRepresentationsGL RankinSelbergTheory
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Fv)
open SymplecticTransfer (IntegralGLSubgroup tμ qv unif dg mem_integralGLSubgroup δnh lastZ eA integralVectorIndicator schur)
open LocalHarmonicAnalysis.MirabolicRankinSelberg (Xs residueCardNegPow_ne_zero)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (psi)
open CyclicBaseChange.BumpFriedbergIntegral.BumpFriedbergEulerProduct (Mx mNp mk2)
variable {K : Type} [Field K] [NumberField K] {a b k : ℕ} {v : Pl K}
set_option synthInstance.maxHeartbeats 400000 in
theorem integrable_and_integral_localPairMeasure {f : GLv (Fin a) v × GLv (Fin b) v → ℂ} {c : (Fin k → ℤ) → ℂ} {A : ℂ} {S : ℝ}
    (τ : Mx a b ≃ (Fin k → ℤ)) (hc : Continuous f)
    (hf : ∀ m : Mx a b, ∀ x ∈ IntegralGLSubgroup v (Fin a), ∀ y ∈ IntegralGLSubgroup v (Fin b),
      f (tμ a v m.1 * x, tμ b v m.2 * y) = (δnh v m.1 : ℂ) ^ 2 * (δnh v m.2 : ℂ) ^ 2 * c (τ m))
    (h0 : ∀ μ, ¬ (Antitone μ ∧ 0 ≤ lastZ μ) → c μ = 0)
    (hA : HasSum (fun μ : {μ : Fin k → ℤ // Antitone μ ∧ 0 ≤ lastZ μ} => c μ.1) A)
    (hS : HasSum (fun μ : {μ : Fin k → ℤ // Antitone μ ∧ 0 ≤ lastZ μ} => ‖c μ.1‖) S) (hS0 : 0 ≤ S) :
    Integrable f (localPairMeasure a b v) ∧ ∫ p, f p ∂localPairMeasure a b v = A ∧ ∫ p, ‖f p‖ ∂localPairMeasure a b v = S := by
  have a1 := (Subtype.val_injective.hasSum_iff (f := c) fun μ e => h0 μ fun z => e ⟨⟨μ, z⟩, rfl⟩).1 hA
  have s1 := (Subtype.val_injective.hasSum_iff (f := fun μ => ‖c μ‖) fun μ e => by
    simp only [h0 μ fun z => e ⟨⟨μ, z⟩, rfl⟩, norm_zero]).1 hS
  have a2 := (τ.hasSum_iff).2 a1
  have s2 : HasSum (fun m => ‖c (τ m)‖) S := (τ.hasSum_iff).2 s1
  have cell : ∀ (m : Mx a b) (z : IntegralGLSubgroup v (Fin a) × IntegralGLSubgroup v (Fin b)), f (tμ a v m.1 * z.1.1, tμ b v m.2 * z.2.1) =
      (δnh v m.1 : ℂ) ^ 2 * (δnh v m.2 : ℂ) ^ 2 * c (τ m) := fun m z => hf m _ z.1.2 _ z.2.2
  have pos : ∀ m : Mx a b, 0 < δnh v m.1 ∧ 0 < δnh v m.2 := fun m => ⟨LocalHarmonicAnalysis.Sph.δnh_pos _, LocalHarmonicAnalysis.Sph.δnh_pos _⟩
  have l : ∫⁻ p, ‖f p‖ₑ ∂localPairMeasure a b v = ENNReal.ofReal S := by
    rw [mNp, lintegral_sum_measure, ← s2.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) s2.summable]
    refine tsum_congr fun m => ?_
    obtain ⟨p1, p2⟩ := pos m
    rw [lintegral_smul_measure, lintegral_map hc.measurable.enorm (mk2 v m)]
    simp only [cell m]
    rw [lintegral_const, measure_univ, mul_one, smul_eq_mul, ← ofReal_norm, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg p1.le, Real.norm_of_nonneg p2.le]
    field_simp
  have hi : Integrable f (localPairMeasure a b v) := ⟨hc.aestronglyMeasurable, by rw [HasFiniteIntegral, l]; exact ENNReal.ofReal_lt_top⟩
  refine ⟨hi, ?_, ?_⟩
  · have i2 := hi
    rw [mNp] at i2 ⊢
    refine (hasSum_integral_measure i2).unique (Eq.subst (motive := fun g => HasSum g A) (funext fun m => ?_) a2)
    symm
    obtain ⟨p1, p2⟩ := pos m
    rw [integral_smul_measure, integral_map (mk2 v m).aemeasurable hc.aestronglyMeasurable]
    simp only [cell m]
    rw [integral_const, probReal_univ, one_smul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_ofReal (by positivity), Complex.real_smul]
    have e1 : (δnh v m.1 : ℂ) ≠ 0 := by exact_mod_cast p1.ne'
    have e2 : (δnh v m.2 : ℂ) ≠ 0 := by exact_mod_cast p2.ne'
    simp only [Function.comp]
    push_cast
    field_simp
  · rw [integral_norm_eq_lintegral_enorm hc.aestronglyMeasurable, l, ENNReal.toReal_ofReal hS0]
theorem cont_K {f : GLv (Fin a) v × GLv (Fin b) v → ℂ}
    (h : ∀ x ∈ IntegralGLSubgroup v (Fin a), ∀ y ∈ IntegralGLSubgroup v (Fin b), ∀ p, f (p * (x, y)) = f p) : Continuous f :=
  (SymplecticTransfer.smooth_iff_exists_open_subgroup.2 ⟨(IntegralGLSubgroup v (Fin a)).prod (IntegralGLSubgroup v (Fin b)), by rw [Subgroup.coe_prod]; exact SymplecticTransfer.integralGLSubgroup_open.prod SymplecticTransfer.integralGLSubgroup_open,
    fun j hj => funext fun g => h _ hj.1 _ hj.2 g⟩ : SymplecticTransfer.FSmooth f).isLocallyConstant.continuous
section fl
variable {σ : Fin a ⊕ Fin b ≃ Fin k} {W : GLv (Fin k) v → ℂ} {α : Fin k → ℂ} {c : (Fv K v)ˣ → ℂ} {s t : ℂ}
theorem bumpFriedbergLocalIntegrand_mul_integralGL (hJ : ∀ (g h : GLv (Fin a) v) (g' h' : GLv (Fin b) v), BlockEmbedding σ (g * h) (g' * h') = BlockEmbedding σ g g' * BlockEmbedding σ h h')
    (hW : SymplecticTransfer.IsCasselmanShalika (psi v) α W) (hc1 : ∀ y y', c (y * y') = c y * c y') (hc3 : ∀ y : (Fv K v)ˣ, ‖(y : Fv K v)‖ = 1 → c y = 1)
    {x : GLv (Fin a) v} (hx : x ∈ IntegralGLSubgroup v (Fin a)) {y : GLv (Fin b) v} (hy : y ∈ IntegralGLSubgroup v (Fin b)) (p) :
    Fl σ W (integralVectorIndicator a v) c s t (p * (x, y)) = Fl σ W (integralVectorIndicator a v) c s t p := by
  have e1 : integralVectorIndicator a v (eA a _ ᵥ* (p.1 * x).val) = integralVectorIndicator a v (eA a _ ᵥ* p.1.val) := by
    rw [Units.val_mul, ← vecMul_vecMul, integralVectorIndicator, integralVectorIndicator, LocalHarmonicAnalysis.MirabolicRankinSelberg.norm_vecMul_K hx]
  have e2 : ‖(p.1 * x).val.det‖ = ‖p.1.val.det‖ := by
    rw [Units.val_mul, det_mul, norm_mul, SymplecticTransfer.norm_det_integralGLSubgroup hx, mul_one]
  have e3 : ‖(p.2 * y).val.det‖ = ‖p.2.val.det‖ := by
    rw [Units.val_mul, det_mul, norm_mul, SymplecticTransfer.norm_det_integralGLSubgroup hy, mul_one]
  have e4 : c (GeneralLinearGroup.det (p.2 * y)) = c (GeneralLinearGroup.det p.2) := by
    rw [map_mul, hc1, hc3 (GeneralLinearGroup.det y) (SymplecticTransfer.norm_det_integralGLSubgroup hy), mul_one]
  show W (BlockEmbedding σ (p.1 * x) (p.2 * y)) * integralVectorIndicator a v (eA a _ ᵥ* (p.1 * x).val) * ((‖(p.1 * x).val.det‖ : ℝ) : ℂ) ^ s *
    (c (GeneralLinearGroup.det (p.2 * y)) * ((‖(p.2 * y).val.det‖ : ℝ) : ℂ) ^ t) = _
  rw [hJ, cs_K hW (BumpFriedbergInterleaving.blockEmbedding_mem_integralGL σ hx hy), e1, e2, e3, e4]
  rfl
theorem det_t (hc1 : ∀ y y', c (y * y') = c y * c y') (hc3 : ∀ y : (Fv K v)ˣ, ‖(y : Fv K v)‖ = 1 → c y = 1) (μ : Fin b → ℤ) :
    c (GeneralLinearGroup.det (tμ b v μ)) = c (unif v) ^ ∑ i, μ i := by
  have e : GeneralLinearGroup.det (tμ b v μ) = unif v ^ ∑ i, μ i :=
    Units.ext (by rw [GeneralLinearGroup.val_det_apply, SymplecticTransfer.tμ_det])
  have c1 : c 1 = 1 := hc3 1 (by simp)
  let h : (Fv K v)ˣ →* ℂ := ⟨⟨c, c1⟩, hc1⟩
  have hi : ∀ y, h y⁻¹ = (h y)⁻¹ := fun y => by
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← map_mul, inv_mul_cancel, map_one]
  rw [e]
  exact map_zpow' h hi _ _
theorem Fl_torus_eq_sch_mul (hW : SymplecticTransfer.IsCasselmanShalika (psi v) α W) (hc1 : ∀ y y', c (y * y') = c y * c y')
    (hc3 : ∀ y : (Fv K v)ˣ, ‖(y : Fv K v)‖ = 1 → c y = 1) (m : Mx a b) :
    Fl σ W (integralVectorIndicator a v) c s t (tμ a v m.1, tμ b v m.2) = (δnh v (il σ m) : ℂ) * LocalHarmonicAnalysis.Sph.dominantSchur (il σ m) α * (if 0 ≤ lastZ m.1 then 1 else 0) *
      Xs v s ^ (∑ i, m.1 i) * (c (unif v) ^ (∑ j, m.2 j) * Xs v t ^ (∑ j, m.2 j)) := by
  have o := one_t (v := v) m.1 (one_mem _)
  rw [mul_one] at o
  have w := cs_t hW (il σ m) (one_mem _)
  rw [mul_one] at w
  have n1 : ((‖(tμ a v m.1).val.det‖ : ℝ) : ℂ) ^ s = Xs v s ^ (∑ i, m.1 i) := normDetPow_torus s m.1
  have n2 : ((‖(tμ b v m.2).val.det‖ : ℝ) : ℂ) ^ t = Xs v t ^ (∑ i, m.2 i) := normDetPow_torus t m.2
  show W (BlockEmbedding σ (tμ a v m.1) (tμ b v m.2)) * integralVectorIndicator a v (eA a _ ᵥ* (tμ a v m.1).val) * ((‖(tμ a v m.1).val.det‖ : ℝ) : ℂ) ^ s *
    (c (GeneralLinearGroup.det (tμ b v m.2)) * ((‖(tμ b v m.2).val.det‖ : ℝ) : ℂ) ^ t) = _
  rw [blockDiagonal_torus, w, o, n1, n2, det_t hc1 hc3]
end fl
end CyclicBaseChange.BumpFriedbergIntegral.BumpFriedbergInterleaving
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ENNReal ComplexOrder
noncomputable section
namespace CyclicBaseChange.BumpFriedbergIntegral.BumpFriedbergInterleaving
open AutomorphicRepresentationsGL RankinSelbergTheory
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Fv)
open SymplecticTransfer (IntegralGLSubgroup tμ qv unif δnh lastZ integralVectorIndicator schur)
open LocalHarmonicAnalysis.MirabolicRankinSelberg (Xs residueCardNegPow_ne_zero)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (psi)
open CyclicBaseChange.BumpFriedbergIntegral.BumpFriedbergEulerProduct (Mx)
variable {K : Type} [Field K] [NumberField K] {a b k : ℕ} {v : Pl K}
section
variable {σ : Fin a ⊕ Fin b ≃ Fin k} {W : GLv (Fin k) v → ℂ} {α : Fin k → ℂ} {c : (Fv K v)ˣ → ℂ} {s t x z : ℂ} {R ρ : ℝ}
theorem out (hL : LittlewoodOddColumnsIdentity) (hM : CmM) (hσ : IsInterleaving σ) (hW : SymplecticTransfer.IsCasselmanShalika (psi v) α W) (hα : ∀ i, α i ≠ 0 ∧ ‖α i‖ ≤ R)
    (hc1 : ∀ y y', c (y * y') = c y * c y') (hc3 : ∀ y : (Fv K v)ˣ, ‖(y : Fv K v)‖ = 1 → c y = 1)
    (hx0 : x ≠ 0) (hz0 : z ≠ 0) (r0 : 0 < ρ) (r1 : ρ < 1) (hRx : R * ‖x‖ ≤ ρ) (hRz : R ^ 2 * ‖z‖ ≤ ρ ^ 2) (ha : 0 < a)
    (key : ∀ m : Mx a b, (δnh v (il σ m) : ℂ) * (Xs v s ^ (∑ i, m.1 i) * (c (unif v) ^ (∑ j, m.2 j) * Xs v t ^ (∑ j, m.2 j))) =
      (δnh v m.1 : ℂ) ^ 2 * (δnh v m.2 : ℂ) ^ 2 * (x ^ (∑ r, il σ m r - 2 * ev2 (il σ m)) * z ^ ev2 (il σ m))) :
    Integrable (Fl σ W (integralVectorIndicator a v) c s t) (localPairMeasure a b v) ∧
    ∫ p, Fl σ W (integralVectorIndicator a v) c s t p ∂localPairMeasure a b v = ((∏ i, (1 - α i * x)) * lam α z)⁻¹ ∧
    1 ≤ ∫ p, ‖Fl σ W (integralVectorIndicator a v) c s t p‖ ∂localPairMeasure a b v ∧ ∫ p, ‖Fl σ W (integralVectorIndicator a v) c s t p‖ ∂localPairMeasure a b v ≤ (1 - ρ)⁻¹ ^ (k * k + k) := by
  obtain ⟨hA, S, Sb, hS⟩ := hL k α x z R ρ hα hx0 hz0 r0 r1 hRx hRz
  have hJ := hM (Fv K v) a b k σ hσ
  let cc : (Fin k → ℤ) → ℂ := fun μ => if Antitone μ ∧ 0 ≤ lastZ μ then schur μ α * (x ^ (∑ i, μ i - 2 * ev2 μ) * z ^ ev2 μ) else 0
  have fK := fun (x : GLv (Fin a) v) hx (y : GLv (Fin b) v) hy p => bumpFriedbergLocalIntegrand_mul_integralGL (s := s) (t := t) hJ.1 hW hc1 hc3 (x := x) hx (y := y) hy p
  have cn : Continuous (Fl σ W (integralVectorIndicator a v) c s t) := cont_K fK
  have hf : ∀ m : Mx a b, ∀ x ∈ IntegralGLSubgroup v (Fin a), ∀ y ∈ IntegralGLSubgroup v (Fin b),
      Fl σ W (integralVectorIndicator a v) c s t (tμ a v m.1 * x, tμ b v m.2 * y) = (δnh v m.1 : ℂ) ^ 2 * (δnh v m.2 : ℂ) ^ 2 * cc (il σ m) := fun m x hx y hy => by
    rw [show ((tμ a v m.1 * x, tμ b v m.2 * y) : GLv (Fin a) v × GLv (Fin b) v) = (tμ a v m.1, tμ b v m.2) * (x, y) from rfl, fK x hx y hy,
      Fl_torus_eq_sch_mul hW hc1 hc3]
    have e := key m
    simp only [cc, LocalHarmonicAnalysis.Sph.dominantSchur, last_interleaveWeights hσ m]
    by_cases p : Antitone (il σ m) <;> by_cases q : 0 ≤ lastZ m.1 <;> simp only [p, q, false_and, and_self, if_true, if_false, mul_zero, zero_mul, mul_one, and_false]
    linear_combination schur (il σ m) α * e
  have h0 : ∀ μ, ¬ (Antitone μ ∧ 0 ≤ lastZ μ) → cc μ = 0 := fun μ e => if_neg e
  have hA' : HasSum (fun μ : {μ : Fin k → ℤ // Antitone μ ∧ 0 ≤ lastZ μ} => cc μ.1) _ :=
    (funext fun μ : {μ : Fin k → ℤ // Antitone μ ∧ 0 ≤ lastZ μ} => (by simp only [cc, if_pos μ.2] :
      schur μ.1 α * (x ^ (∑ i, μ.1 i - 2 * ev2 μ.1) * z ^ ev2 μ.1) = cc μ.1)) ▸ hA
  have hS' : HasSum (fun μ : {μ : Fin k → ℤ // Antitone μ ∧ 0 ≤ lastZ μ} => ‖cc μ.1‖) S := hs_congr' hS fun μ => by
    simp only [cc, if_pos μ.2, norm_mul, norm_zpow]
  have d0 : Antitone (0 : Fin k → ℤ) ∧ 0 ≤ lastZ (0 : Fin k → ℤ) := ⟨antitone_const, lastZ_nonneg fun _ => le_rfl⟩
  have p1 : 1 ≤ S := by
    have := le_hasSum hS' ⟨0, d0⟩ fun _ _ => norm_nonneg _
    refine le_trans ?_ this
    simp [cc, d0, ev2, show schur (0 : Fin k → ℤ) α = 1 from WhittakerFunctionals.schur_zero _]
  obtain ⟨i1, i2, i3⟩ := integrable_and_integral_localPairMeasure (il σ) cn hf h0 hA' hS' (zero_le_one.trans p1)
  exact ⟨i1, i2, by rw [i3]; exact p1, by rw [i3]; exact Sb⟩
end
end CyclicBaseChange.BumpFriedbergIntegral.BumpFriedbergInterleaving
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ENNReal ComplexOrder
noncomputable section
namespace CyclicBaseChange.A.FlickerIntegralFamily
open AutomorphicRepresentationsGL RankinSelbergTheory CMBaseChange
open RankinSelbergTheory.D (IsSmallAgainstPowers sml gb)
variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
def PP (F : G K n → ℂ) (Φ : AdelicRowVector K (Fin n) → ℂ) (z s : ℂ) (g : G1 K (Fin n)) : ℂ :=
  F g.1 * (Ep Φ (nd K (Fin n) * s + z) g.1 + Ep (FT Φ) (nd K (Fin n) - (nd K (Fin n) * s + z)) (iT g.1))
def CompletedFlickerIntegral (D₁ : Set (G1 K (Fin n))) (μ₁ : Measure (G1 K (Fin n))) (c : NNReal) (F : G K n → ℂ) (Φ : AdelicRowVector K (Fin n) → ℂ) (z s : ℂ) : ℂ :=
  (nd K (Fin n) * (s - 1) + z) * (c * ∫ g in D₁, PP F Φ z s g ∂μ₁) + (c * ∫ g in D₁, F g.1 ∂μ₁) * FT Φ 0
theorem growthBound_of_norm_le_pow {F : G K n → ℂ} {B r : ℝ} {N : ℕ} (h : ∀ g, ‖F g‖ ≤ B * m1 g ^ N) (r0 : 0 ≤ r) (rN : r ≤ N) : IsSmallAgainstPowers F r B := by
  have := sml (φ := F) (φ' := fun _ => (1 : ℂ)) (M := B) (B' := 1) (N := N) h (by simp) r0 rN
  simpa only [mul_one] using this
variable {F : G K n → ℂ} {Φ : AdelicRowVector K (Fin n) → ℂ} {z : ℂ} {D₁ : Set (G1 K (Fin n))} {μ₁ : Measure (G1 K (Fin n))} {c : NNReal}
theorem loc (Fc : Continuous F) (hz : z.re = 0) (Fb : ∀ r ≥ (0 : ℝ), ∃ M, IsSmallAgainstPowers F r M) (hΦ : RapidDecayWithFourier Φ) (s : ℂ) :
    Continuous (PP F Φ z s) ∧ ∃ b, ∀ s' ∈ Metric.ball s 1, ∀ g, ‖PP F Φ z s' g‖ ≤ b := by
  have n0 := archimedeanDimension_pos (K := K) (ι := Fin n)
  obtain ⟨N, hN, hb⟩ := hΦ.bd
  set r := nd K (Fin n) * (|s.re| + 2) + 1 with hr
  obtain ⟨C, e1, e2⟩ := hb r
  have a := abs_nonneg s.re; have a1 := le_abs_self s.re; have a2 := neg_abs_le s.re
  have r1 : nd K (Fin n) < r := by nlinarith
  obtain ⟨M, hM⟩ := Fb r (by nlinarith)
  refine ⟨(Fc.comp continuous_subtype_val).mul (((RankinSelbergTheory.D.continuous_Ep_of_rapidDecay hΦ.1 _).comp continuous_subtype_val).add
    ((RankinSelbergTheory.D.continuous_Ep_of_rapidDecay hΦ.2 _).comp (continuous_adelicInvTranspose.comp continuous_subtype_val))),
    _, fun s' hs g => gb hN r1 e1 e2 hM ?_ ?_ g⟩
  all_goals
    have := abs_lt.1 ((Complex.abs_re_le_norm (s' - s)).trans_lt (mem_ball_iff_norm.1 hs))
    simp [hz] at this ⊢; nlinarith
theorem differentiable_HH (fin : μ₁ D₁ < ∞) (Fc : Continuous F) (hz : z.re = 0) (Fb : ∀ r ≥ (0 : ℝ), ∃ M, IsSmallAgainstPowers F r M) (hΦ : RapidDecayWithFourier Φ) :
    Differentiable ℂ (CompletedFlickerIntegral D₁ μ₁ c F Φ z) := by
  have : IsFiniteMeasure (μ₁.restrict D₁) := ⟨by simpa using fin⟩
  have d : Differentiable ℂ fun s => ∫ g in D₁, PP F Φ z s g ∂μ₁ := differentiableOn_univ.1 (holo_int isOpen_univ
    (fun g => Differentiable.differentiableOn ?_) (fun s _ => (loc Fc hz Fb hΦ s).1.aestronglyMeasurable) fun s _ => ?_)
  · refine Differentiable.add (((by fun_prop : Differentiable ℂ fun s : ℂ => (nd K (Fin n) : ℂ) * (s - 1) + z)).mul (d.const_mul _)) (differentiable_const _)
  · exact (((hΦ.1.differentiable_thetaMellinPositivePart _).comp (by fun_prop)).add ((hΦ.2.differentiable_thetaMellinPositivePart _).comp (by fun_prop))).const_mul _
  · obtain ⟨-, b, e⟩ := loc Fc hz Fb hΦ s
    exact ⟨_, integrable_const b, _, Metric.ball_mem_nhds s one_pos, .of_forall fun g s' hs => e s' hs g⟩
theorem HH_eq_mul_integral {μ : Measure (G K n)} [μ.IsHaarMeasure] [μ₁.IsHaarMeasure] {DP}
    (hD : IsRationalFundamentalDomain n μ (pj ⁻¹' D₁)) (hc : μ.restrict (pj ⁻¹' D₁) = c • ((μ₁.restrict D₁).prod volume).map D.spl) (fin : μ₁ D₁ < ∞)
    (hP : IsRationalFundamentalDomain (n - 1) μ DP) (Fc : Continuous F) (Fi : ∀ γ g, F (rationalToAdelicGL₄ K _ γ * g) = F g) (hz : z.re = 0)
    (Fa : ∀ (τ : ℝ) g, F (scA (aI τ) * g) = Complex.exp (z * τ) * F g) (Fb : ∀ r ≥ (0 : ℝ), ∃ M, IsSmallAgainstPowers F r M)
    {B : ℝ} (Fn : ∀ g, ‖F g‖ ≤ B) (hΦ : RapidDecayWithFourier Φ) (h0 : Φ 0 = 0) {s : ℂ} (hs : 1 < s.re) :
    CompletedFlickerIntegral D₁ μ₁ c F Φ z s = (nd K (Fin n) * (s - 1) + z) * ∫ g in DP, F g * (Φ (lr g) * (ad g : ℂ) ^ s) ∂μ := by
  have : IsFiniteMeasure (μ₁.restrict D₁) := ⟨by simpa using fin⟩
  have n0 := archimedeanDimension_pos (K := K) (ι := Fin n)
  have Pi : IntegrableOn (PP F Φ z s) D₁ μ₁ := let ⟨a, b, e⟩ := loc Fc hz Fb hΦ s
    Integrable.of_bound a.aestronglyMeasurable b (.of_forall (e s (Metric.mem_ball_self one_pos)))
  have FI : IntegrableOn (fun g : G1 K (Fin n) => F g.1) D₁ μ₁ :=
    Integrable.of_bound (Fc.comp continuous_subtype_val).aestronglyMeasurable _ (.of_forall fun g => Fn g.1)
  have key : (c : ℂ) * ∫ g in D₁, F g.1 * E0c Φ (nd K (Fin n) * s + z) g.1 ∂μ₁ = c * ∫ g in D₁, PP F Φ z s g ∂μ₁ +
      (c * ∫ g in D₁, F g.1 ∂μ₁) * (FT Φ 0 / (nd K (Fin n) * (s - 1) + z) - Φ 0 / (nd K (Fin n) * s + z)) := by
    rw [mul_assoc, ← mul_add, ← integral_mul_const, ← integral_add Pi (FI.mul_const _)]
    congr 1; refine integral_congr_ae (.of_forall fun g => ?_)
    simp only [E0c, PP, tG_eq_zero_of_mem_G1, normOneProj_coe, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul]
    rw [show (nd K (Fin n) : ℂ) * s + z - nd K (Fin n) = nd K (Fin n) * (s - 1) + z by ring]; ring
  have ne : (nd K (Fin n) : ℂ) * (s - 1) + z ≠ 0 := fun e => by
    have := congrArg Complex.re e
    simp [hz] at this
    rcases this with h | h
    · exact n0.ne' h
    · linarith
  rw [(RankinSelbergTheory.D.main hD hc fin hP Fc Fi hz Fa Fb hΦ hs).2, key, h0, CompletedFlickerIntegral]
  field_simp
  ring
theorem norm_HH_le {L : ℕ} {r M A : ℝ} (fin : μ₁ D₁ < ∞) (hL : 0 < L) (hr : nd K (Fin n) < r) (h : Bd L r A Φ) (h' : Bd L r A (FT Φ))
    (b : IsSmallAgainstPowers F r M) (Fn : ∀ g, ‖F g‖ ≤ M) (hz : z.re = 0) {s : ℂ} (h1 : nd K (Fin n) * s.re ≤ r - 1)
    (h2 : nd K (Fin n) - nd K (Fin n) * s.re ≤ r - 1) :
    ‖CompletedFlickerIntegral D₁ μ₁ c F Φ z s‖ ≤ M * A * ((c * μ₁.real D₁) * (‖(nd K (Fin n) : ℂ) * (s - 1) + z‖ * (2 * cT K (Fin n) r * L ^ r) + 1)) := by
  have nb : ∀ (f : G1 K (Fin n) → ℂ) (b : ℝ), (∀ g, ‖f g‖ ≤ b) → ‖(c : ℂ) * ∫ g in D₁, f g ∂μ₁‖ ≤ c * μ₁.real D₁ * b := fun f b h => by
    rw [norm_mul, mul_assoc, mul_comm _ b, Complex.norm_real, Real.norm_of_nonneg c.coe_nonneg]
    exact mul_le_mul_of_nonneg_left (norm_setIntegral_le_of_norm_le_const fin fun g _ => h g) c.coe_nonneg
  have m0 : 0 ≤ (c : ℝ) * μ₁.real D₁ := by positivity
  have A0 := h.nonneg
  have p1 : ‖(c : ℂ) * ∫ g in D₁, PP F Φ z s g ∂μ₁‖ ≤ c * μ₁.real D₁ * (2 * cT K (Fin n) r * L ^ r * M * A) :=
    nb _ _ (gb hL hr h h' b (by simpa [hz] using h1) (by simpa [hz] using h2))
  have p2 : ‖(c : ℂ) * ∫ g in D₁, F g.1 ∂μ₁‖ ≤ c * μ₁.real D₁ * M := nb _ _ fun g => Fn g.1
  have p3 := EqualRankIntegral.bd0 h'
  have M0 : 0 ≤ M := (norm_nonneg _).trans (Fn 1)
  rw [CompletedFlickerIntegral]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul (_ + z), norm_mul _ (FT Φ 0)]
  calc _ ≤ ‖(nd K (Fin n) : ℂ) * (s - 1) + z‖ * (c * μ₁.real D₁ * (2 * cT K (Fin n) r * L ^ r * M * A)) + c * μ₁.real D₁ * M * A := by
        gcongr
    _ = _ := by ring
end CyclicBaseChange.A.FlickerIntegralFamily
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ENNReal ComplexOrder
noncomputable section
namespace CyclicBaseChange.A
open AutomorphicRepresentationsGL hiding SC
open RankinSelbergTheory CMBaseChange
open AutomorphicRepresentationsGL.Loc (cp)
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Fv)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK IsNondegenerateAdeleCharacter IsArchimedeanUnitriangular psi trI GG)
namespace AsaiGlobalIdentity
open RankinSelbergTheory.C2 RankinSelbergTheory.EqualRankIntegral RankinSelbergTheory.D RankinSelbergTheory.Main CMBaseChange.AsaiHolomorphy
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] {n m : ℕ} (E : Emb K L)
def ll (d : G L n) : ArchimedeanRowVector K (Fin n) →ₗ[ℝ] ArchimedeanRowVector L (Fin n) where
  toFun u := fun j => ∑ i, E.R (u i) * (adelicMatrixHom₂ d i j).1
  map_add' a b := by funext j; simp [add_mul, Finset.sum_add_distrib]
  map_smul' r a := by funext j; simp [E.R_smul, Finset.smul_sum]
theorem infinite_part_action_eq (d : G L n) (x : AdelicRowVector K (Fin n)) : ll E d (inf x) = inf (act (fun i => E.A (x i)) d) := by
  funext j
  show ∑ i, E.R (x i).1 * (adelicMatrixHom₂ d i j).1 = (∑ i, E.A (x i) * adelicMatrixHom₂ d i j).1
  rw [Prod.fst_sum]; rfl
theorem norm_le_mul_one_add_norm_ll_pow (d : G L n) : ∃ (k : ℕ) (C : ℝ), ∀ u, ‖u‖ ≤ C * (1 + ‖(ll E d).toContinuousLinearMap u‖) ^ k := by
  obtain ⟨c, M, c1, -, hc⟩ := act_bd (S := {d⁻¹}) isCompact_singleton
  refine ⟨1, c, fun u => ?_⟩
  let x : AdelicRowVector K (Fin n) := fun i => (u i, 0)
  have h := (hc _ rfl (act (fun i => E.A (x i)) d)).1
  rw [act_inv, ← infinite_part_action_eq] at h
  have e : ‖u‖ ≤ ‖inf fun i => E.A (x i)‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i =>
    (E.R_norm (u i)).symm.le.trans (norm_le_pi_norm (inf fun i => E.A (x i)) i)
  have h' : ‖inf fun i => E.A (x i)‖ ≤ c * ‖(ll E d).toContinuousLinearMap u‖ := h
  rw [pow_one]; linarith
def pb (d : G L n) : SchwartzMap (ArchimedeanRowVector L (Fin n)) ℂ →L[ℂ] SchwartzMap (ArchimedeanRowVector K (Fin n)) ℂ :=
  SchwartzMap.compCLM ℂ (ll E d).toContinuousLinearMap.hasTemperateGrowth (norm_le_mul_one_add_norm_ll_pow E d)
theorem schwartz_pullback_apply (d : G L n) (a u) : pb E d a u = a (ll E d u) := rfl
theorem schwartz_seminorm_bound_clm (T : SchwartzMap (ArchimedeanRowVector L (Fin n)) ℂ →L[ℂ] SchwartzMap (ArchimedeanRowVector K (Fin n)) ℂ) (k : ℕ) :
    ∃ (m : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ a B, SchwartzSeminormsBounded m B a → SchwartzSeminormsBounded k (C * B) (T a) := by
  obtain ⟨s, C, -, h⟩ := Seminorm.bound_of_continuous (schwartz_withSeminorms ℝ (ArchimedeanRowVector L (Fin n)) ℂ)
    (((Finset.Iic (k, k)).sup (schwartzSeminormFamily ℝ (ArchimedeanRowVector K (Fin n)) ℂ)).comp (T.restrictScalars ℝ).toLinearMap)
    ((Seminorm.continuous_finsetSup fun p _ => (schwartz_withSeminorms ℝ (ArchimedeanRowVector K (Fin n)) ℂ).continuous_seminorm p).comp T.continuous)
  refine ⟨s.sup fun p => max p.1 p.2, C, C.2, fun a B hB i hi j hj => ((Seminorm.le_finset_sup_apply
    (p := schwartzSeminormFamily ℝ (ArchimedeanRowVector K (Fin n)) ℂ) (i := (i, j)) (s := Finset.Iic (k, k)) (Finset.mem_Iic.2 ⟨hi, hj⟩)).trans (h a)).trans ?_⟩
  refine mul_le_mul_of_nonneg_left (Seminorm.finset_sup_apply_le hB.nonneg fun p hp => ?_) C.2
  have := Finset.le_sup (f := fun p : ℕ × ℕ => max p.1 p.2) hp
  exact hB _ ((le_max_left _ _).trans this) _ ((le_max_right _ _).trans this)
theorem lr_ιd (d : G L n) (g : G K n) : inf (lr (E.ι g * d)) = ll E d (inf (lr g)) := by
  rw [KirillovKernel.lr_mul, AsC.lr_ι, infinite_part_action_eq]
set_option maxHeartbeats 800000 in
theorem asai_unfolding_identity (hC : Cmp) (hJ : Conj) (hU : CMBaseChange.AsaiUnfolding) {π : Cusp L (Fin (n + 1))} (u : π.Unitary)
    (μ : Measure (G K (n + 1))) (hμ : μ.IsHaarMeasure) {DN DP} (dN : IsRationalFundamentalDomain 0 μ DN) (dP : IsRationalFundamentalDomain n μ DP) {f : ArchimedeanGL₃ L (n + 1) → ℂ}
    {W} {Φ : ∀ v : Pl K, (Fin (n + 1) → Fv K v) → ℂ} (hW : Adm true π W) (hΦ : AdmΦ Φ) {w : ArchimedeanGL₃ L (n + 1) → ℂ} (w1 : w 1 = 1)
    {φ A : G L (n + 1) → ℂ} (eφ : PartialWhittakerCoefficient (χb L true) 1 φ = pW w W) (cA : Continuous A) (pA : IsMirabolicRationalInvariant A)
    (tA : ∀ x, ∃ φ' : G L (n + 1) → ℂ, RankinSelbergTheory.IsSmoothBoundedCuspidal φ' ∧ ∀ p, lr p = lr 1 → A (p * x) = φ' p)
    (wA : ∀ h r, PartialWhittakerCoefficient (χK L) 1 A (h, r) = f h * PartialWhittakerCoefficient (χK L) 1 φ (1, r)) (s : ℂ)
    (i : IntegrableOn (fun g => A (E.ι g * (E.D _)⁻¹) * pf Φ (fin (lr g)) * (ad g : ℂ) ^ s) DP μ)
    (hi : IntegrableOn (pW (fun h => f (E.κI h) * (adI h : ℂ) ^ s) fun v => E.Fl W (Φ v) s) DN μ) :
    ∫ g in DP, A (E.ι g * (E.D _)⁻¹) * pf Φ (fin (lr g)) * (ad g : ℂ) ^ s ∂μ =
      ∫ g in DN, pW (fun h => f (E.κI h) * (adI h : ℂ) ^ s) (fun v => E.Fl W (Φ v) s) g ∂μ := by
  have hn := n.succ_pos
  obtain ⟨c1, c2, -, -, c5, c6, c7, c8, c9, -⟩ := hC K L E (n + 1)
  have sb := (isLocalBruhatFamily_of_admissible hΦ).finiteSchwartzBruhat_prod₂
  let b : G K (n + 1) → ℂ := fun g => pf Φ (fin (lr g))
  have cb' : Continuous b := sb.1.continuous.comp (continuous_pi fun i => ((continuous_apply i).comp lr_cont).snd)
  let F : G K (n + 1) → ℂ := fun g => A (E.ι g * (E.D _)⁻¹) * b g
  have cF : Continuous F := (cA.comp (c1.mul continuous_const)).mul cb'
  change IntegrableOn (fun g => F g * (ad g : ℂ) ^ s) DP μ at i
  change ∫ g in DP, F g * (ad g : ℂ) ^ s ∂μ = _
  have LE := le_of E hC hn u hW hΦ
  have eB : ∀ g, pW (fun h => f (E.κI h) * (adI h : ℂ) ^ s) (fun v => E.Fl W (Φ v) s) g =
      PartialWhittakerCoefficient (χK L) 1 A (E.κ g) * b g * (ad g : ℂ) ^ s := fun g => by
    have := LE.global_integrand_eq_pureTensor_equalRank (fun h => f (E.κI h)) (fun _ => 1) (fun _ => 1) s g
    simp only [mul_one, one_mul, finprod_one, localRankinSelbergIntegrand_eq_asaiLocalIntegrand] at this
    rw [← this, show E.κ g = ((E.κ g).1, (E.κ g).2) from rfl, wA, show χK L = χb L true from rfl, eφ, pW, w1, one_mul,
      fib (K := K) (LocalIntegrandEulerProduct.finite_mulSupport_cp_of_aeS hW.2 _), (c7 g).1]
    simp only [(c7 g).2, mul_assoc]
    rfl
  have κm : ∀ a b : G K (n + 1), E.κ (a * b) = E.κ a * E.κ b := fun a b => by simp only [Emb.κ, map_mul]; group
  have cκ : Continuous (E.κ : G K (n + 1) → _) := (continuous_const.mul c1).mul continuous_const
  simp only [eB] at hi ⊢
  rw [funext eB] at hi
  refine hU K L E n μ DP DN _ _ hμ dP dN (cF.mul (ad_cpow_cont s)).measurable
    ((((W_cont LocalHarmonicAnalysis.StrongMultiplicityOne₂.psK cA 1).comp cκ).mul cb').mul (ad_cpow_cont s)).measurable ?_ ?_ i hi fun x => ?_
  · intro γ a g
    simp only [F, b, lr_P hn γ a, ad_P γ a]
    obtain ⟨γ, a, rfl⟩ := a
    rw [map_mul, c2, mul_assoc (rationalToAdelicGL₄ L _ _), pA _ (mem_ΓR.2 fun i k hi hk => ?_)]
    show algebraMap K L (γ.val i k) = _
    rw [a i k hi hk]; split_ifs <;> simp
  · intro a ha g
    simp only [b, lr_N hn a ha, ad_N a ha, κm]
    rw [WK_mul_of_uniT (mirabolicAutomorphic_of_continuous_of_invariant cA pA) (c8 a ha).1, (c8 a ha).2, one_mul]
  · obtain ⟨φ', s', e'⟩ := tA (E.ι x * (E.D _)⁻¹)
    refine ⟨(b x * (ad x : ℂ) ^ s) • φ', sc_smul s' _, fun g h1 h2 => ?_⟩
    have l' : lr (E.ι g) = lr 1 := by rw [(c5 g).2.1, h1, ← (c5 1).2.1, map_one]
    have e1 : b (g * x) = b x := by simp only [b, lr_mul h1]
    rw [e1, ad_mul, h2, one_mul]
    constructor
    · simp only [F, e1, map_mul, mul_assoc, e' _ l', Pi.smul_apply, smul_eq_mul]; ring
    · have : _ = PartialWhittakerCoefficient (χK L) 1 A (E.D _ * _) := (hJ L E.δ).2.1 _ A cA pA (E.ι g * (E.ι x * (E.D _)⁻¹))
      rw [Emb.κ, mul_assoc (E.D _), map_mul, mul_assoc (E.ι g), ← this,
        show PartialWhittakerCoefficient (χa E.δ) 1 A (E.ι g * (E.ι x * (E.D _)⁻¹)) = PartialWhittakerCoefficient (χa E.δ) 1 (SymplecticTransfer.rt (E.ι x * (E.D _)⁻¹) A) (E.ι g) by
          simp only [PartialWhittakerCoefficient, SymplecticTransfer.rt, mul_assoc], WK_congr_of_lr_eq hn _ (a := SymplecticTransfer.rt _ A) (b := φ') (fun p hp => e' p hp) l']
      simp only [PartialWhittakerCoefficient, Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul]; ring
end AsaiGlobalIdentity
end CyclicBaseChange.A
end
end
