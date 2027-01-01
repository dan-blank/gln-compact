import Functoriality.SmallRank.GaloisRepresentations.HilbertModularForms.SplitPlaceOverCM
import Functoriality.SmallRank.GaloisRepresentations.HilbertBaseChange.DecompositionGroups
import Functoriality.SmallRank.Assembly.UnitaryGroups.GaloisRepresentations
/-! ## References
* The reduction to a CM field by a twist follows D. Blasius and J. Rogawski, Motives for Hilbert modular forms, Invent. Math. 114 (1993), 55-87, section 4. -/
open scoped NumberField Classical
open NumberField Filter Polynomial CharactersWithLocalConditions AutomorphyLiftingStatement
open AutomorphicTensorProduct hiding Pl
open AutomorphicRepresentationsGL (Cusp Hecke)
open AutomorphicComparison (Rp GLv)
open QuaternionJacquetLanglands (Const FactorsThroughDet IsSplitPlaceComponent Res IsSplitPlaceEmbedding)
open UnitarySimilitudeShimura (EigV KOs qw SplitE Over HasFrobeniusCharpoly)
noncomputable section
namespace HilbertGaloisRepresentation.A
open SplitPlaceHeckeParameters
variable {d : CMQuaternionData} {σ : Submodule ℂ (QuaternionJacquetLanglands.FiniteAdelicGL2 d.F → ℂ)} {χ : Hecke d.K}
/-- At a place split over the real subfield, a form fixed by the maximal compact subgroup makes the local component spherical; its Satake parameters are the Hecke eigenvalues. -/
theorem component_of_eigenvalues (c : Const d.Q.Γ σ) (p : QuaternionJacquetLanglands.Pair σ χ) {f} (f0 : f ≠ 0) (hf : f ∈ Res d.C σ χ)
    {w : Pl d.K} {i} (hw : conjPlace d.K w ≠ w) (hi : IsSplitPlaceEmbedding d.C w i) {a : Fin 2 → ℂ} (E : EigV w 2 (d.ρ i) f a) :
    ∃ τ, IsSplitPlaceComponent d.F σ χ w τ ∧ τ.Sph ∧
      Finset.univ.val.map a = (sat τ).map fun z : ℂ => ((√(qw w) : ℝ) : ℂ) * z := by
  obtain ⟨-, -, -, -, -, -, -, -, hsp, -⟩ := QuaternionJacquetLanglands.U.uRes d.F d.K d.C d.Q (UnitaryGroupElements.coe d) d.two σ χ c p
  obtain ⟨⟨τ, hτ⟩, H⟩ := hsp _ hw
  obtain ⟨g, -, h2⟩ := H τ i hτ hi
  exact ⟨τ, hτ, SplitPlaceHeckeParameters.eigSat d.K w (d.Γ → ℂ) (d.ρ i) τ f a g f0 (by refine Submodule.span_mono ?_ (h2 hf); rintro _ ⟨j, _, h⟩; exact ⟨j, h⟩) E⟩
/-- At a place where the level is maximal, the local component is spherical and its Satake parameters are the Hecke eigenvalues. -/
theorem component_of_level (c : Const d.Q.Γ σ) (p : QuaternionJacquetLanglands.Pair σ χ) {U f α} (e : d.IsHeckeEigenform U f α)
    (hf : f ∈ Res d.C σ χ) {w : Pl d.K} {i} (hw : SplitE d.E₀ w) (hA : d.At U i (KOs w 2)) :
    ∃ τ, IsSplitPlaceComponent d.F σ χ w τ ∧ τ.Sph ∧
      Finset.univ.val.map (α w) = (sat τ).map fun z : ℂ => ((√(qw w) : ℝ) : ℂ) * z :=
  component_of_eigenvalues c p e.ne hf (spl hw) hA.1 (e.eig w i hw hA)
/-- A representation with the right Frobenius elements is polarised. -/
theorem polarised_of_attached {l : ℕ} [Fact l.Prime] {ι : Ql l ≃+* ℂ} (c : Const d.Q.Γ σ) (p : QuaternionJacquetLanglands.Pair σ χ)
    {r : Rep 2 (Ol l)} (A : d.IsAttachedAtSphericalPlaces ι σ χ r) : PolarisedDeformation.Pol d.F d.K (eps l) (gen r) := by
  have kit := M.auxiliaryStatements_hold d
  have hR := QuaternionJacquetLanglands.U.uRes
  obtain ⟨α, hα⟩ := par_ex kit (pc hR c p)
  obtain ⟨-, -, -, -, hSF, hne, -⟩ := hR d.F d.K d.C d.Q (UnitaryGroupElements.coe d) d.two σ χ c p
  obtain ⟨f, hf, f0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  obtain ⟨U, oc, hfU⟩ := kit.lev f (hSF hf)
  have e := eigenvector_of_isSplitHeckeParameter hα oc hfU hf f0
  refine pol A.1 (conjSelfDual₂ QuaternionJacquetLanglands.U.uSoft kit hα oc hfU hf f0 (ι := ι) ⟨A.1, A.2.1, fun w i v hw hA _ hl => ?_⟩)
  obtain ⟨P, hP, hv⟩ := v
  obtain rfl : d.placeUnder₈ P hP = w := IsDedekindDomain.HeightOneSpectrum.ext ((PolarisedDeformation.pt d.K P hP).ov.trans hv.symm)
  obtain ⟨τ, hτ, s, h⟩ := component_of_level c p e hf hw hA
  have F := A.2.2 P hP hl (dec_of_split d.base.iq d.base.le hP hw) τ hτ s
  rw [← hs_eq h] at F
  exact F
/-- The Galois representation of a weight-two isobaric sum of rank two over a CM field with conjugate-dual Satake parameters. -/
def IsobaricGalois : Prop := ∀ (K : Fld) [NumberField K] [IsCMField K] (l : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ) (B : Isob K),
  Unit B → rank B = 2 → (∀ w, TotallyRealFunctoriality.coI B w = {(1, 0), (-1, 0)}) →
  (∀ᶠ w in cofinite, conjPlace K w ≠ w → satI B (conjPlace K w) = (satI B w).map (·⁻¹)) →
  ∃ r : Rep 2 (Ol l), IsRep (Gal K) r ∧ AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen r) ∧
    ∀ (w : Pl K) (v : Over K w), w ∉ UnitaryTraceFormula.ovP K l → SphI B w →
      HasFrobeniusCharpoly ι K v.P r (UnitaryTraceFormula.NormalizedHeckePolynomial 2 w (satI B w))
theorem unit_twist {π : Cusp d.F (Fin 2)} (T : d.Tr σ χ π) {A : Isob d.K} (uA : Unit A) : Unit (twI χ A) :=
  BaseChangeAndInduction.CuspFormLocalComponents₂.unitary_isobaricTwist (fun a => by
    obtain ⟨n, n0, h⟩ := isOfFinOrder_iff_pow_eq_one.1 (At.fin_chi QuaternionJacquetLanglands.U.uRes T.cst T.pair)
    have h' : ((χ.χ a : ℂˣ) : ℂ) ^ n = 1 := by rw [← Units.val_pow_eq_pow_val, ← MonoidHom.pow_apply, h]; rfl
    exact Complex.norm_eq_one_of_pow_eq_one h' n0.ne') uA
/-- The character is trivial at infinity, so the twist keeps the parameters there. -/
theorem infinity_twist {π : Cusp d.F (Fin 2)} (T : d.Tr σ χ π) {A : Isob d.K} (h : ∀ w, TotallyRealFunctoriality.coI A w = {(1, 0), (-1, 0)}) :
    ∀ w, TotallyRealFunctoriality.coI (twI χ A) w = {(1, 0), (-1, 0)} := fun w => by
  rw [← h w, TotallyRealFunctoriality.coI, TotallyRealFunctoriality.coI, twI, Multiset.bind_map]
  exact Multiset.bind_congr fun π _ => ArchimedeanWhittakerTheory.TemperednessPoleOrders.complexParameter_twist_eq_self π.f
    ⟨At.fin_chi QuaternionJacquetLanglands.U.uRes T.cst T.pair, T.pair.1⟩ w
/-- The Satake parameters of the twisted base change at conjugate split places are inverse to each other: both are eigenvalues of one automorphic form on the unitary group. -/
theorem satake_symm {π : Cusp d.F (Fin 2)} (T : d.Tr σ χ π) {A : Isob d.K} (uA : Unit A) (W : WBC d.le {cf π two_pos} A) :
    ∀ᶠ w in cofinite, conjPlace d.K w ≠ w → satI (twI χ A) (conjPlace d.K w) = (satI (twI χ A) w).map (·⁻¹) := by
  have kit := M.auxiliaryStatements_hold d
  have hR := QuaternionJacquetLanglands.U.uRes
  obtain ⟨α, hα⟩ := par_ex kit (pc hR T.cst T.pair)
  obtain ⟨-, -, -, -, hSF, hne, -⟩ := hR d.F d.K d.C d.Q (UnitaryGroupElements.coe d) d.two σ χ T.cst T.pair
  obtain ⟨f, hf, f0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  obtain ⟨U, oc, hfU⟩ := kit.lev f (hSF hf)
  have at_w : ∀ w, conjPlace d.K w ≠ w → ∀ i, IsSplitPlaceEmbedding d.C w i → d.At U i (KOs w 2) →
      Finset.univ.val.map (α w) = (satI (twI χ A) w).map fun z : ℂ => ((√(qw w) : ℝ) : ℂ) * z := fun w hw i hi hA => by
    obtain ⟨P, hP, o⟩ := WeilDeligneTheory.exists_over d.K w
    obtain rfl : d.placeUnder₈ P hP = w := IsDedekindDomain.HeightOneSpectrum.ext ((PolarisedDeformation.pt d.K P hP).ov.trans o)
    obtain ⟨τ, hτ, s, h⟩ := component_of_eigenvalues T.cst T.pair f0 hf hw hi (hα _ i hw hi f hf (fix_of hfU hA))
    rw [h, (baseChange_twist_spherical d T P hP hw hτ s uA W).2]
  have inj : Function.Injective (conjPlace d.K) := Function.Involutive.injective UnitaryLift.conjPlace_conjPlace₆
  filter_upwards [kit.good U oc, inj.tendsto_cofinite.eventually (kit.good U oc)] with w g g' hw
  have hw' : conjPlace d.K (conjPlace d.K w) ≠ conjPlace d.K w := inj.ne hw
  obtain ⟨i, hi, -⟩ := kit.inc w hw
  obtain ⟨i', hi', -⟩ := kit.inc _ hw'
  have D := dual_U QuaternionJacquetLanglands.U.uSoft hw hi hi' f0 (hα w i hw hi f hf (fix_of hfU (g i hw hi)))
    (hα _ i' hw' hi' f hf (fix_of hfU (g' i' hw' hi')))
  have q : qw (conjPlace d.K w) = qw w := UnitarySimilitudeShimura.HeckeEigenvectors.residueCard_conjugatePlace w
  have q0 : ((√(qw w : ℝ) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (SymplecticTransfer.residueCard_pos₃ w)).ne'
  have q2 : ((√(qw w : ℝ) : ℝ) : ℂ) * ((√(qw w : ℝ) : ℝ) : ℂ) = (qw w : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]
  rw [at_w _ hw' i' hi' (g' i' hw' hi'), q, show (Finset.univ.val.map fun x => (qw w : ℂ) / α w x) = (Finset.univ.val.map (α w)).map ((qw w : ℂ) / ·) from
    (Multiset.map_map _ _ _).symm, at_w w hw i hi (g i hw hi), Multiset.map_map] at D
  have D := congrArg (Multiset.map fun z : ℂ => (((√(qw w) : ℝ) : ℂ))⁻¹ * z) D
  rw [Multiset.map_map, Multiset.map_map] at D
  refine (Multiset.map_id' _).symm.trans ((Multiset.map_congr rfl fun z _ => ?_).trans (D.trans (Multiset.map_congr rfl fun z _ => ?_)))
  · simp only [Function.comp, inv_mul_cancel_left₀ q0]
  · simp only [Function.comp, ← q2]
    rw [mul_div_mul_left _ _ q0, div_eq_mul_inv, inv_mul_cancel_left₀ q0]
theorem rank_twist (A : Isob d.K) : rank (twI χ A) = rank A := by
  simp only [rank, twI, Multiset.map_map]; rfl
end HilbertGaloisRepresentation.A
end
