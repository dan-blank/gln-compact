import Functoriality.SmallRank.GaloisRepresentations.DworkMonodromy.CharacterSums
import ForMathlib.Compatibility.MemLp
import Functoriality.SmallRank.EtaleCohomology.DworkFamily.DiagonalHypersurfaceVanishing
import Functoriality.SmallRank.EtaleCohomology.DworkFamily.SeparatingCharacter
import Functoriality.SmallRank.EtaleCohomology.DworkFamily.JacobiCount
import Functoriality.SmallRank.EtaleCohomology.WeilCohomology.Theorems
import Functoriality.SmallRank.PadicHodgeTheory.CrystallineComparison.Main
import Functoriality.SmallRank.EtaleCohomology.DworkFamily.FibreRepresentation
import Functoriality.SmallRank.EtaleCohomology.DworkFamily.LatticeAndSubstitutions
section
set_option linter.unusedSectionVars false
section
open CharactersWithLocalConditions AutomorphyLiftingStatement
open scoped Classical
noncomputable section
namespace DworkFamily.G
namespace DworkFibreRepresentation
section sys
variable (l : ℕ) [Fact l.Prime] {M : ℕ} {W : Type} [AddCommGroup W] [Module (Ql l) W]
structure Sys₂ (n u : ℕ) (L : Submodule (Ol l) W) (D : (Fin (M + 1) → Qb) → (W →ₗ[Ql l] W))
    (P : ZMod (M + 1) → (W →ₗ[Ql l] W)) : Prop where
  par : DworkFamily.Par₂ (M + 1) n u
  lN : ¬ l ∣ M + 1
  fd : FiniteDimensional (Ql l) W
  fg : L.FG
  span : Submodule.span (Ql l) (L : Set W) = ⊤
  D1 : D (fun _ => 1) = LinearMap.id
  Dm : ∀ ξ ∈ DiagonalProductOneGroup M, ∀ ξ' ∈ DiagonalProductOneGroup M, D (ξ * ξ') = D ξ ∘ₗ D ξ'
  DL : ∀ ξ ∈ DiagonalProductOneGroup M, ∀ v ∈ L, D ξ v ∈ L
  P1 : P 1 = LinearMap.id
  Pm : ∀ b b', DworkFamily.MemPowersMod (M + 1) n u b → DworkFamily.MemPowersMod (M + 1) n u b' → P (b * b') = P b ∘ₗ P b'
  PermMemRankTwo : ∀ b, DworkFamily.MemPowersMod (M + 1) n u b → ∀ v ∈ L, P b v ∈ L
  PD : ∀ b, DworkFamily.MemPowersMod (M + 1) n u b → ∀ ξ ∈ DiagonalProductOneGroup M, D ξ ∘ₗ P b = P b ∘ₗ D (fun k => ξ (pm M b k))
end sys
end DworkFibreRepresentation
end DworkFamily.G
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement
noncomputable section
namespace DworkFamily.G
namespace T
def BaseFieldActsThroughSubgroup : Prop := ∀ N n u : ℕ, DworkFamily.Par₂ N n u → ∀ g ∈ Gal (DworkFamily.K0 N n u), ∃ a, DworkFamily.MemPowersMod N n u a ∧ DworkFamily.ActsOnRootsOfUnityByPow N g a
end T
end DworkFamily.G
end
end
end
section

open CategoryTheory Limits AlgebraicGeometry MvPolynomial EtaleCohomologyTheory.CoefficientVectorLinearForm CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain
open scoped Classical TensorProduct

noncomputable section
namespace DworkFamily.G
attribute [local instance] MvPolynomial.gradedAlgebra
namespace FermatDiagonalActionJacobiCount
variable {l : ℕ} [Fact l.Prime] {m M : ℕ} [NeZero m]

theorem over_ex (k : Fld) [FiniteDimensional ℚ k] (P : Ideal Zb) (hP : P.IsMaximal) :
    ∃ (w : HeightOneSpectrum (𝓞 k)) (v : UnitarySimilitudeShimura.Over k w), v.P = P := by
  haveI : NumberField k := { to_finiteDimensional := inferInstance }
  haveI : (P.under (𝓞 k)).IsMaximal := CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal P
  exact ⟨⟨P.under (𝓞 k), inferInstance, Ring.ne_bot_of_isMaximal_of_not_isField inferInstance
    (RingOfIntegers.not_isField k)⟩, ⟨P, hP, rfl⟩, rfl⟩

theorem toQ_fix {k : Fld} (w : HeightOneSpectrum (𝓞 k)) {g : G} (hg : g ∈ Gal k) :
    (g : Qb →+* Qb).comp (UnitarySimilitudeShimura.LocalizedIntegers.toQ w) = UnitarySimilitudeShimura.LocalizedIntegers.toQ w := by
  ext x
  exact hg ⟨_, (UnitarySimilitudeShimura.LocalizedIntegers.toK w x).2⟩

theorem alg_fix {k : Fld} {g : G} (hg : g ∈ Gal k) :
    (g : Qb →+* Qb).comp (algebraMap k Qb) = algebraMap k Qb := by
  ext x
  exact hg x

theorem m_unit {k : Fld} {w : HeightOneSpectrum (𝓞 k)} (v : UnitarySimilitudeShimura.Over k w) (hm : (m : Zb) ∉ v.P) :
    IsUnit (m : UnitarySimilitudeShimura.LocalizedIntegers w) := by
  have h : ((m : ℕ) : 𝓞 k) ∈ w.asIdeal.primeCompl := fun e => hm (by
    rw [v.ov] at e
    simpa using e)
  simpa using IsLocalization.map_units (M := w.asIdeal.primeCompl) (UnitarySimilitudeShimura.LocalizedIntegers w) ⟨_, h⟩

theorem subquotient_of_intertwining_equiv {V H : Type} [AddCommGroup V] [Module ℚ_[l] V] [AddCommGroup H] [Module ℚ_[l] H]
    (T : V ≃ₗ[ℚ_[l]] H) (Hs : Subgroup G) (ρ : G → Module.End ℚ_[l] V) (σ : G → Module.End ℚ_[l] H)
    (hint : ∀ g ∈ Hs, ∀ x, σ g (T x) = T (ρ g x)) {n : ℕ} (r : Rep n (Ql l)) :
    UnitarySimilitudeShimura.SubQ Hs ρ r → UnitarySimilitudeShimura.SubQ Hs σ r := by
  rintro ⟨A, π, hs, h⟩
  let L : (Ql l ⊗[ℚ_[l]] V) ≃ₗ[Ql l] (Ql l ⊗[ℚ_[l]] H) := LinearEquiv.baseChange ℚ_[l] (Ql l) V H T
  have hL : ∀ g ∈ Hs, ∀ x, (σ g).baseChange (Ql l) (L x) = L ((ρ g).baseChange (Ql l) x) := by
    intro g hg x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [L, LinearEquiv.baseChange, hint g hg]
    | add x y hx hy => simp only [map_add, hx, hy]
  refine ⟨A.map L.toLinearMap, π ∘ₗ (L.submoduleMap A).symm.toLinearMap, ?_, fun g hg x => ?_⟩
  · simpa using hs
  · obtain ⟨y, hy⟩ := (L.submoduleMap A).surjective x
    subst hy
    obtain ⟨h1, h2⟩ := h g hg y
    have e : (σ g).baseChange (Ql l) ((L.submoduleMap A y : A.map L.toLinearMap) : _) =
        L ((ρ g).baseChange (Ql l) y) := hL g hg _
    have mem : (σ g).baseChange (Ql l) ((L.submoduleMap A y : A.map L.toLinearMap) : _) ∈ A.map L.toLinearMap := by
      rw [e]; exact ⟨_, h1, rfl⟩
    refine ⟨mem, ?_⟩
    have e2 : (⟨_, mem⟩ : A.map L.toLinearMap) = L.submoduleMap A ⟨_, h1⟩ := Subtype.ext e
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, e2, h2]

variable (D : FermatVarietyData m M)

namespace FermatVarietyData
theorem smoothProper_fQ (hM : 1 ≤ M) : UnitarySimilitudeShimura.SP (M - 1) D.fQ :=
  smoothProper_fermat (Nat.pos_of_ne_zero (NeZero.ne m)) hM (by simpa using (NeZero.ne m)) D.hQ

theorem f_cont (hM : 1 ≤ M) (k : Fld) [FiniteDimensional ℚ k] (i : ℕ) (x : ((EtaleCohomologyTheory.W l)).H D.BaseChangeToQbar₂ i)
    (u : Module.Dual ℚ_[l] (((EtaleCohomologyTheory.W l)).H D.BaseChangeToQbar₂ i)) :
    ContinuousOn (fun g => u (D.galoisCohomologyAction ((EtaleCohomologyTheory.W l)) (EtaleCohomologyTheory.weilCoh l) i g x)) (Gal k) := by
  obtain ⟨t⟩ := tw_ne D (algebraMap k Qb)
  have sp : UnitarySimilitudeShimura.SP (M - 1) t.fA := smoothProper_fermat (Nat.pos_of_ne_zero (NeZero.ne m)) hM
    (by simpa using (NeZero.ne m)) t.hA
  have := (EtaleCohomologyTheory.weilCoh l).cont k t.fA (M - 1) i sp (t.Tq _ (EtaleCohomologyTheory.weilCoh l) i x)
    (u ∘ₗ (t.Tq _ (EtaleCohomologyTheory.weilCoh l) i).symm.toLinearMap)
  refine this.congr fun g hg => ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [FermatModelOver.gal_Tq_eq_Tq_galoisCohomologyAction _ _ t i g (alg_fix hg), LinearEquiv.symm_apply_apply]

theorem f_unr (hM : 1 ≤ M) (P : Ideal Zb) (k : Fld) [FiniteDimensional ℚ k] (hP : P.IsMaximal) (hl : (l : Zb) ∉ P)
    (hm : (m : Zb) ∉ P) (i : ℕ) (g : G) (hg : g ∈ Ine P ⊓ Gal k) : D.galoisCohomologyAction ((EtaleCohomologyTheory.W l)) (EtaleCohomologyTheory.weilCoh l) i g = 1 := by
  obtain ⟨w, v, rfl⟩ := over_ex k P hP
  obtain ⟨t⟩ := tw_ne D (UnitarySimilitudeShimura.LocalizedIntegers.toQ w)
  have sp : UnitarySimilitudeShimura.SP (M - 1) t.fA := smoothProper_fermat (Nat.pos_of_ne_zero (NeZero.ne m)) hM (m_unit v hm) t.hA
  have := (EtaleCohomologyTheory.weilCoh l).unr k w v t.fA (M - 1) i sp hl g hg
  ext x
  apply (t.Tq _ (EtaleCohomologyTheory.weilCoh l) i).injective
  rw [← FermatModelOver.gal_Tq_eq_Tq_galoisCohomologyAction _ _ t i g (toQ_fix w hg.2), this]
  rfl

theorem f_cris (hM : 1 ≤ M) (P : Ideal Zb) (k : Fld) [FiniteDimensional ℚ k] (hP : P.IsMaximal) (hl : (l : Zb) ∈ P)
    (hm : (m : Zb) ∉ P) (r : Rep 1 (Ol l)) (hr : IsRep (loc k P) r)
    (hs : UnitarySimilitudeShimura.SubQ (loc k P) (fun g => D.galoisCohomologyAction ((EtaleCohomologyTheory.W l)) (EtaleCohomologyTheory.weilCoh l) (M - 1) g) (gen r)) :
    TameTaylorWilesSystems.Box 1 (M - 1) k P r := by
  obtain ⟨w, v, rfl⟩ := over_ex k P hP
  obtain ⟨t⟩ := tw_ne D (UnitarySimilitudeShimura.LocalizedIntegers.toQ w)
  have sp : UnitarySimilitudeShimura.SP (M - 1) t.fA := smoothProper_fermat (Nat.pos_of_ne_zero (NeZero.ne m)) hM (m_unit v hm) t.hA
  have hC : ((EtaleCohomologyTheory.W l)).Cris := PerfectRingCohomology.cris' l _ (EtaleCohomologyTheory.weilCoh l) (EtaleCohomologyTheory.etIn l)
  have := hC k w v t.fA (M - 1) (M - 1) 1 r sp hl hr (subquotient_of_intertwining_equiv (t.Tq _ (EtaleCohomologyTheory.weilCoh l) (M - 1)) _ _ _
    (fun g hg x => FermatModelOver.gal_Tq_eq_Tq_galoisCohomologyAction _ _ t _ g (toQ_fix w (Subgroup.mem_inf.1 hg).2) x) _ hs)
  refine ⟨this.1, this.2.choose, this.2.choose_spec.1, fun j _ a ha => ?_⟩
  exact this.2.choose_spec.2 j a ha

theorem f_b (hM : 1 ≤ M) : ∃ b : ((EtaleCohomologyTheory.W l)).H D.BaseChangeToQbar₂ (M - 1) →ₗ[ℚ_[l]] ((EtaleCohomologyTheory.W l)).H D.BaseChangeToQbar₂ (M - 1) →ₗ[ℚ_[l]] ℚ_[l],
    (∀ x, (∀ y, b x y = 0) → x = 0) ∧
    (∀ ξ x y, b (D.rho ((EtaleCohomologyTheory.W l)) (EtaleCohomologyTheory.weilCoh l) (M - 1) ξ x) (D.rho ((EtaleCohomologyTheory.W l)) (EtaleCohomologyTheory.weilCoh l) (M - 1) ξ y) = b x y) ∧
    ∀ (g : G) x y, eps l g ^ (M - 1) * algebraMap ℚ_[l] (Ql l)
      (b (D.galoisCohomologyAction ((EtaleCohomologyTheory.W l)) (EtaleCohomologyTheory.weilCoh l) (M - 1) g x) (D.galoisCohomologyAction ((EtaleCohomologyTheory.W l)) (EtaleCohomologyTheory.weilCoh l) (M - 1) g y)) =
      algebraMap ℚ_[l] (Ql l) (b x y) := by
  have h2 : (M - 1) + (M - 1) = 2 * (M - 1) := by omega
  obtain ⟨b, b1, b2⟩ := EtaleCohomologyTheory.exists_pairing_pull_equivariant (l := l) (D.smoothProper_fQ hM) h2
  have sq : ∀ (g : G), IsPullback (D.gm g) D.fQ D.fQ (UnitarySimilitudeShimura.spectrumMap₂ (g : Qb →+* Qb)) := fun g => by
    have : IsIso (UnitarySimilitudeShimura.spectrumMap₂ (g : Qb →+* Qb)) := by
      refine ⟨UnitarySimilitudeShimura.spectrumMap₂ ((g⁻¹ : G) : Qb →+* Qb), ?_, ?_⟩ <;>
      · simp only [UnitarySimilitudeShimura.spectrumMap₂, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
        have e1 : ((g : Qb →+* Qb)).comp ((g⁻¹ : G) : Qb →+* Qb) = RingHom.id Qb := by ext x; simp
        have e2 : (((g⁻¹ : G) : Qb →+* Qb)).comp (g : Qb →+* Qb) = RingHom.id Qb := by ext x; simp
        simp [e1, e2]
    exact IsPullback.of_horiz_isIso ⟨D.gm_over g⟩
  refine ⟨b, b1, fun ξ x y => ?_, fun g x y => b2 g (D.gm g) (sq g) x y⟩
  have s1 : IsPullback (D.h ξ) D.fQ D.fQ (UnitarySimilitudeShimura.spectrumMap₂ ((1 : G) : Qb →+* Qb)) := by
    have e : UnitarySimilitudeShimura.spectrumMap₂ ((1 : G) : Qb →+* Qb) = 𝟙 _ := by
      have : ((1 : G) : Qb →+* Qb) = RingHom.id Qb := RingHom.ext fun _ => rfl
      rw [this]; simp [UnitarySimilitudeShimura.spectrumMap₂]
    rw [e]
    exact IsPullback.of_horiz_isIso ⟨by rw [h_over, Category.comp_id]⟩
  have := b2 1 (D.h ξ) s1 x y
  have e1 : eps l (1 : G) = 1 := by
    have e0 : AlgEquiv.toRingEquiv (1 : G) = 1 := rfl
    simp [eps, e0]
  rw [e1, one_pow, one_mul] at this
  exact (algebraMap ℚ_[l] (Ql l)).injective this
end FermatVarietyData
end FermatDiagonalActionJacobiCount
end DworkFamily.G
end
end
section

open CategoryTheory Limits AlgebraicGeometry MvPolynomial EtaleCohomologyTheory.CoefficientVectorLinearForm CharactersWithLocalConditions AutomorphyLiftingStatement TensorProduct NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace DworkFamily.G
attribute [local instance] MvPolynomial.gradedAlgebra
namespace DworkGaloisStabiliser
open DworkFibreRepresentation
variable {l : ℕ} [Fact l.Prime] {M n u : ℕ} (hM : 1 ≤ M) (j : Qb →+* Ql l)

section basic
variable {k : Fld} {c τ : Qb}
theorem k0_le (hK : DworkFamily.K0 (M + 1) n u ≤ k) (hc : c ∈ k) (ht : τ ∈ k) : k0 (M := M) n u c τ ≤ k := by
  refine sup_le hK ?_
  rw [IntermediateField.adjoin_le_iff]
  rintro x (rfl | rfl)
  · exact hc
  · exact ht

theorem gal_le {k k' : Fld} (h : k ≤ k') : Gal k' ≤ Gal k :=
  fun _ hg => mem_Gal.2 fun x hx => mem_Gal.1 hg x (h hx)

theorem fd_le {k k' : Fld} (h : k ≤ k') [FiniteDimensional ℚ k'] : FiniteDimensional ℚ k :=
  FiniteDimensional.of_injective (IntermediateField.inclusion h).toLinearMap
    (IntermediateField.inclusion h).injective

theorem smoothProper_dwork_fibre (hc : c ≠ 0) (ht : τ ^ (M + 1) ≠ c) : UnitarySimilitudeShimura.SP (M - 1) (ff hM n u c τ) := by
  have u1 : IsUnit (((M + 1 : ℕ)) : k0 (M := M) n u c τ) := IsUnit.mk0 _ (Nat.cast_ne_zero.2 (by omega))
  have u2 : IsUnit (⟨c, c_mem n u c τ⟩ : k0 (M := M) n u c τ) :=
    IsUnit.mk0 _ fun e => hc (congrArg Subtype.val e)
  have u3 : IsUnit ((⟨τ, t_mem n u c τ⟩ : k0 (M := M) n u c τ) ^ (M + 1) - ⟨c, c_mem n u c τ⟩) :=
    IsUnit.mk0 _ fun e => ht (by
      have := congrArg Subtype.val e
      simpa [sub_eq_zero] using this)
  have := hypersurfaceSmoothProjective_holds _ M (M + 1) _ _ _ hM (Nat.succ_pos _) (((dworkFormJacobianCriterion_holds _ M hM).1 _ _).1) (dwH hM _ _)
    (((dworkFormJacobianCriterion_holds _ M hM).1 _ _).2 u1 u2 u3)
  exact this

theorem fin_H (h : Hy) (hP : DworkFamily.Par (M + 1) n u) (hl : ¬ l ∣ M + 1) (hc : c ≠ 0) (ht : τ ^ (M + 1) ≠ c) (r : ℕ) :
    FiniteDimensional ℚ_[l] ((EtaleCohomologyTheory.W l).H (geometricDworkFibre hM n u c τ) r) :=
  ((EtaleCohomologyTheory.weilCoh l).fin _ _ (h.sq l c τ (iq hM n u c τ) hM hP hl hc ht (iqH hM n u c τ)).1).1 r

theorem R_eq (h : Hy) (hP : DworkFamily.Par (M + 1) n u) (hl : ¬ l ∣ M + 1) (hD : T.SmoothDworkFibreRank l hM n u j) (hc : c ≠ 0)
    (ht : τ ^ (M + 1) ≠ c) : ∃ b : Module.Basis (Fin n) (Ol l) (LL hM j n u c τ),
      ∀ g, R l hM n u j c τ g = mxB l b (FibreGaloisOperator (l := l) hM n u c τ (M - 1) g) := by
  obtain ⟨b, hb⟩ := exists_basis_fm_eq_matrix hM j h hP hl hc ht (hD c τ hc ht).1
  exact ⟨b, fun g => by rw [DworkFibreRepresentation.R, if_pos ⟨hc, ht⟩, hb]⟩

theorem fibre_galois_action_mul (h : Hy) (hP : DworkFamily.Par (M + 1) n u) {g g' : G} (hg : g ∈ Gal (k0 (M := M) n u c τ))
    (hg' : g' ∈ Gal (k0 (M := M) n u c τ)) :
    FibreGaloisOperator (l := l) hM n u c τ (M - 1) (g * g') =
      FibreGaloisOperator (l := l) hM n u c τ (M - 1) g ∘ₗ FibreGaloisOperator (l := l) hM n u c τ (M - 1) g' := by
  rw [FibreGaloisOperator, FibreGaloisOperator, FibreGaloisOperator, ← (h.pl l).2.1, ← (h.gq l hM n u c τ hP).2.1 g hg g' hg']

theorem stab (h : Hy) (hP : DworkFamily.Par (M + 1) n u) (hl : ¬ l ∣ M + 1) (hc : c ≠ 0) (ht : τ ^ (M + 1) ≠ c) {g : G}
    (hg : g ∈ Gal (k0 (M := M) n u c τ)) : Stab l (LL hM j n u c τ) (FibreGaloisOperator (l := l) hM n u c τ (M - 1) g) := by
  obtain ⟨_, _, _, _, _, h1, _⟩ := gal_act hM j h hP hl hc ht hg
  exact h1
end basic

theorem subquotient_of_stable_lattice_basis {H : Type} [AddCommGroup H] [Module ℚ_[l] H] {L : Submodule (Ol l) (Ql l ⊗[ℚ_[l]] H)} {m : ℕ}
    (b : Module.Basis (Fin m) (Ol l) L) (Hs : Subgroup G) (ρ : G → Module.End ℚ_[l] H) (r : Rep m (Ol l))
    (hli : LinearIndependent (Ql l) fun i => (b i : Ql l ⊗[ℚ_[l]] H))
    (hf : ∀ g ∈ Hs, ∀ i, (ρ g).baseChange (Ql l) (b i : Ql l ⊗[ℚ_[l]] H) =
      ∑ k, (((r g).val k i : Ol l) : Ql l) • (b k : Ql l ⊗[ℚ_[l]] H)) : UnitarySimilitudeShimura.SubQ Hs ρ (gen r) := by
  let B := Module.Basis.span hli
  have hB : ∀ i, ((B i : _) : Ql l ⊗[ℚ_[l]] H) = b i := fun i => by
    rw [show B i = _ from Module.Basis.span_apply hli i]
  refine ⟨Submodule.span (Ql l) (Set.range fun i => (b i : Ql l ⊗[ℚ_[l]] H)), B.equivFun.toLinearMap,
    B.equivFun.surjective, fun g hg x => ?_⟩
  have hx : (x : Ql l ⊗[ℚ_[l]] H) = ∑ i, B.equivFun x i • (b i : Ql l ⊗[ℚ_[l]] H) := by
    have := congrArg Subtype.val (B.sum_equivFun x)
    simp only [Submodule.coe_sum, Submodule.coe_smul, hB] at this
    exact this.symm
  have e : (ρ g).baseChange (Ql l) x =
      ∑ k, ((gen r g).val.mulVec (B.equivFun x) k) • (b k : Ql l ⊗[ℚ_[l]] H) := by
    conv_lhs => rw [hx]
    simp only [map_sum, map_smul, hf g hg, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_smul]
    congr 1
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_comm]
    rfl
  have mem : (ρ g).baseChange (Ql l) x ∈ Submodule.span (Ql l) (Set.range fun i => (b i : Ql l ⊗[ℚ_[l]] H)) := by
    rw [e]
    exact sum_mem fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  refine ⟨mem, ?_⟩
  have e2 : (⟨_, mem⟩ : Submodule.span (Ql l) (Set.range fun i => (b i : Ql l ⊗[ℚ_[l]] H))) =
      B.equivFun.symm ((gen r g).val.mulVec (B.equivFun x)) := by
    apply Subtype.ext
    rw [Module.Basis.equivFun_symm_apply]
    simp only [Submodule.coe_sum, Submodule.coe_smul, hB]
    exact e
  rw [e2]
  exact LinearEquiv.apply_symm_apply _ _

def pe {X Y : Scheme.{0}} (e : X ⟶ Y) [IsIso e] (i : ℕ) : (EtaleCohomologyTheory.W l).H Y i ≃ₗ[ℚ_[l]] (EtaleCohomologyTheory.W l).H X i :=
  LinearEquiv.ofLinearMap ((EtaleCohomologyTheory.W l).pull e i) ((EtaleCohomologyTheory.W l).pull (inv e) i)
    (by rw [← (EtaleCohomologyTheory.weilCoh l).pull_comp, IsIso.hom_inv_id, (EtaleCohomologyTheory.weilCoh l).pull_id])
    (by rw [← (EtaleCohomologyTheory.weilCoh l).pull_comp, IsIso.inv_hom_id, (EtaleCohomologyTheory.weilCoh l).pull_id])

theorem pull_sq {X Y : Scheme.{0}} {e : X ⟶ Y} {a : X ⟶ X} {b : Y ⟶ Y} (s : a ≫ e = e ≫ b) (i : ℕ)
    (x : (EtaleCohomologyTheory.W l).H Y i) : (EtaleCohomologyTheory.W l).pull a i ((EtaleCohomologyTheory.W l).pull e i x) = (EtaleCohomologyTheory.W l).pull e i ((EtaleCohomologyTheory.W l).pull b i x) := by
  have := congrArg (fun t => (EtaleCohomologyTheory.W l).pull t i x) s
  simpa only [(EtaleCohomologyTheory.weilCoh l).pull_comp, LinearMap.comp_apply] using this
end DworkGaloisStabiliser
end DworkFamily.G
end
end
section

open CategoryTheory Limits AlgebraicGeometry MvPolynomial EtaleCohomologyTheory.CoefficientVectorLinearForm CharactersWithLocalConditions AutomorphyLiftingStatement TensorProduct NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace DworkFamily.G
attribute [local instance] MvPolynomial.gradedAlgebra
open DworkFibreRepresentation DworkGaloisStabiliser
variable {l : ℕ} [Fact l.Prime] {M n u : ℕ} (hM : 1 ≤ M) (j : Qb →+* Ql l)

theorem DworkGaloisStabiliser.good_ne {P : Ideal Zb} {c τ : Qb} {cb τb : Zb ⧸ P} (hG : DworkFamily.Good (M + 1) P c τ cb τb) :
    c ≠ 0 ∧ τ ^ (M + 1) ≠ c := by
  obtain ⟨c', τ', rfl, rfl, h1, h2, -, -⟩ := hG
  refine ⟨fun e => h1 ?_, fun e => h2 ?_⟩
  · have : c' = 0 := Subtype.ext e
    rw [this]
    exact P.zero_mem
  · have : τ' ^ (M + 1) - c' = 0 := sub_eq_zero.2 (Subtype.ext ((map_pow (algebraMap Zb Qb) τ' (M + 1)).trans e))
    rw [this]
    exact P.zero_mem

theorem f_rep (h : Hy) (hP : DworkFamily.Par (M + 1) n u) (hl : ¬ l ∣ M + 1) (hD : T.SmoothDworkFibreRank l hM n u j) :
    T.DworkFibreIsRep l hM n u j := by
  intro k c τ hfd hK hc hτ hc0 ht
  have := hfd
  have hk := k0_le (M := M) (n := n) (u := u) hK hc hτ
  have hsub := gal_le hk
  have : FiniteDimensional ℚ (k0 (M := M) n u c τ) := fd_le hk
  have := fin_H (l := l) hM h hP hl hc0 ht (M - 1)
  obtain ⟨b, hb⟩ := R_eq hM j h hP hl hD hc0 ht
  refine ⟨fun a ha a' ha' => ?_, ?_⟩
  · rw [hb, hb, hb, fibre_galois_action_mul hM h hP (hsub ha) (hsub ha')]
    exact (h.l4 l b b).1 _ _ (stab hM j h hP hl hc0 ht (hsub ha)) (stab hM j h hP hl hc0 ht (hsub ha'))
  · have key := h.l5 l (H := (EtaleCohomologyTheory.W l).H (geometricDworkFibre hM n u c τ) (M - 1)) (Gal (k0 (M := M) n u c τ) : Set G)
      (fun g => (EtaleCohomologyTheory.W l).pull (gm hM n u c τ g) (M - 1)) (LL hM j n u c τ) b
      ((symmetrisedLatticeFree_holds l j (sys hM h hP hl hc0 ht (M - 1))).2 b).1
      (fun g hg => stab hM j h hP hl hc0 ht hg)
      (fun x v => (continuous_algebraMap ℚ_[l] (Ql l)).comp_continuousOn
        ((EtaleCohomologyTheory.weilCoh l).cont _ (ff hM n u c τ) (M - 1) (M - 1) (smoothProper_dwork_fibre hM hc0 ht) x v))
    refine (key.mono hsub).congr fun g _ => ?_
    show (Matrix.GeneralLinearGroup.map _ (DworkFibreRepresentation.R l hM n u j c τ g)).val = _
    rw [hb]
    rfl

theorem f_unr (h : Hy) (hP : DworkFamily.Par (M + 1) n u) (hl : ¬ l ∣ M + 1) (hD : T.SmoothDworkFibreRank l hM n u j) :
    T.DworkFibreUnramified l hM n u j := by
  intro k c τ P cb τb hfd hK hc hτ hPm hlP hN hG g hg
  have := hfd
  obtain ⟨hc0, ht⟩ := good_ne hG
  obtain ⟨b, hb⟩ := R_eq hM j h hP hl hD hc0 ht
  obtain ⟨w, v, X', i', c', τ', e, rfl, -, -, -, -, -, -, sp, hiso, hgal, -⟩ :=
    dwork_integral_model hM n u k c τ P cb τb hK hc hτ hPm hN hG
  have := hiso
  have h1 := (EtaleCohomologyTheory.weilCoh l).unr k w v _ (M - 1) (M - 1) sp hlP g hg
  have h2 : (EtaleCohomologyTheory.W l).pull (gm hM n u c τ g) (M - 1) = LinearMap.id := by
    refine LinearMap.ext fun x => ?_
    apply (pe (l := l) e (M - 1)).injective
    have h3 := pull_sq (l := l) (hgal g hg.2) (M - 1) x
    have h4 : (EtaleCohomologyTheory.W l).pull (UnitarySimilitudeShimura.galMap (i' ≫ ProjSpace.π (UnitarySimilitudeShimura.LocalizedIntegers w) M) (UnitarySimilitudeShimura.LocalizedIntegers.toQ w) (g : Qb →+* Qb)) (M - 1) = 1 := h1
    rw [h4] at h3
    exact h3.symm
  have h5 : FibreGaloisOperator (l := l) hM n u c τ (M - 1) g = LinearMap.id := by
    rw [FibreGaloisOperator, pb, h2, LinearMap.baseChange_id]
  rw [hb, h5]
  exact (h.l4 l b b).2.1

theorem f_cris (h : Hy) (hP : DworkFamily.Par (M + 1) n u) (hl : ¬ l ∣ M + 1) (hD : T.SmoothDworkFibreRank l hM n u j) :
    T.DworkFibreCrystalline l hM n u j := by
  intro k c τ P cb τb hfd hK hc hτ hPm hlP hN hG
  have := hfd
  obtain ⟨hc0, ht⟩ := good_ne hG
  obtain ⟨b, hb⟩ := R_eq hM j h hP hl hD hc0 ht
  have hsub := gal_le (k0_le (M := M) (n := n) (u := u) hK hc hτ)
  have hR := f_rep hM j h hP hl hD k c τ hfd hK hc hτ hc0 ht
  obtain ⟨w, v, X', i', c', τ', e, rfl, -, -, -, -, -, -, sp, hiso, hgal, -⟩ :=
    dwork_integral_model hM n u k c τ P cb τb hK hc hτ hPm hN hG
  have := hiso
  have hl' : loc k v.P ≤ Gal k := inf_le_right
  have hC : (EtaleCohomologyTheory.W l).Cris := PerfectRingCohomology.cris' l _ (EtaleCohomologyTheory.weilCoh l) (EtaleCohomologyTheory.etIn l)
  have s0 : UnitarySimilitudeShimura.SubQ (loc k v.P) (fun g => (EtaleCohomologyTheory.W l).pull (gm hM n u c τ g) (M - 1))
      (gen (DworkFibreRepresentation.R l hM n u j c τ)) :=
    subquotient_of_stable_lattice_basis b _ _ _ ((symmetrisedLatticeFree_holds l j (sys hM h hP hl hc0 ht (M - 1))).2 b).1 fun g hg i => by
      rw [hb g]
      exact (h.l4 l b b).2.2.1 _ (stab hM j h hP hl hc0 ht (hsub (hl' hg))) i
  have s1 := FermatDiagonalActionJacobiCount.subquotient_of_intertwining_equiv (pe (l := l) e (M - 1)) _ _
    ((EtaleCohomologyTheory.W l).gal (i' ≫ ProjSpace.π (UnitarySimilitudeShimura.LocalizedIntegers w) M) (UnitarySimilitudeShimura.LocalizedIntegers.toQ w) (M - 1))
    (fun g hg x => pull_sq (hgal g (hl' hg)) (M - 1) x) _ s0
  have := hC k w v _ (M - 1) (M - 1) n _ sp hlP
    ⟨fun x hx y hy => hR.1 x (hl' hx) y (hl' hy), hR.2.mono hl'⟩ s1
  have e2 : M + 1 - 2 = M - 1 := by omega
  rw [e2]
  exact ⟨this.1, this.2.choose, this.2.choose_spec.1, fun j' _ a ha => this.2.choose_spec.2 j' a ha⟩

theorem f_rat (h : Hy) (hP : DworkFamily.Par (M + 1) n u) (hl : ¬ l ∣ M + 1) (hD : T.SmoothDworkFibreRank l hM n u j) :
    T.DworkFibreRational l hM n u j := by
  intro k c τ hfd hK hc hτ hc0 ht g hg f hf
  have := hfd
  obtain ⟨b, hb⟩ := R_eq hM j h hP hl hD hc0 ht
  have hg0 := gal_le (k0_le (M := M) (n := n) (u := u) hK hc hτ) hg
  have hi := inv_mem hg0
  have hG := h.gq l hM n u c τ hP
  obtain ⟨s, s', hs, e, hO, -, -⟩ := gal_act hM j h hP hl hc0 ht hg0
  have hO' := actsOnRootsOfUnityByPow_inv hO e (show 1 < M + 1 by omega)
  have c1 : (EtaleCohomologyTheory.W l).pull (gm hM n u c τ g) (M - 1) * (EtaleCohomologyTheory.W l).pull (gm hM n u c τ g⁻¹) (M - 1) = 1 := by
    rw [Module.End.mul_eq_comp, ← (EtaleCohomologyTheory.weilCoh l).pull_comp, ← hG.2.1 g hg0 _ hi, mul_inv_cancel, hG.2.2.1,
      (EtaleCohomologyTheory.weilCoh l).pull_id]
    rfl
  have c2 : (EtaleCohomologyTheory.W l).pull (gm hM n u c τ g⁻¹) (M - 1) * (EtaleCohomologyTheory.W l).pull (gm hM n u c τ g) (M - 1) = 1 := by
    rw [Module.End.mul_eq_comp, ← (EtaleCohomologyTheory.weilCoh l).pull_comp, ← hG.2.1 _ hi g hg0, inv_mul_cancel, hG.2.2.1,
      (EtaleCohomologyTheory.weilCoh l).pull_id]
    rfl
  have key := DworkRationalTraces.reducedTraceCyclotomic_of_autTrace h.l3 l (H := (EtaleCohomologyTheory.W l).H (geometricDworkFibre hM n u c τ) (M - 1)) (L := Lat l _ (M - 1))
    (fun ξ => (EtaleCohomologyTheory.W l).pull ((fA hM n u c τ).h ξ) (M - 1)) (fun a => (EtaleCohomologyTheory.W l).pull ((fA hM n u c τ).p a) (M - 1))
    j s s' _ _ b f (sys hM h hP hl hc0 ht (M - 1)) hs e (hG.2.2.2 g hg0 s hO (M - 1)) (hG.2.2.2 _ hi s' hO' (M - 1))
    c1 c2 (fun v hv => (h.pl l).2.2 _ _ v hv) (fun v hv => (h.pl l).2.2 _ _ v hv) hf
  have e2 : (red (DworkFibreRepresentation.R l hM n u j c τ) g).val =
      (mxB l b (((EtaleCohomologyTheory.W l).pull (gm hM n u c τ g) (M - 1)).baseChange (Ql l))).val.map
        (IsLocalRing.residue (Ol l)) := by
    show (Matrix.GeneralLinearGroup.map _ (DworkFibreRepresentation.R l hM n u j c τ g)).val = _
    rw [hb]
    rfl
  rw [e2]
  exact key
end DworkFamily.G
end
end
section
set_option linter.unusedSectionVars false
section
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial
open scoped NumberField
noncomputable section
namespace DworkFamily.G
namespace BaseFieldRootsOfUnity
theorem base_field_acts_through_subgroup : T.BaseFieldActsThroughSubgroup := by
  intro N n u hp g hg
  have h0 : 0 < N := by have := hp.three; omega
  have hn0 := hp.np.ne_zero
  have hun : (u : ZMod N) ^ n = 1 := by
    rw [← hp.ord]; exact pow_orderOf_eq_one _
  have hu : Nat.Coprime u N := (ZMod.isUnit_iff_coprime u N).1 (IsUnit.of_pow_eq_one hun hn0)
  obtain ⟨τ, hτ⟩ := exists_tau h0 hu
  have hfd := fd_cyc h0
  have hnor := normal_cyc N
  have hgal : IsGalois ℚ (AutomorphyLiftingStatement.cyc N) := {}
  let τL := τ.restrictNormal (AutomorphyLiftingStatement.cyc N)
  let σ := g.restrictNormal (AutomorphyLiftingStatement.cyc N)
  have hτL : ∀ (j : ℕ) (x : AutomorphyLiftingStatement.cyc N), (((τL ^ j) x : AutomorphyLiftingStatement.cyc N) : Qb) = (τ ^ j) (x : Qb) := by
    intro j x
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ', AlgEquiv.mul_apply, pow_succ', AlgEquiv.mul_apply, ← ih]
      exact AlgEquiv.restrictNormal_commutes τ (AutomorphyLiftingStatement.cyc N) _
  have hσ : σ ∈ Subgroup.zpowers τL := by
    rw [← IntermediateField.fixingSubgroup_fixedField (Subgroup.zpowers τL)]
    refine (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => ?_
    have h1 : τL x = x :=
      (IntermediateField.mem_fixedField_iff _ _).1 hx τL (Subgroup.mem_zpowers _)
    have h3 : ∀ j : ℕ, (τ ^ j) (x : Qb) = x := fun j => by
      rw [← hτL j x]
      congr 1
      induction j with
      | zero => simp
      | succ j ih => rw [pow_succ, AlgEquiv.mul_apply, h1, ih]
    have h4 : tr τ n (x : Qb) = (n : ℚ) • (x : Qb) := by
      rw [tr_apply, Finset.sum_congr rfl fun j _ => h3 j]
      simp [Nat.cast_smul_eq_nsmul]
    have h5 : (x : Qb) ∈ DworkFamily.K0 N n u := by
      have h6 := tr_mem (n := n) hτ (span_cyc x.2)
      rw [h4] at h6
      have h7 := SMulMemClass.smul_mem ((n : ℚ)⁻¹) h6
      rwa [smul_smul, inv_mul_cancel₀ (by exact_mod_cast hn0), one_smul] at h7
    refine Subtype.ext ?_
    exact (AlgEquiv.restrictNormal_commutes g (AutomorphyLiftingStatement.cyc N) x).trans (mem_Gal.1 hg _ h5)
  rw [← mem_powers_iff_mem_zpowers] at hσ
  obtain ⟨m, hm⟩ := hσ
  refine ⟨(u : ZMod N) ^ (m % n), ⟨m % n, Nat.mod_lt _ hp.np.pos, rfl⟩, fun z hz => ?_⟩
  have hzL : z ∈ AutomorphyLiftingStatement.cyc N := IntermediateField.subset_adjoin _ _ hz
  have e : g z = z ^ (u ^ m) := by
    have h1 := hτL m ⟨z, hzL⟩
    have h2 : τL ^ m = σ := hm
    rw [h2] at h1
    have h3 : (τ ^ m) z = z ^ (u ^ m) := tau_pow hτ m hz
    exact (AlgEquiv.restrictNormal_commutes g (AutomorphyLiftingStatement.cyc N) ⟨z, hzL⟩).symm.trans (h1.trans h3)
  rw [e]
  have : NeZero N := ⟨h0.ne'⟩
  refine pow_congr hz ((ZMod.natCast_eq_natCast_iff _ _ N).1 ?_)
  have h8 := pow_mod_orderOf (u : ZMod N) m
  rw [hp.ord] at h8
  rw [ZMod.natCast_zmod_val, h8, Nat.cast_pow]
end BaseFieldRootsOfUnity
end DworkFamily.G
end
end
section
noncomputable section
namespace DworkFamily.G
theorem base_field_acts_through_subgroup : T.BaseFieldActsThroughSubgroup := BaseFieldRootsOfUnity.base_field_acts_through_subgroup
end DworkFamily.G
end
end
end
