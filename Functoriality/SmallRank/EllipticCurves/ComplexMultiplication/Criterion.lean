import Functoriality.SmallRank.EllipticCurves.ComplexMultiplication.Reduction
import ForMathlib.Compatibility.MemLp
import Functoriality.SmallRank.EllipticCurves.TateModule.Main
import Functoriality.SmallRank.EllipticCurves.TateModule.TorsionFields
import Functoriality.SmallRank.EllipticCurves.ComplexMultiplication.RationalEndomorphisms
import Functoriality.SmallRank.EllipticCurves.TateModule.PointMapAdditivity
import Functoriality.SmallRank.EllipticCurves.TateModule.FormalGroup
import Functoriality.SmallRank.EllipticCurves.TateModule.Degree
import Functoriality.SmallRank.EllipticCurves.TateModule.ParallelogramLaw
import Functoriality.SmallRank.EllipticCurves.TateModule.KernelBound
import Functoriality.SmallRank.EllipticCurves.ComplexMultiplication.OrdinaryPlaces
section
open WeierstrassCurve CharactersWithLocalConditions AutomorphyLiftingStatement NumberField EllipticTateModule
open scoped Classical
noncomputable section
namespace TotallyRealModularity.X.F

lemma sq_of_ker (W : WeierstrassCurve Qb) (hW : W.Δ ≠ 0) (C : Finset (Pt W)) (n : ℤ)
    (hC : ∀ P, P ∈ C ↔ n • P = 0) : IsSquare C.card := by
  by_cases hn : n = 0
  · exfalso
    subst hn
    obtain ⟨-, hf, hc⟩ := L.n1 Qb W (C.card + 1) hW (by omega)
    have hc' := hc (Nat.cast_ne_zero.2 (by omega))
    have hi : Function.Injective (fun x : {P : Pt W // (C.card + 1) • P = 0} =>
        (⟨x.1, (hC _).2 (by simp)⟩ : C)) := fun a b h => Subtype.ext (congrArg (fun z : C => z.1) h)
    have := Nat.card_le_card_of_injective _ hi
    simp only [Nat.card_eq_fintype_card, Fintype.card_coe] at this
    nlinarith
  · have hm : n.natAbs ≠ 0 := by simpa using hn
    have key : ∀ P : Pt W, n.natAbs • P = 0 ↔ P ∈ C := fun P => by
      rw [hC]
      obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg <;> simp
    obtain ⟨-, hf, hc⟩ := L.n1 Qb W n.natAbs hW hm
    have hc' := hc (Nat.cast_ne_zero.2 hm)
    refine ⟨n.natAbs, ?_⟩
    rw [← pow_two, ← hc', Nat.card_congr (Equiv.subtypeEquivRight key)]
    simp

theorem cmCriterionAlgClosureOfInputs_holds₂ : CMCriterionAlgClosureOfInputs := by
  intro hR hL hT k W hO hD
  obtain ⟨N, hodd, hsq, hr⟩ := hR k W hO hD
  obtain ⟨f, C, Q, κ, r, e, hc, hk, hx⟩ := hL W N hO.ne hodd hr
  refine ⟨f, hT Qb W f C Q κ r e two_ne_zero hk hx, fun n => ?_⟩
  by_contra! h
  exact hsq (hc ▸ sq_of_ker W hO.ne C n fun P => by rw [hk, h])

variable {K L : Type} [Field K] [Field L]

end TotallyRealModularity.X.F
end
end
section
open WeierstrassCurve CharactersWithLocalConditions AutomorphyLiftingStatement NumberField EllipticTateModule IsDedekindDomain
open scoped Pointwise
noncomputable section
namespace TotallyRealModularity.X.F

section
variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]

lemma quad (h2 : Module.finrank F K = 2) : IsGalois F K := by
  have : Algebra.IsQuadraticExtension F K := ⟨h2⟩
  infer_instance

lemma only (h2 : Module.finrank F K = 2) (c : K ≃ₐ[F] K) (hc : c ≠ 1) (g : K ≃ₐ[F] K) : g = 1 ∨ g = c := by
  have := quad h2
  have hf : Module.Finite F K := Module.finite_of_finrank_pos (by omega)
  have h : Nat.card (K ≃ₐ[F] K) = 2 := by rw [IsGalois.card_aut_eq_finrank, h2]
  obtain ⟨y, -, hy⟩ := (Nat.card_eq_two_iff' (1 : K ≃ₐ[F] K)).1 h
  by_cases hg : g = 1
  · exact .inl hg
  · exact .inr ((hy g hg).trans (hy c hc).symm)

end

section
variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]

lemma exV (σ : F →+* Qb) (P : Ideal Zb) [hP : P.IsMaximal] :
    ∃ v : HeightOneSpectrum (𝓞 F), v.asIdeal = P.comap (RingOfIntegers.mapRingHom σ) := by
  have h1 : (P.comap (algebraMap ℤ Zb)).IsMaximal := CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal P
  have h2 : P.comap (algebraMap ℤ Zb) ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField h1 Int.not_isField
  obtain ⟨m, hm, hm0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h2
  refine ⟨⟨_, Ideal.comap_isPrime _ _, fun e => hm0 ?_⟩, rfl⟩
  have : (m : 𝓞 F) ∈ P.comap (RingOfIntegers.mapRingHom σ) := by
    simpa [Ideal.mem_comap] using hm
  rw [e, Ideal.mem_bot] at this
  exact_mod_cast this

lemma rel (σ : F →+* Qb) (σ' : K →+* Qb) (hσ : ∀ x, σ' (algebraMap F K x) = σ x) (k K' : Fld)
    (hk : ∀ x, x ∈ k ↔ ∃ y, σ y = x) (hK : ∀ x, x ∈ K' ↔ ∃ y, σ' y = x) (h2 : Module.finrank F K = 2) :
    k ≤ K' ∧ k.relfinrank K' = 2 := by
  have hle : k ≤ K' := fun x hx => by
    obtain ⟨y, rfl⟩ := (hk x).1 hx
    exact (hK _).2 ⟨_, hσ y⟩
  refine ⟨hle, ?_⟩
  rw [IntermediateField.relfinrank_eq_finrank_of_le hle, ← h2]
  let i : F ≃+* k := RingEquiv.ofBijective (σ.codRestrict k fun x => (hk _).2 ⟨x, rfl⟩)
    ⟨fun a b h => σ.injective (congrArg Subtype.val h), fun ⟨x, hx⟩ => by
      obtain ⟨y, rfl⟩ := (hk x).1 hx
      exact ⟨y, rfl⟩⟩
  let j : K ≃+* IntermediateField.extendScalars hle := RingEquiv.ofBijective
    (σ'.codRestrict (IntermediateField.extendScalars hle) fun x =>
      (IntermediateField.mem_extendScalars hle).2 ((hK _).2 ⟨x, rfl⟩))
    ⟨fun a b h => σ'.injective (congrArg Subtype.val h), fun ⟨x, hx⟩ => by
      obtain ⟨y, rfl⟩ := (hK x).1 ((IntermediateField.mem_extendScalars hle).1 hx)
      exact ⟨y, rfl⟩⟩
  exact (Algebra.finrank_eq_of_equiv_equiv i j (RingHom.ext fun x => Subtype.ext (hσ x).symm)).symm

end

end TotallyRealModularity.X.F
end
end
section
open WeierstrassCurve CharactersWithLocalConditions AutomorphyLiftingStatement NumberField EllipticTateModule
noncomputable section
namespace TotallyRealModularity.X

theorem cmCriterionAlgClosureOfInputs_holds : CMCriterionAlgClosureOfInputs := F.cmCriterionAlgClosureOfInputs_holds₂
end TotallyRealModularity.X
end
end
section
open WeierstrassCurve EllipticTateModule
noncomputable section
namespace TotallyRealModularity.X

theorem ker : KernelDivisorComparison := by
  intro K _ _ W D φ γ m C hΔ h2 hm hC ho hev hdg
  have hG := EllipticTateModule.fg
  have hP := EllipticTateModule.pointMap_additivity_holds
  have hL := EllipticTateModule.loc
  have hR := EllipticTateModule.t_red hG
  have hD := EllipticTateModule.deg hP hL hR
  have h1 := EllipticTateModule.n1 hP hG hR EllipticTateModule.kernelBound_places_statement_holds hD
  exact ⟨hC, fun Q hQ => TotallyRealModularity.X.K.kx D hP hL hG hR hD h1 hΔ φ γ m hm C hC hev hdg Q hQ,
    TotallyRealModularity.X.K.ky D hP hL hG hR hD h1 hΔ φ γ m hm C hC hev hdg h2 ho⟩

end TotallyRealModularity.X
end
end
section
open WeierstrassCurve EllipticTateModule
open scoped Classical
noncomputable section
namespace TotallyRealModularity.X
namespace E

lemma quot {A : Type*} [AddCommGroup A] (f : A →+ A) (s N : ℕ) (h0 : s ≠ 0)
    (hs : ∀ Q : A, ∃ P, s • P = Q) (hk : ∀ P, s • P = 0 → f P = 0)
    (hf : Finite {P // f P = 0}) (hc : Nat.card {P // f P = 0} = s ^ 2 * N)
    (hc' : Nat.card {P : A // s • P = 0} = s ^ 2) :
    ∃ (γ : A →+ A) (C : Finset A), (∀ P, γ (s • P) = f P) ∧ (∀ P, P ∈ C ↔ γ P = 0) ∧ C.card = N := by
  choose t ht using hs
  have key : ∀ P, f (t (s • P)) = f P := fun P => by
    have : f (t (s • P) - P) = 0 := hk _ (by rw [smul_sub, ht, sub_self])
    rwa [map_sub, sub_eq_zero] at this
  let γ : A →+ A := AddMonoidHom.mk' (fun Q => f (t Q)) (fun Q R => by
    have : f (t (Q + R) - t Q - t R) = 0 := hk _ (by
      rw [smul_sub, smul_sub, ht, ht, ht]
      abel)
    rw [map_sub, map_sub, sub_sub, sub_eq_zero] at this
    exact this)
  have hγ : ∀ P, γ (s • P) = f P := key
  have fin : Finite {Q // γ Q = 0} :=
    Finite.of_surjective (fun x : {P // f P = 0} => (⟨s • x.1, by rw [hγ]; exact x.2⟩ : {Q // γ Q = 0}))
      (fun ⟨Q, hQ⟩ => ⟨⟨t Q, by rw [← hγ, ht]; exact hQ⟩, Subtype.ext (ht Q)⟩)
  have hfin : {Q | γ Q = 0}.Finite := Set.finite_coe_iff.1 fin
  refine ⟨γ, hfin.toFinset, hγ, fun P => by simp, ?_⟩
  rw [← Set.ncard_eq_toFinset_card _ hfin, ← Nat.card_coe_set_eq]
  let S : A →+ A := s • AddMonoidHom.id A
  have hS : Function.Surjective S := fun Q => ⟨t Q, by simpa [S] using ht Q⟩
  have kk := ParallelogramDegreeForm.card_comp γ S hS
  have e1 : Nat.card {P // γ (S P) = 0} = s ^ 2 * N := by
    rw [← hc]
    exact Nat.card_congr (Equiv.subtypeEquivRight (fun P => by
      have : S P = s • P := by simp [S]
      rw [this, hγ]))
  have e3 : Nat.card {P // S P = 0} = s ^ 2 := by
    rw [← hc']
    exact Nat.card_congr (Equiv.subtypeEquivRight (fun P => by simp [S]))
  rw [e1, e3, mul_comm] at kk
  exact (Nat.eq_of_mul_eq_mul_right (pow_pos (Nat.pos_of_ne_zero h0) 2) kk).symm

theorem frob' {K : Type} [Field K] (p f q : ℕ) [CharP K p] (W : WeierstrassCurve K)
    (F : K →+* K) (D : CurveFunctionField W) (hp : p.Prime) (hf : 0 < f) (hq : q = p ^ f) (hF : ∀ x, F x = x ^ q)
    (hW : W.map F = W) (hΔ : W.Δ ≠ 0) :
    ∃ G₀ : Pt W →+ Pt W, (∀ P, G₀ P = pm W W F P) ∧ ∀ m n : ℤ, ∃ φ : Pt (W.map D.j),
      (∀ i, D.ev i φ = m • D.ev i D.g + n • G₀ (D.ev i D.g)) ∧
      D.dg φ = 2 * (m ^ 2 + T.trF W q * m * n + q * n ^ 2) ∧
      ((m : K) ≠ 0 → D.dg φ = 2 * Nat.card {P // m • P + n • G₀ P = 0} ∧
        Finite {P // m • P + n • G₀ P = 0} ∧ Function.Surjective (fun P => m • P + n • G₀ P)) := by
  have H := ParallelogramDegreeForm.hy EllipticTateModule.pointMap_additivity_holds (EllipticTateModule.t_red EllipticTateModule.fg) (EllipticTateModule.deg EllipticTateModule.pointMap_additivity_holds EllipticTateModule.loc (EllipticTateModule.t_red EllipticTateModule.fg)) D hΔ
  have : Fact p.Prime := ⟨hp⟩
  have : CharP D.L p := charP_of_injective_ringHom D.j.injective p
  let σ : D.L →+* D.L := iterateFrobenius D.L p f
  have hσ : ∀ x, σ x = x ^ q := fun x => by rw [hq]; exact iterateFrobenius_def _ _ _
  have h1 : 1 < q := by
    rw [hq]
    exact Nat.one_lt_pow hf.ne' hp.one_lt
  obtain ⟨G, G₀, e, hc, ht, hi, hd⟩ := ParallelogramDegreeForm.frob EllipticTateModule.pointMap_additivity_holds H σ F q hσ hF h1 hW
  have hFf : (⇑F : K → K) = (· ^ q) := funext hF
  have ha' : T.trF W q = q + 1 - Nat.card {P // G₀ P = P} := by
    rw [T.trF, ← hFf]
    simp only [e]
  obtain ⟨-, r2⟩ := ParallelogramDegreeForm.frobenius_charEq_and_degree_eq H EllipticTateModule.fg hc ht hi q hd _ ha'
  refine ⟨G₀, e, fun m n => ⟨m • D.g + n • G D.g, fun i => ?_, r2 m n, fun hm => ?_⟩⟩
  · have := (((ParallelogramDegreeForm.InducedConstantPointHom.id (D := D)).smul H m).add H (hc.smul H n)).ev i D.g
    simpa using this
  · obtain ⟨a, b, -, c⟩ := H.finite_ker_and_surjective_smul_add EllipticTateModule.fg hc ht hm n (H.contractsInvX_zsmul EllipticTateModule.fg ht _)
    exact ⟨a, b, c⟩

end E

theorem endOf (hK : KernelDivisorComparison) : FrobeniusQuotientEndomorphism := by
  intro K _ _ p _ W F m n s N hp hp2 hF hW hΔ hps hN hk hq
  obtain ⟨D⟩ := EllipticTateModule.kernelBound_places_statement_holds K W hΔ
  obtain ⟨G₀, e, h⟩ := E.frob' p 1 p W F D hp one_pos (pow_one p).symm hF hW hΔ
  obtain ⟨φ, h1, h2, h3⟩ := h m n
  have hs : s ≠ 0 := fun h => hps (by simp [h])
  have hsK : (s : K) ≠ 0 := fun h => hps (((CharP.cast_eq_zero_iff K p s).1 h).mul_right N)
  have h2K : (2 : K) ≠ 0 := fun h => hp2 (by
    have : p ∣ 2 := (CharP.cast_eq_zero_iff K p 2).1 (by exact_mod_cast h)
    exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 this)
  have hm : (m : K) ≠ 0 := fun h => hps (by
    obtain ⟨c, rfl⟩ := (CharP.intCast_eq_zero_iff K p m).1 h
    have : (p : ℤ) ∣ ((s ^ 2 * N : ℕ) : ℤ) :=
      ⟨p * c ^ 2 + T.trF W p * c * n + n ^ 2, by push_cast; rw [← hk]; ring⟩
    rcases (Nat.Prime.dvd_mul hp).1 (Int.natCast_dvd_natCast.1 this) with h | h
    · exact (hp.dvd_of_dvd_pow h).mul_right N
    · exact h.mul_left s)
  obtain ⟨c1, c2, c3⟩ := h3 hm
  let f₀ : Pt W →+ Pt W := m • AddMonoidHom.id _ + n • G₀
  have hf₀ : ∀ P, f₀ P = m • P + n • G₀ P := fun P => by simp [f₀]
  have hcard : Nat.card {P // f₀ P = 0} = s ^ 2 * N := by
    have e1 : Nat.card {P // f₀ P = 0} = Nat.card {P // m • P + n • G₀ P = 0} :=
      Nat.card_congr (Equiv.subtypeEquivRight (fun P => by rw [hf₀]))
    rw [e1]
    have : (Nat.card {P // m • P + n • G₀ P = 0} : ℤ) = s ^ 2 * N := by
      rw [← hk]
      linarith
    exact_mod_cast this
  have hfin : Finite {P // f₀ P = 0} :=
    Finite.of_equiv _ (Equiv.subtypeEquivRight (fun P => by rw [hf₀]))
  obtain ⟨ns, -, nc⟩ := EllipticTateModule.n1 EllipticTateModule.pointMap_additivity_holds EllipticTateModule.fg (EllipticTateModule.t_red EllipticTateModule.fg) EllipticTateModule.kernelBound_places_statement_holds
    (EllipticTateModule.deg EllipticTateModule.pointMap_additivity_holds EllipticTateModule.loc (EllipticTateModule.t_red EllipticTateModule.fg)) K W s hΔ hs
  obtain ⟨γ, C, hγ, hC, hcC⟩ := E.quot f₀ s N hs ns
    (fun P hP => by rw [hf₀, e]; exact hq P hP) hfin hcard (nc hsK)
  refine ⟨γ, C, hcC, hK K W D φ γ s C hΔ h2K hsK hC (hcC ▸ hN) (fun i => ?_) ?_⟩
  · rw [h1, hγ, hf₀]
  · rw [h2, hk, hcC]

end TotallyRealModularity.X
end
end
