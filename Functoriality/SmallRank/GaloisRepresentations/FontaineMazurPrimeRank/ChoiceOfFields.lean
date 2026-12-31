import Functoriality.SmallRank.GaloisRepresentations.FontaineMazurPrimeRank.BigResidualImageStatement
import Functoriality.SmallRank.GaloisRepresentations.FontaineMazurCompatibleSystems.ChoiceOfFields
import Functoriality.SmallRank.GaloisRepresentations.FontaineMazurPrimeRank.QuadraticStep
import Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffailleRankTwo.AutomorphicDatum
import Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.IntermediateStatements
import Functoriality.SmallRank.AutomorphicForms.DworkAutomorphy.PolarisationOfTwists
import Functoriality.SmallRank.GaloisRepresentations.DworkResidualMatching.RationalTransvections
import Functoriality.SmallRank.GaloisRepresentations.FontaineMazurPrimeRank.CyclicMatrices
import Functoriality.SmallRank.GaloisRepresentations.FontaineMazurCompatibleSystems.ConjugateDual
import Functoriality.SmallRank.AutomorphicForms.DworkAutomorphy.CharactersOverTowers
import Functoriality.SmallRank.GaloisRepresentations.Adequacy.DihedralCase
import Functoriality.SmallRank.EllipticCurves.GaloisImage.DihedralCase
import Functoriality.SmallRank.GaloisRepresentations.DworkMonodromy.MonodromyElements
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DworkFamily.F.ChoiceOfFields
open PolarisedDeformation DworkFamily DworkFamily.InitialDataFieldChoice

lemma disj_tr {K L L' X : Fld} (h : LinearlyDisjointFromGalois K L X) (h' : LinearlyDisjointFromGalois L L' X) : LinearlyDisjointFromGalois K L' X := fun g hg => by
  obtain ⟨a, ha, a2⟩ := h g hg
  obtain ⟨b, hb, b2⟩ := h' a ha
  refine ⟨b, hb, ?_⟩
  have : b⁻¹ * g = (b⁻¹ * a) * (a⁻¹ * g) := by group
  rw [this]
  exact mul_mem b2 a2

lemma frob_cosets (hCh : TotallyRealModularity.ChebotarevDegreeOne₂) {F X : Fld} [NumberField F] (hFX : F ≤ X) (fX : FiniteDimensional ℚ X) :
    ∃ S : Finset (AutomorphicTensorProduct.Pl F), ∀ g ∈ Gal F, ∃ (P : Ideal Zb) (hP : P.IsMaximal) (φ : G), (pt F P hP).v ∈ S ∧
      IsFrob F P φ ∧ φ⁻¹ * g ∈ Gal X := by
  have : Finite (G ⧸ Gal X) := Subgroup.quotient_finite_of_isOpen _ (isOpen_Gal X)
  have : Fintype (G ⧸ Gal X) := Fintype.ofFinite _
  have ex : ∀ c : G ⧸ Gal X, ∃ S : Finset (AutomorphicTensorProduct.Pl F), ∀ g ∈ Gal F, (g : G ⧸ Gal X) = c →
      ∃ (P : Ideal Zb) (hP : P.IsMaximal) (φ : G), (pt F P hP).v ∈ S ∧ IsFrob F P φ ∧ φ⁻¹ * g ∈ Gal X := fun c => by
    by_cases h : ∃ g ∈ Gal F, (g : G ⧸ Gal X) = c
    · obtain ⟨g, hg, rfl⟩ := h
      obtain ⟨P, hP, -, -, -, φ, hφ, m⟩ := hCh F X hFX fX g hg ∅
      refine ⟨({(pt F P hP).v} : Finset (AutomorphicTensorProduct.Pl F)), fun g' _ e => ⟨P, hP, φ, Finset.mem_singleton.2 rfl, hφ, ?_⟩⟩
      have : φ⁻¹ * g' = (φ⁻¹ * g) * (g⁻¹ * g') := by group
      rw [this]
      exact mul_mem m (QuotientGroup.eq.1 e.symm)
    · exact ⟨∅, fun g hg e => absurd ⟨g, hg, e⟩ h⟩
  choose S hS using ex
  refine ⟨Finset.univ.biUnion S, fun g hg => ?_⟩
  obtain ⟨P, hP, φ, a, b, c⟩ := hS _ g hg rfl
  exact ⟨P, hP, φ, Finset.mem_biUnion.2 ⟨_, Finset.mem_univ _, a⟩, b, c⟩

lemma disj_sq {F X : Fld} [NumberField F] (Q : TotallyRealFunctoriality.QuadraticTowerSquare F) {B₀ : Finset (AutomorphicTensorProduct.Pl F)} (hQ : Q.Spl B₀)
    (h : ∀ g ∈ Gal F, ∃ (P : Ideal Zb) (hP : P.IsMaximal) (φ : G), (pt F P hP).v ∈ B₀ ∧
      IsFrob F P φ ∧ φ⁻¹ * g ∈ Gal X) : LinearlyDisjointFromGalois F Q.k X := fun g hg => by
  obtain ⟨P, hP, φ, a, b, c⟩ := h g hg
  have := hP
  exact ⟨φ, sq_loc Q hQ hP a (WeilDeligneTheory.frob_loc b), c⟩

end DworkFamily.F.ChoiceOfFields
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DworkFamily.F.ChoiceOfFields
open PolarisedDeformation DworkFamily DworkFamily.ClearedFamilyPolarisation
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
variable {l n : ℕ} [Fact l.Prime]

theorem tower_d (hFl : PolarisedDeformation.K.Fl) {K N₀ X : Fld} {S Z : Set (Ideal Zb)} {B : Finset ℕ} (hK : Fd K)
    (fX : FiniteDimensional ℚ X) (gX : GalOver (kp K) X)
    (fN : FiniteDimensional ℚ N₀) (gN : GalOver ⊥ N₀)
    (hS : ∀ P ∈ S, P.IsMaximal ∧ ¬ Off B P) (hZ : ∀ P ∈ Z, P.IsMaximal ∧ ¬ Off B P)
    (iS : ∀ P ∈ S, ∀ g ∈ Gal (kp K), g • P ∈ S) :
    ∃ K₁, FieldTower₃ K K₁ ∧ Fd K₁ ∧ LinearlyDisjointFromGalois K K₁ X ∧ (∀ P ∈ S, Spl K₁ P ∧ loc K₁ P = loc K P) ∧
      ∀ P ∈ Z, P ∉ S → Spl K₁ P ∧ loc K₁ P ≤ Gal N₀ := by
  obtain ⟨T, r, t, c⟩ := mh1.reps_of hFl hK.1.tr.1 (S := S ∪ Z) (B := B) (by
    rintro P (h | h)
    · exact hS P h
    · exact hZ P h)
  obtain ⟨N, hN⟩ : ∃ N : Ideal Zb → Fld, ∀ Q, (Q ∈ S → N Q = ⊥) ∧ (Q ∉ S → N Q = N₀) :=
    ⟨fun Q => if Q ∈ S then ⊥ else N₀, fun Q => ⟨fun h => if_pos h, fun h => if_neg h⟩⟩
  obtain ⟨K₁, h1, h2, -, d, h5⟩ := hFl.1 K X T N hK fX gX r
    (fun P _ => by
      by_cases h : P ∈ S
      · rw [(hN P).1 h]; exact ⟨inferInstance, fun g _ h _ => Gal_bot _⟩
      · rw [(hN P).2 h]; exact ⟨fN, fun g _ h hh => gN.2 g (Gal_bot _) h hh.2⟩)
  refine ⟨K₁, h1, h2, d, fun P hP => ?_, fun P hP hn => ?_⟩
  · obtain ⟨Q, hQ, g, hg, rfl⟩ := mh1.not_out (c _ (.inl hP))
    obtain ⟨a, b⟩ := h5 Q hQ g hg
    have hQS : Q ∈ S := by
      have := iS _ hP g⁻¹ (inv_mem hg)
      rwa [inv_smul_smul] at this
    rw [(hN Q).1 hQS] at b
    refine ⟨a, Subgroup.ext fun x => ?_⟩
    rw [mh1.loc_smul hK.1 hg]
    have := b (g⁻¹ * x * g)
    simp only [show g * (g⁻¹ * x * g) * g⁻¹ = x by group] at this
    exact this.trans ⟨fun h => h.1, fun h => ⟨h, Gal_bot _⟩⟩
  · obtain ⟨Q, hQ, g, hg, rfl⟩ := mh1.not_out (c _ (.inr hP))
    obtain ⟨a, b⟩ := h5 Q hQ g hg
    have hQS : Q ∉ S := fun z => hn (iS Q z g hg)
    rw [(hN Q).2 hQS] at b
    refine ⟨a, fun x hx => ?_⟩
    have := ((b (g⁻¹ * x * g)).1 (by rw [show g * (g⁻¹ * x * g) * g⁻¹ = x by group]; exact hx)).2
    have e := gN.2 g (Gal_bot _) _ this
    simpa [mul_assoc] using e

theorem top_d (hQU : T.GrothendieckQuasiUnipotence) (hFl : PolarisedDeformation.K.Fl) {L' X : Fld} {Vl R' : Rep n (Ol l)} {D : Set (Ideal Zb)} {B : Finset ℕ}
    (fd : Fd L') (fX : FiniteDimensional ℚ X) (gX : GalOver (kp L') X)
    (rV : IsRep (Gal L') Vl) (rR : IsRep (Gal L') R') (lB : l ∈ B)
    (hD : ∀ P ∈ D, P.IsMaximal ∧ ¬ Off B P ∧ (l : Zb) ∉ P) (iD : ∀ P ∈ D, ∀ g ∈ Gal (kp L'), g • P ∈ D)
    {q : ℕ} (q0 : 0 < q) :
    ∃ K, FieldTower₃ L' K ∧ Fd K ∧ LinearlyDisjointFromGalois L' K X ∧ (∀ P ∈ D, Spl K P ∧ loc K P = loc L' P) ∧
      (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Spl K P ∧ loc K P = loc L' P) ∧
      ∀ P ∈ RemainingBadPlaces l D B, Spl K P ∧ loc K P ≤ Gal (cyc q) ∧ (∀ g ∈ loc K P, red R' g = 1) ∧
        ∀ x ∈ Ine P ⊓ Gal K, IsNilpotent ((gen Vl x).val - 1) ∧ IsNilpotent ((gen R' x).val - 1) := by
  have lp : l.Prime := Fact.out
  have fL := fd.1.fd
  have hZ : ∀ P ∈ RemainingBadPlaces l D B, P.IsMaximal ∧ ¬ Off B P ∧ (l : Zb) ∉ P := fun P h => ⟨h.1, h.2.1, h.2.2.2⟩
  obtain ⟨M, fM, hM⟩ := th2.sm_red_of_isRep rR
  obtain ⟨N₁, f1, -, k1⟩ := exists_field_inertia_unipotent_uniform hQU hFl fL rV hZ
  obtain ⟨N₂, f2, -, k2⟩ := exists_field_inertia_unipotent_uniform hQU hFl fL rR hZ
  have fc := fd_cyc q0
  obtain ⟨N₀, fN, nN, le, -⟩ := TensorProductLifting.big_normal (∅ : Finset ℕ) (fun _ => ⊥) (by simp)
    (fd_sup (fd_sup fM fc) (fd_sup f1 f2))
  have gN : GalOver ⊥ N₀ := ⟨bot_le, fun g _ h hh => nN g h hh⟩
  have hS : ∀ P ∈ D ∪ {P : Ideal Zb | P.IsMaximal ∧ (l : Zb) ∈ P}, P.IsMaximal ∧ ¬ Off B P := by
    rintro P (h | ⟨h, h'⟩)
    · exact ⟨(hD P h).1, (hD P h).2.1⟩
    · exact ⟨h, fun o => o l lB lp h'⟩
  obtain ⟨K, t, fK, dK, kS, kZ⟩ := tower_d hFl (S := D ∪ {P : Ideal Zb | P.IsMaximal ∧ (l : Zb) ∈ P}) (Z := RemainingBadPlaces l D B)
    fd fX gX fN gN hS (fun P h => ⟨h.1, h.2.1⟩) (by
      rintro P (h | ⟨h, h'⟩) g hg
      · exact .inl (iD P h g hg)
      · exact .inr ⟨LocalLiftingRing.smul_max g h, mh1.nat_mem_smul.2 h'⟩)
  have leK : Gal K ≤ Gal L' := Gal_anti (mh1.le_of_fieldTower₃ t)
  refine ⟨K, t, fK, dK, fun P h => kS P (.inl h), fun P h h' => kS P (.inr ⟨h, h'⟩), fun P h => ?_⟩
  have nS : P ∉ D ∪ {P : Ideal Zb | P.IsMaximal ∧ (l : Zb) ∈ P} := by
    rintro (z | ⟨-, z⟩)
    · exact h.2.2.1 z
    · exact h.2.2.2 z
  obtain ⟨sp, lo⟩ := kZ P h nS
  have u1 : Gal N₀ ≤ Gal M := Gal_anti (le_sup_left.trans (le_sup_left.trans le))
  have u2 : Gal N₀ ≤ Gal (cyc q) := Gal_anti (le_sup_right.trans (le_sup_left.trans le))
  have u3 : Gal N₀ ≤ Gal N₁ := Gal_anti (le_sup_left.trans (le_sup_right.trans le))
  have u4 : Gal N₀ ≤ Gal N₂ := Gal_anti (le_sup_right.trans (le_sup_right.trans le))
  refine ⟨sp, lo.trans u2, fun g hg => hM g (leK hg.2) (u1 (lo hg)), fun x hx => ?_⟩
  have xl : x ∈ loc K P := ⟨Ine_le_Dec P hx.1, hx.2⟩
  exact ⟨k1 P h x ⟨⟨hx.1, leK hx.2⟩, u3 (lo xl)⟩, k2 P h x ⟨⟨hx.1, leK hx.2⟩, u4 (lo xl)⟩⟩

end DworkFamily.F.ChoiceOfFields
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DworkFamily.F.ChoiceOfFields
open PolarisedDeformation DworkFamily DworkFamily.InitialDataFieldChoice

lemma exists_inertia_kummer_ne_one {L₀ : Fld} (fL : Fd L₀) [NumberField (kp L₀)] {P : Ideal Zb} (hP : P.IsMaximal) (c : 𝓞 (kp L₀)) (c0 : c ≠ 0)
    (h1 : c ∈ (P.under (𝓞 (kp L₀))) ^ 1) (h2 : c ∉ (P.under (𝓞 (kp L₀))) ^ (1 + 1))
    {e : ℕ} (ep : e.Prime) (eP : (e : Zb) ∉ P) {γ : Qb} (hγ : γ ^ e = ((c : kp L₀) : Qb)) :
    ∃ s ∈ Ine P ⊓ Gal L₀, PolarisedTypeConjugation.rho γ s ≠ 1 := by
  have := hP
  have cm := fL.1
  have fdk : FiniteDimensional ℚ (kp L₀) := cm.tr.1
  obtain ⟨s, sp, sP⟩ := exists_prime_under P
  have hc : e.Coprime s := (Nat.coprime_primes ep sp).2 fun z => eP (z ▸ sP)
  have ck0 : (c : kp L₀) ≠ 0 := by exact_mod_cast c0
  let w : (kp L₀)ˣ := Units.mk0 (c : kp L₀) ck0
  have ow : ord (placeUnderMaximalIdeal₃ (kp L₀) P) w = 1 := by
    have := PolarisedTypeConjugation.ord_eq (P := P) (a := 1) w rfl h1 h2
    simpa using this
  have ho : ¬ (e : ℤ) ∣ ord (placeUnderMaximalIdeal₃ (kp L₀) P) w := fun d => by
    rw [ow] at d
    have : e ∣ 1 := by exact_mod_cast d
    exact ep.one_lt.ne' (Nat.dvd_one.1 this)
  obtain ⟨g, hg, m⟩ := PolarisedTypeConjugation.exists_inertia_moves_kummer_root hP sp sP ep hc w ho (y := γ) hγ
  refine ⟨g, ⟨hg.1, cm.unr P hP hg⟩, fun z => m ?_⟩
  have y0 : γ ≠ 0 := fun z' => by
    rw [z', zero_pow ep.ne_zero] at hγ
    exact ck0 (Subtype.ext hγ.symm)
  have := (div_eq_one_iff_eq (map_ne_zero_iff _ (g : Qb ≃ₐ[ℚ] Qb).injective |>.2 y0)).1 z
  exact this.symm

end DworkFamily.F.ChoiceOfFields
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DworkFamily.F.ChoiceOfFields
open PolarisedDeformation DworkFamily DworkFamily.InitialDataFieldChoice DworkFamily.GaloisDataAscent DworkFamily.ClearedFamilyPolarisation
set_option backward.isDefEq.respectTransparency false

variable {e n u p l : ℕ} [Fact p.Prime] [Fact l.Prime] {jp : Qb →+* Ql p} {jl : Qb →+* Ql l}
  {ιp : Ql p ≃+* ℂ} {ιl : Ql l ≃+* ℂ} {Jp : Jac p jp} {Jl : Jac l jl}
  {Fp : Fam e n u p jp Jp} {Fl : Fam e n u l jl Jl} {L₀ : Fld} {c : Qb} {c₁ : Zb}
  {ψp : G → (Ol p)ˣ} {ψl : G → (Ol l)ˣ} {D₀ : Set (Ideal Zb)} {Bc : Finset ℕ}

lemma one_chr {l : ℕ} [Fact l.Prime] {ψ : G → (Ol l)ˣ} {g : G} (h : c1 ψ g = 1) : (ψ g)⁻¹ = 1 := by
  rw [c1_one h, inv_one]

end DworkFamily.F.ChoiceOfFields
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DworkFamily.F.ChoiceOfFields
open PolarisedDeformation DworkFamily DworkFamily.InitialDataFieldChoice DworkFamily.GaloisDataAscent DworkFamily.ClearedFamilyPolarisation
set_option backward.isDefEq.respectTransparency false

variable {e n u p l : ℕ} [Fact p.Prime] [Fact l.Prime] {jp : Qb →+* Ql p} {jl : Qb →+* Ql l}
  {ιp : Ql p ≃+* ℂ} {ιl : Ql l ≃+* ℂ} {Jp : Jac p jp} {Jl : Jac l jl}
  {Fp : Fam e n u p jp Jp} {Fl : Fam e n u l jl Jl} {L₀ L : Fld} {c : Qb}
  {ψp : G → (Ol p)ˣ} {ψl : G → (Ol l)ˣ} {D₀ : Set (Ideal Zb)}

lemma sup_gal {A B : Fld} (a : GalOver ⊥ A) (b : GalOver ⊥ B) : GalOver ⊥ (A ⊔ B) :=
  ⟨bot_le, fun g hg h hh => by
    obtain ⟨h1, h2⟩ := mem_Gal_sup.1 hh
    exact mem_Gal_sup.2 ⟨a.2 g hg h h1, b.2 g hg h h2⟩⟩

end DworkFamily.F.ChoiceOfFields
end
end
