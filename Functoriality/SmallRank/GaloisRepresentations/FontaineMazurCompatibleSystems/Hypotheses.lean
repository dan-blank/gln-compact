import Functoriality.SmallRank.GaloisRepresentations.FontaineMazurCompatibleSystems.StableLattice
import Functoriality.SmallRank.AutomorphicForms.DworkAutomorphy.GrothendieckQuasiUnipotence
import Functoriality.SmallRank.GaloisRepresentations.DworkResidualMatching.Hypotheses
import Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.SplitPrimes
import Functoriality.SmallRank.LocalFields.WeilGroup.WildInertia
import Functoriality.SmallRank.ClassFieldTheory.ArtinMap.ReciprocityStatements
import Functoriality.SmallRank.ClassFieldTheory.Reciprocity.Chebotarev
import Functoriality.SmallRank.GaloisRepresentations.Automorphy.SolubleDescent
import Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.Statement
import Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.WildCharacters
import Functoriality.SmallRank.GaloisRepresentations.PolarisedDeformations.ExtendingHomomorphisms
import Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.DeRhamCharacters
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DworkFamily
open PolarisedDeformation

structure FontaineMazurCompatibleSystemHypotheses (n e : ℕ) (F E : Fld) [NumberField F] [IsCMField F] (φ₀ : Qb →+* ℂ)
    (r : ∀ (l : ℕ) [Fact l.Prime], (Ql l ≃+* ℂ) → Rep n (Ol l)) (H : Ideal Zb → Qb[X]) (B : Finset ℕ)
    (P₁ P₂ : Ideal Zb) : Prop where
  np : n.Prime
  n2 : n ≠ 2
  fE : FiniteDimensional ℚ E
  hE : ∀ P, ∀ i, (H P).coeff i ∈ E
  rep : ∀ (l : ℕ) [Fact l.Prime] ι, IsRep (Gal F) (r l ι) ∧ Pol (kp F) F (eps l) (gen (r l ι))
  frob : ∀ (l : ℕ) [Fact l.Prime] ι (P : Ideal Zb), P.IsMaximal → Off B P → (l : Zb) ∉ P →
    UnramifiedWithFrobeniusCharpoly ι F P (r l ι) ((H P).map φ₀)
  fin : ∀ (l : ℕ) [Fact l.Prime] ι (P : Ideal Zb), P.IsMaximal → (l : Zb) ∉ P →
    ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g ∈ Ine P ⊓ Gal F ⊓ Gal N, r l ι g = 1
  cris : ∃ C : ℕ, ∀ (l : ℕ) [Fact l.Prime] ι (P : Ideal Zb), C < l → P.IsMaximal → (l : Zb) ∈ P →
    PadicHodge.D.cris n l F P (r l ι) ∧ PadicHodge.D.dR n l F P (r l ι) (eta l n)
  far : Far P₁ P₂
  s₁ : Spl F P₁
  s₂ : Spl F P₂
  t₁ : (2 : Zb) ∉ P₁
  t₂ : (2 : Zb) ∉ P₂
  n₁ : (n : Zb) ∉ P₁
  n₂ : (n : Zb) ∉ P₂
  ty : ∃ C : ℕ, ∀ (l : ℕ) [Fact l.Prime] ι, C < l → TyG ι F P₁ (r l ι) e ∧ TyG ι F P₂ (r l ι) e
  hz : ∀ z ∈ CyclotomicCompositumGaloisClosure E F e, z ^ n = 1 → z = 1

def jOf {l : ℕ} [Fact l.Prime] (ι : Ql l ≃+* ℂ) (φ₀ : Qb →+* ℂ) : Qb →+* Ql l := ι.symm.toRingHom.comp φ₀

structure ResidualRealisationHypotheses (N n u p l : ℕ) [Fact p.Prime] [Fact l.Prime] {jp : Qb →+* Ql p} {jl : Qb →+* Ql l}
    {Jp : Jac p jp} {Jl : Jac l jl} (Fp : Fam N n u p jp Jp) (Fl : Fam N n u l jl Jl) (L : Fld)
    (D : Set (Ideal Zb)) (c : Qb) (ρb : Rep n (kl p)) : Prop where
  par : Par N n u
  pl : p ≠ l
  pN : ¬ p ∣ N
  lN : ¬ l ∣ N
  p1 : p ≡ 1 [MOD N]
  l1 : l ≡ 1 [MOD N]
  pn : ¬ p ≡ 1 [MOD n]
  p2 : p ≠ 2
  auxiliary_condition : BigMonodromyGoursat Fp Fl
  fd : Fd L
  k0 : K0 N n u ≤ L
  om : ∀ s ∈ Gal (kp L), s ∉ Gal L → ∃ a, MemPowersMod N n u a ∧ ActsOnRootsOfUnityByPow N s (-a)
  const_mem_plusField : c ∈ kp L
  c0 : c ≠ 0
  dv : IsSplitPlaceSetAwayFromEll p L D
  dl : ∀ P ∈ D, (l : Zb) ∉ P
  rho : ResidualRepHypotheses N n p L ρb
  irr : ∀ P ∈ D, Irr (loc L P) ρb
  ex : ∀ P ∈ D, ∃ e : ℕ, Nat.Coprime e n ∧ ∀ g ∈ Ine P ⊓ Gal L, ρb g ^ e = 1
  fermatFibreLocalMatch₂ : FermatFibreLocalMatch Fp L D c ρb
  atl : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → UnitAt P c ∧ loc (kp L) P ≤ Gal L ∧ ∀ g ∈ Dec P ⊓ Gal L,
    (∃ a : kl p, (ρb g).val = a • 1) ∧ ∃ a : kl p, (red (Fp.R c 0) g).val = a • 1

def InitialDataExists : Prop := ∀ (n e : ℕ) (F E : Fld) [NumberField F] [IsCMField F] (φ₀ : Qb →+* ℂ)
  (r : ∀ (l : ℕ) [Fact l.Prime], (Ql l ≃+* ℂ) → Rep n (Ol l)) (H : Ideal Zb → Qb[X]) (Bad : Finset ℕ)
  (P₁ P₂ : Ideal Zb) (J : ∀ (l : ℕ) [Fact l.Prime] (j : Qb →+* Ql l), Jac l j)
  (Fm : ∀ (l : ℕ) [Fact l.Prime] (j : Qb →+* Ql l) (N u : ℕ), Par N n u → ¬ l ∣ N → Fam N n u l j (J l j))
  (C : ℕ), FontaineMazurCompatibleSystemHypotheses n e F E φ₀ r H Bad P₁ P₂ →
  ∃ (p : ℕ) (_ : Fact p.Prime) (ιp : Ql p ≃+* ℂ) (D : Set (Ideal Zb)) (B₀ : Finset (AutomorphicTensorProduct.Pl F)),
    C < p ∧ (∃ B : Finset ℕ, ∀ P ∈ D, ¬ Off B P) ∧ ∀ Q : TotallyRealFunctoriality.QuadraticTowerSquare F, Q.Spl B₀ →
    ∃ (L : Fld) (_ : NumberField L) (u l : ℕ) (_ : Fact l.Prime) (ιl : Ql l ≃+* ℂ)
      (hpar : Par e n u) (hp : ¬ p ∣ e) (hl : ¬ l ∣ e) (c : Qb) (X : GL (Fin n) (Ol p))
      (ψp : G → (Ol p)ˣ) (ψl : G → (Ol l)ˣ),
      FieldTower₃ Q.k L ∧ C < l ∧ p ^ (n ^ 2) < l ∧ orderOf (u : ZMod e) = n ∧ ¬ n ∣ e ∧
      ResidualRealisationHypotheses e n u p l (Fm p (jOf ιp φ₀) e u hpar hp) (Fm l (jOf ιl φ₀) e u hpar hl) L D c
        (red (TensorProductLifting.tw (cj X (r p ιp)) ψp)) ∧
      ChangeOfPrimeHypotheses e n u p l (jOf ιp φ₀) (jOf ιl φ₀) ιp ιl (J p (jOf ιp φ₀)) (J l (jOf ιl φ₀))
        (Fm p (jOf ιp φ₀) e u hpar hp) (Fm l (jOf ιl φ₀) e u hpar hl) C L c D (cj X (r p ιp)) ψp ψl ∧
      Two D ∅ ∧ IsSplitPlaceSetAwayFromEll p Q.k D ∧ UnramifiedAtNonsplitPlaces Q.k p (r p ιp)

end DworkFamily
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DworkFamily
open PolarisedDeformation
namespace Z

def ExistsSplitPrime : Prop := ∀ (X : Fld) (C : ℕ), FiniteDimensional ℚ X → GalOver ⊥ X →
  ∃ p : ℕ, p.Prime ∧ C < p ∧ ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → Dec P ≤ Gal X

def ConjActsByNeg : Prop := ∀ (L : Fld) (N n u : ℕ), Fd L → Par N n u → N.Prime → K0 N n u ≤ L →
  ∀ s ∈ Gal (kp L), s ∉ Gal L → ∃ a, MemPowersMod N n u a ∧ ActsOnRootsOfUnityByPow N s (-a)

def CyclotomicTower : Prop := ∀ (k : Fld) (N n u : ℕ), Fd k → Par N n u → N.Prime →
  (∀ P : Ideal Zb, P.IsMaximal → (N : Zb) ∈ P → Spl k P) → FieldTower₃ k (k ⊔ K0 N n u)

def wt (m s : ℕ) (a : Fin s → ZMod m) (t : ZMod m) : ℤ := (∑ i, ((t * a i).val : ℤ)) / m - 1
def tOf {l : ℕ} [Fact l.Prime] (m : ℕ) (j τ : Qb →+* Ql l) : ZMod m :=
  if h : ∃ t : ZMod m, ∀ z : Qb, z ^ m = 1 → τ z = j z ^ t.val then h.choose else 0

def StickelbergerHodgeTateWeights : Prop := ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧ ∀ (l : ℕ) [Fact l.Prime] (j : Qb →+* Ql l) (J : Jac l j)
  (m s : ℕ) (a : Fin s → ZMod m), 0 < m → l ≡ 1 [MOD m] → 2 ≤ s → (∀ i, a i ≠ 0) → ∑ i, a i = 0 →
  ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P →
    PadicHodge.D.dR 1 l (cyc m) P (c1 (J.th m s a)) (fun τ => {wt m s a ((σ : ZMod m) * tOf m τ j)})

def ChW : Prop := ∀ (l : ℕ) [Fact l.Prime] (K : Fld) [NumberField K] (ι : Ql l ≃+* ℂ) (e : ℕ)
  (θ : G → (Ol l)ˣ) (w : (Qb →+* ℂ) → ℤ), Fd K → IsRep (Gal K) (c1 θ) →
  (∀ s ∈ Gal (kp K), s ∉ Gal K → ∀ g ∈ Gal K,
    eps l g ^ (2 * e) * (((θ g : Ol l) : Ql l) * ((θ (s * g * s⁻¹) : Ol l) : Ql l)) = 1) →
  (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → PadicHodge.D.dR 1 l K P (c1 θ) fun j => {w (ι.toRingHom.comp j)}) →
  ∃ B : Finset ℕ, ∀ (l' : ℕ) [Fact l'.Prime] (ι' : Ql l' ≃+* ℂ), ∃ θ' : G → (Ol l')ˣ,
    IsRep (Gal K) (c1 θ') ∧
    (∀ s ∈ Gal (kp K), s ∉ Gal K → ∀ g ∈ Gal K,
      eps l' g ^ (2 * e) * (((θ' g : Ol l') : Ql l') * ((θ' (s * g * s⁻¹) : Ol l') : Ql l')) = 1) ∧
    (∃ B' : Finset ℕ, ∀ P : Ideal Zb, P.IsMaximal → Off B' P → (l : Zb) ∉ P → (l' : Zb) ∉ P →
      Unram K P (c1 θ) ∧ Unram K P (c1 θ') ∧ ∀ φ, IsFrob K P φ →
        ι ((θ φ⁻¹ : Ol l) : Ql l) = ι' ((θ' φ⁻¹ : Ol l') : Ql l')) ∧
    (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∉ P → (l' : Zb) ∉ P → Unram K P (c1 θ) → Unram K P (c1 θ')) ∧
    (l' ∉ B → ∀ P : Ideal Zb, P.IsMaximal → (l' : Zb) ∈ P → PadicHodge.D.cris 1 l' K P (c1 θ') ∧
      PadicHodge.D.dR 1 l' K P (c1 θ') fun j => {w (ι'.toRingHom.comp j)})

end Z
end DworkFamily
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DworkFamily.SolubleExtensionTower
open PolarisedDeformation

lemma range_pow_eq {e n : ℕ} [Fact e.Prime] {x y : ZMod e} (hx : orderOf x = n) (hy : orderOf y = n) :
    (Multiset.range n).map (fun j => x ^ j) = (Multiset.range n).map (fun j => y ^ j) := by
  have px : IsPrimitiveRoot x n := hx ▸ IsPrimitiveRoot.orderOf x
  have py : IsPrimitiveRoot y n := hy ▸ IsPrimitiveRoot.orderOf y
  have := (px.nthRoots_eq (one_pow n)).symm.trans (py.nthRoots_eq (one_pow n))
  simpa using this

end DworkFamily.SolubleExtensionTower
end
end
section

open scoped NumberField Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement IsDedekindDomain

noncomputable section
namespace DworkFamily
namespace ChebotarevPrimeChoice

lemma core {N : Fld} (fN : FiniteDimensional ℚ N) (nN : IsGaloisOverRat₂ N) (g : G) (C : ℕ) :
    ∃ p : ℕ, p.Prime ∧ C < p ∧ ∃ P : Ideal Zb, P.IsMaximal ∧ (p : Zb) ∈ P ∧ Ine P ≤ Gal N ∧
      ∃ φ, IsFrob ⊥ P φ ∧ φ⁻¹ * g ∈ Gal N := by
  obtain ⟨P, hP, o, tu, φ, f1, f2⟩ := WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂ ⊥ N fN (nN.over bot_le) g (Gal_bot _)
    ((Finset.range (C + 1)).filter Nat.Prime) (by simp)
  obtain ⟨t, tp, tP⟩ := exists_prime_under P
  exact ⟨t, tp, by_contra fun c => o t (by simp [tp]; omega) tP, P, hP, tP,
    fun x hx => tu ⟨hx, Gal_bot x⟩, φ, f1, f2⟩

lemma of_galOver {X : Fld} (h : GalOver ⊥ X) : IsGaloisOverRat₂ X := fun g => h.2 g (Gal_bot g)

end ChebotarevPrimeChoice

namespace Z
open ChebotarevPrimeChoice

theorem existsSplitPrime_holds : ExistsSplitPrime := fun X C fX gX => by
  have nX := of_galOver gX
  obtain ⟨p, tp, hC, P, hP, tP, tu, φ, f1, f2⟩ := core fX nX 1 C
  exact ⟨p, tp, hC, fun P' hP' h' => dec_all nX tp hP tP
    (dec_le fX hP tu f1 (by simpa using f2)) P' hP' h'⟩

end Z
end DworkFamily

end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial

noncomputable section
namespace DworkFamily.CyclotomicEmbeddingExponent

theorem det_of_tr {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ)
    (h : ∀ k, 0 < k → (A ^ k).trace = (B ^ k).trace) : A.det = B.det := by
  have e : A.charpoly.roots = B.charpoly.roots := AutomorphicRepresentationsGL.psum_inj fun k => by
    rw [← AutomorphicRepresentationsGL.tr_pow, ← AutomorphicRepresentationsGL.tr_pow]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · exact h k hk
  rw [Matrix.det_eq_prod_roots_charpoly, Matrix.det_eq_prod_roots_charpoly, e]

end DworkFamily.CyclotomicEmbeddingExponent
end
end
section

open scoped Classical

noncomputable section
namespace DworkFamily.CyclotomicEmbeddingExponent
variable {N n u : ℕ}

def PowerSubgroupFinset (N n u : ℕ) : Finset (ZMod N) := (Finset.range n).image fun i => (u : ZMod N) ^ i
def XX (N n u : ℕ) (t : ZMod N) : ℤ := ∑ a ∈ PowerSubgroupFinset N n u, ((t * a).val : ℤ)
def mm (N n u : ℕ) (t : ZMod N) : ℤ := ((N : ℤ) - 1) / 2 - XX N n u t / N

theorem mem_powerSubgroupFinset {a : ZMod N} : a ∈ PowerSubgroupFinset N n u ↔ MemPowersMod N n u a := by
  simp only [PowerSubgroupFinset, Finset.mem_image, Finset.mem_range, MemPowersMod]
  exact ⟨fun ⟨i, h, e⟩ => ⟨i, h, e.symm⟩, fun ⟨i, h, e⟩ => ⟨i, h, e.symm⟩⟩

theorem upow (hp : Par N n u) : (u : ZMod N) ^ n = 1 := hp.ord ▸ pow_orderOf_eq_one _

theorem memPowersMod_pow₃ (hp : Par N n u) (i : ℕ) : MemPowersMod N n u ((u : ZMod N) ^ i) :=
  ⟨i % n, Nat.mod_lt _ hp.np.pos, by rw [← hp.ord, pow_mod_orderOf]⟩

theorem memPowersMod_exists_mul_eq_one (hp : Par N n u) {x : ZMod N} (hx : MemPowersMod N n u x) : ∃ y, MemPowersMod N n u y ∧ x * y = 1 := by
  obtain ⟨i, hi, rfl⟩ := hx
  exact ⟨_, memPowersMod_pow₃ hp (n - i), by rw [← pow_add, Nat.add_sub_cancel' hi.le, upow hp]⟩

theorem card_powerSubgroupFinset (hp : Par N n u) : (PowerSubgroupFinset N n u).card = n := by
  rw [PowerSubgroupFinset, Finset.card_image_of_injOn, Finset.card_range]
  intro a ha b hb e
  have := pow_injOn_Iio_orderOf (x := (u : ZMod N))
  exact this (by simpa [hp.ord] using ha) (by simpa [hp.ord] using hb) e

variable [hN : Fact N.Prime]

theorem ne_zero_of_memPowersMod₄ (hp : Par N n u) {x : ZMod N} (hx : MemPowersMod N n u x) : x ≠ 0 := fun e => by
  obtain ⟨y, -, h⟩ := memPowersMod_exists_mul_eq_one hp hx
  rw [e, zero_mul] at h
  exact zero_ne_one h

theorem val_neg_add {y : ZMod N} (hy : y ≠ 0) : y.val + (-y).val = N := by
  have : NeZero y := ⟨hy⟩
  have h := ZMod.val_lt y
  rw [ZMod.val_neg_of_ne_zero]
  omega

theorem sum_val (t : ZMod N) (ht : t ≠ 0) : 2 * ∑ y : ZMod N, ((t * y).val : ℤ) = N * (N - 1) := by
  have e : ∑ y : ZMod N, ((t * y).val : ℤ) = ∑ y : ZMod N, (y.val : ℤ) :=
    Equiv.sum_comp (Equiv.mulLeft₀ t ht) fun y : ZMod N => (y.val : ℤ)
  have e' : ∑ y : ZMod N, ((-y).val : ℤ) = ∑ y : ZMod N, (y.val : ℤ) :=
    Equiv.sum_comp (Equiv.neg (ZMod N)) fun y : ZMod N => (y.val : ℤ)
  have s : ∑ y : ZMod N, ((y.val : ℤ) + ((-y).val : ℤ)) = ∑ y : ZMod N, (if y = 0 then 0 else (N : ℤ)) :=
    Finset.sum_congr rfl fun y _ => by
      split_ifs with h
      · simp [h]
      · exact_mod_cast val_neg_add h
  rw [Finset.sum_add_distrib, e', Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const,
    Finset.filter_not, Finset.filter_eq' Finset.univ (0 : ZMod N), if_pos (Finset.mem_univ _),
    Finset.card_sdiff_of_subset (by simp), Finset.card_univ, ZMod.card, Finset.card_singleton] at s
  have : 1 ≤ N := hN.out.pos
  rw [e, two_mul, s, nsmul_eq_mul, Nat.cast_sub this]
  push_cast
  ring

theorem val_add_split (a b : ZMod N) :
    ((a + b).val : ℤ) = a.val + b.val - N * (if N ≤ a.val + b.val then 1 else 0) := by
  have ha := ZMod.val_lt a
  have hb := ZMod.val_lt b
  rw [ZMod.val_add]
  split_ifs with h
  · have : (a.val + b.val) % N = a.val + b.val - N := by
      rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]
    rw [this]; omega
  · rw [Nat.mod_eq_of_lt (by omega)]; omega

theorem sum_fin (F : ZMod N → ℤ) : ∑ k : Fin N, F (k.val : ZMod N) = ∑ y : ZMod N, F y := by
  have : NeZero N := ⟨hN.out.ne_zero⟩
  have bij : Function.Bijective (fun k : Fin N => (k.val : ZMod N)) := by
    refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun a b e => ?_, by simp [ZMod.card]⟩
    have := (ZMod.natCast_eq_natCast_iff' _ _ _).1 e
    rw [Nat.mod_eq_of_lt a.2, Nat.mod_eq_of_lt b.2] at this
    exact Fin.ext this
  exact Function.Bijective.sum_comp bij F

theorem sum_comp_label_add₂ (hp : Par N n u) (F : ZMod N → ℤ) (b : ZMod N) :
    ∑ y : ZMod N, F (lab N n u y + b) = ∑ y : ZMod N, F (y + b) + (n : ℤ) * F b
      - ∑ a ∈ PowerSubgroupFinset N n u, F (a + b) := by
  have z : (0 : ZMod N) ∉ PowerSubgroupFinset N n u := fun h => ne_zero_of_memPowersMod₄ hp (mem_powerSubgroupFinset.1 h) rfl
  have e : ∑ y : ZMod N, (F (lab N n u y + b) - F (y + b)) =
      ∑ y ∈ insert 0 (PowerSubgroupFinset N n u), (F (lab N n u y + b) - F (y + b)) := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun y _ hy => ?_).symm
    have : lab N n u y = y := if_neg fun c => hy (by
      rcases c with c | c
      · simp [c]
      · exact Finset.mem_insert_of_mem (mem_powerSubgroupFinset.2 c))
    rw [this, sub_self]
  rw [Finset.sum_sub_distrib, Finset.sum_insert z] at e
  have l0 : lab N n u 0 = 0 := if_pos (.inl rfl)
  have l1 : ∀ a ∈ PowerSubgroupFinset N n u, lab N n u a = 0 := fun a h => if_pos (.inr (mem_powerSubgroupFinset.1 h))
  have c : ∑ a ∈ PowerSubgroupFinset N n u, F (lab N n u a + b) = n * F b := by
    rw [Finset.sum_congr rfl (fun a h => by rw [l1 a h, zero_add] : ∀ a ∈ PowerSubgroupFinset N n u, F (lab N n u a + b) = F b),
      Finset.sum_const, card_powerSubgroupFinset hp, nsmul_eq_mul]
  rw [Finset.sum_sub_distrib, c, l0] at e
  simp only [zero_add] at e
  linarith

theorem modulus_dvd_XX (hp : Par N n u) (t : ZMod N) : (N : ℤ) ∣ XX N n u t := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have s : ∑ a ∈ PowerSubgroupFinset N n u, a = 0 := by
    have hu : (u : ZMod N) ≠ 1 := fun e => by
      have := hp.unit 1 one_pos hp.np.one_lt
      simp [e] at this
    have g : (1 - (u : ZMod N)) * ∑ a ∈ PowerSubgroupFinset N n u, a = 0 := by
      rw [PowerSubgroupFinset, Finset.sum_image fun a ha b hb e => pow_injOn_Iio_orderOf (x := (u : ZMod N))
        (by simpa [hp.ord] using ha) (by simpa [hp.ord] using hb) e, mul_neg_geom_sum, upow hp, sub_self]
    exact (mul_eq_zero.1 g).resolve_left (sub_ne_zero.2 hu.symm)
  have : ∀ a : ZMod N, (((t * a).val : ℤ) : ZMod N) = t * a := fun a => by simp
  simp only [XX, Int.cast_sum, this]
  rw [← Finset.mul_sum, s, mul_zero]

end DworkFamily.CyclotomicEmbeddingExponent
end
end
section

open scoped Classical

noncomputable section
namespace DworkFamily.CyclotomicEmbeddingExponent
variable {N n u : ℕ} [hN : Fact N.Prime]

def aa (N n u : ℕ) (b : ZMod N) : Fin N → ZMod N := fun k => lab N n u (k.val : ZMod N) + b
def cc (N n u : ℕ) (t b : ZMod N) : ℕ :=
  ((PowerSubgroupFinset N n u).filter fun a => N ≤ (t * a).val + (t * b).val).card

theorem sum_val_mul_aa (hp : Par N n u) (t b : ZMod N) (ht : t ≠ 0) :
    ∑ k, ((t * aa N n u b k).val : ℤ) = (N : ℤ) * (((N : ℤ) - 1) / 2 + cc N n u t b) - XX N n u t := by
  have e1 := sum_fin (N := N) fun y => ((t * (lab N n u y + b)).val : ℤ)
  have e2 := sum_comp_label_add₂ hp (fun y => ((t * y).val : ℤ)) b
  have e3 : ∑ y : ZMod N, ((t * (y + b)).val : ℤ) = ∑ y : ZMod N, ((t * y).val : ℤ) :=
    Equiv.sum_comp (Equiv.addRight b) fun y : ZMod N => ((t * y).val : ℤ)
  have e4 := sum_val t ht
  have e5 : ∑ a ∈ PowerSubgroupFinset N n u, ((t * (a + b)).val : ℤ) =
      XX N n u t + n * ((t * b).val : ℤ) - N * cc N n u t b := by
    have : ∀ a ∈ PowerSubgroupFinset N n u, ((t * (a + b)).val : ℤ) = ((t * a).val : ℤ) + ((t * b).val : ℤ) -
        N * (if N ≤ (t * a).val + (t * b).val then 1 else 0) := fun a _ => by
      rw [mul_add, val_add_split]
    rw [Finset.sum_congr rfl this, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      card_powerSubgroupFinset hp, ← Finset.mul_sum, cc, Finset.card_filter]
    simp [XX]
  obtain ⟨r, hr⟩ := hp.odd
  have h2 : ((N : ℤ) - 1) / 2 = r := by rw [hr]; push_cast; omega
  have h3 : (N : ℤ) - 1 = 2 * r := by rw [hr]; push_cast; ring
  rw [h3] at e4
  have e4' : ∑ y : ZMod N, ((t * y).val : ℤ) = N * r := by
    have := e4
    linarith
  simp only [aa]
  rw [e1, e2, e3, e5, e4', h2]
  ring

theorem wt_eq (hp : Par N n u) (t b : ZMod N) (ht : t ≠ 0) :
    Z.wt N N (aa N n u b) t = mm N n u t + cc N n u t b - 1 := by
  have n0 : (N : ℤ) ≠ 0 := by exact_mod_cast hN.out.ne_zero
  obtain ⟨q, hq⟩ := modulus_dvd_XX hp t
  rw [Z.wt, sum_val_mul_aa hp t b ht, mm, hq,
    show (N : ℤ) * (((N : ℤ) - 1) / 2 + cc N n u t b) - N * q = N * (((N : ℤ) - 1) / 2 + cc N n u t b - q) by ring,
    Int.mul_ediv_cancel_left _ n0, Int.mul_ediv_cancel_left _ n0]
  ring

theorem map_card_filter_le_eq_range_succ {α : Type} (g : α → ℕ) (S : Finset α) : Set.InjOn g S →
    S.val.map (fun a => (S.filter fun b => g a ≤ g b).card) = (Multiset.range S.card).map (· + 1) := by
  refine Finset.induction_on_min_value g S (by simp) ?_
  · intro a s ha hmin ih hi
    have his : Set.InjOn g s := hi.mono (by simp)
    rw [Finset.insert_val_of_notMem ha, Multiset.map_cons, Finset.card_insert_of_notMem ha,
      Multiset.range_succ, Multiset.map_cons]
    have c1 : ((insert a s).filter fun b => g a ≤ g b).card = s.card + 1 := by
      rw [Finset.filter_true_of_mem, Finset.card_insert_of_notMem ha]
      intro x hx
      rcases Finset.mem_insert.1 hx with rfl | h
      · exact le_rfl
      · exact hmin x h
    have c2 : s.val.map (fun x => ((insert a s).filter fun b => g x ≤ g b).card) =
        s.val.map (fun x => (s.filter fun b => g x ≤ g b).card) := Multiset.map_congr rfl fun x hx => by
      have hx' : x ∈ s := hx
      have ne : g a ≠ g x := fun e => ha (by
        rw [hi (by simp) (by simp [hx']) e]; exact hx')
      rw [Finset.filter_insert, if_neg (by have := hmin x hx'; omega)]
    rw [c1, c2, ih his]

theorem val_fin : (Finset.univ : Finset (Fin n)).val.map Fin.val = Multiset.range n := by
  rw [Fin.univ_def]
  simp [Multiset.range, List.map_coe_finRange_eq_range]

end DworkFamily.CyclotomicEmbeddingExponent
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DworkFamily.SolubleExtensionTower
open PolarisedDeformation

lemma conj_root {c : G} (hc : GreenbergWilesCohomology.Conj c) {N : ℕ} (hN : 0 < N) {z : Qb} (hz : z ^ N = 1) : c z = z⁻¹ := by
  obtain ⟨φ, hφ⟩ := hc
  apply φ.injective
  rw [hφ, map_inv₀]
  have : ‖φ z‖ = 1 := Complex.norm_eq_one_of_pow_eq_one (n := N) (by rw [← map_pow, hz, map_one]) hN.ne'
  exact (Complex.inv_eq_conj this).symm

lemma ex_prim {N : ℕ} (hN : N.Prime) : ∃ ζ : Qb, IsPrimitiveRoot ζ N := by
  have : NeZero N := ⟨hN.ne_zero⟩
  exact HasEnoughRootsOfUnity.exists_primitiveRoot Qb N

lemma exists_actsOnRootsOfUnityByPow_of_prime {N : ℕ} (hN : N.Prime) (g : G) : ∃ a : ZMod N, DworkFamily.ActsOnRootsOfUnityByPow N g a := by
  have : NeZero N := ⟨hN.ne_zero⟩
  obtain ⟨ζ, hζ⟩ := ex_prim hN
  have h1 : (g ζ) ^ N = 1 := by rw [← map_pow, hζ.pow_eq_one, map_one]
  obtain ⟨i, hi, e⟩ := hζ.eq_pow_of_pow_eq_one h1
  refine ⟨(i : ZMod N), fun z hz => ?_⟩
  obtain ⟨k, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one hz
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hi, map_pow, ← e, ← pow_mul, ← pow_mul, mul_comm]

lemma sum_pow_one {N n : ℕ} (hN : N.Prime) {ζ : Qb} (hζ : IsPrimitiveRoot ζ N) (a d : ℕ → ℕ)
    (ha : ∀ j, 0 < a j ∧ a j < N) (hd : ∀ j, 0 < d j ∧ d j < N)
    (h : ∑ j ∈ Finset.range n, ζ ^ a j = ∑ j ∈ Finset.range n, ζ ^ d j)
    (h1 : ∃ j < n, d j = 1) : ∃ j < n, a j = 1 := by
  by_contra hno
  push Not at hno
  set f : ℚ[X] := ∑ j ∈ Finset.range n, X ^ (a j - 1) - ∑ j ∈ Finset.range n, X ^ (d j - 1) with hf
  have z0 : ζ ≠ 0 := hζ.ne_zero hN.ne_zero
  have ev : aeval ζ f = 0 := by
    have : aeval ζ f * ζ = 0 := by
      simp only [hf, map_sub, map_sum, map_pow, aeval_X, sub_mul, Finset.sum_mul]
      rw [sub_eq_zero]
      have e1 : ∀ b : ℕ → ℕ, (∀ j, 0 < b j ∧ b j < N) →
          ∑ j ∈ Finset.range n, ζ ^ (b j - 1) * ζ = ∑ j ∈ Finset.range n, ζ ^ b j := fun b hb =>
        Finset.sum_congr rfl fun j _ => by rw [← pow_succ, Nat.sub_add_cancel (hb j).1]
      rw [e1 a ha, e1 d hd, h]
    exact (mul_eq_zero.1 this).resolve_right z0
  have c0 : f.coeff 0 ≠ 0 := by
    obtain ⟨j₀, hj, e⟩ := h1
    have A : (∑ j ∈ Finset.range n, (X : ℚ[X]) ^ (a j - 1)).coeff 0 = 0 := by
      rw [finsetSum_coeff]
      refine Finset.sum_eq_zero fun j hj => ?_
      rw [coeff_X_pow, if_neg]
      have := (ha j).1
      have := hno j (Finset.mem_range.1 hj)
      omega
    have B : 0 < (∑ j ∈ Finset.range n, (X : ℚ[X]) ^ (d j - 1)).coeff 0 := by
      rw [finsetSum_coeff]
      refine Finset.sum_pos' (fun j _ => ?_) ⟨j₀, Finset.mem_range.2 hj, ?_⟩
      · rw [coeff_X_pow]; split_ifs <;> norm_num
      · rw [coeff_X_pow, e]; norm_num
    rw [hf, coeff_sub, A]
    linarith
  have fn : f ≠ 0 := fun e => c0 (by rw [e, coeff_zero])
  have dg := minpoly.degree_le_of_ne_zero ℚ ζ fn ev
  have nd := natDegree_le_natDegree dg
  rw [← cyclotomic_eq_minpoly_rat hζ hN.pos, natDegree_cyclotomic, Nat.totient_prime hN] at nd
  have up : f.natDegree ≤ N - 2 := by
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_) <;>
    · refine natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
      rw [natDegree_X_pow]
      first
        | (have := ha j; omega)
        | (have := hd j; omega)
  have := hN.two_le
  omega

lemma memPowersMod_of_mem_gal_K0 {N n u : ℕ} (hp : Par N n u) (hN : N.Prime) {t : G} (ht : t ∈ Gal (K0 N n u))
    {b : ZMod N} (hb : DworkFamily.ActsOnRootsOfUnityByPow N t b) : MemPowersMod N n u b := by
  have : Fact N.Prime := ⟨hN⟩
  obtain ⟨ζ, hζ⟩ := ex_prim hN
  have n0 : 0 < n := hp.np.pos
  have un : (u : ZMod N) ^ n = 1 := hp.ord ▸ pow_orderOf_eq_one _
  have u0 : (u : ZMod N) ≠ 0 := fun e => by
    rw [e, zero_pow n0.ne'] at un
    exact zero_ne_one un
  have b0 : b ≠ 0 := fun e => by
    have := hb ζ hζ.pow_eq_one
    rw [e, ZMod.val_zero, pow_zero, map_eq_one_iff _ t.injective] at this
    exact hζ.ne_one hN.one_lt this
  have fix : t (∑ j ∈ Finset.range n, ζ ^ (u ^ j)) = ∑ j ∈ Finset.range n, ζ ^ (u ^ j) :=
    CharactersWithLocalConditions.mem_Gal.1 ht _ (IntermediateField.subset_adjoin _ _ ⟨ζ, hζ.pow_eq_one, rfl⟩)
  have red : ∀ m, ζ ^ m = ζ ^ (m % N) := fun m => pow_eq_pow_mod m hζ.pow_eq_one
  have rng : ∀ (x : ℕ), ((x : ZMod N) ≠ 0) → 0 < x % N ∧ x % N < N := fun x hx =>
    ⟨Nat.pos_of_ne_zero fun e => hx ((ZMod.natCast_eq_zero_iff _ _).2 (Nat.dvd_of_mod_eq_zero e)),
      Nat.mod_lt _ hN.pos⟩
  have cb : ((b.val : ℕ) : ZMod N) = b := ZMod.natCast_zmod_val b
  have hA : ∀ j, ((b.val * u ^ j : ℕ) : ZMod N) ≠ 0 := fun j => by
    push_cast
    rw [cb]
    exact mul_ne_zero b0 (pow_ne_zero _ u0)
  have hD : ∀ j, ((u ^ j : ℕ) : ZMod N) ≠ 0 := fun j => by
    push_cast
    exact pow_ne_zero _ u0
  obtain ⟨j, hj, e⟩ := sum_pow_one (n := n) hN hζ (fun j => b.val * u ^ j % N) (fun j => u ^ j % N)
    (fun j => rng _ (hA j)) (fun j => rng _ (hD j))
    (by
      simp only [← red]
      rw [← fix, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_pow, hb ζ hζ.pow_eq_one, pow_mul])
    ⟨0, n0, by simpa using Nat.mod_eq_of_lt hN.one_lt⟩
  have e1 : b * (u : ZMod N) ^ j = 1 := by
    have := congrArg (Nat.cast : ℕ → ZMod N) e
    rw [ZMod.natCast_mod] at this
    push_cast at this
    rwa [cb] at this
  refine ⟨(n - j) % n, Nat.mod_lt _ n0, ?_⟩
  rw [← hp.ord, pow_mod_orderOf, hp.ord]
  have e2 : (u : ZMod N) ^ j * (u : ZMod N) ^ (n - j) = 1 := by
    rw [← pow_add, Nat.add_sub_cancel' hj.le, un]
  calc b = b * ((u : ZMod N) ^ j * (u : ZMod N) ^ (n - j)) := by rw [e2, mul_one]
    _ = (u : ZMod N) ^ (n - j) := by rw [← mul_assoc, e1, one_mul]

theorem omNeg_aux : Z.ConjActsByNeg := by
  intro L N n u fL hp hN hK s hs hs'
  have : Fact N.Prime := ⟨hN⟩
  obtain ⟨c, hc⟩ := hu.conj_ex
  have sc : s * c ∈ Gal L := fL.1.two s hs c (hu.conj_mem hc) hs' (fL.1.cx c hc)
  obtain ⟨b, hb⟩ := exists_actsOnRootsOfUnityByPow_of_prime hN (s * c)
  refine ⟨b, memPowersMod_of_mem_gal_K0 hp hN (Gal_anti hK sc) hb, fun z hz => ?_⟩
  have e1 : s z⁻¹ = z ^ b.val := by
    rw [← hb z hz, AlgEquiv.mul_apply, conj_root hc hN.pos hz]
  have z0 : z ≠ 0 := fun e => by
    rw [e, zero_pow hN.ne_zero] at hz
    exact zero_ne_one hz
  have e2 : z ^ (b.val + (-b).val) = 1 := by
    have : N ∣ b.val + (-b).val := (ZMod.natCast_eq_zero_iff _ _).1 (by push_cast; simp)
    obtain ⟨m, hm⟩ := this
    rw [hm, pow_mul, hz, one_pow]
  rw [map_inv₀] at e1
  rw [pow_add] at e2
  rw [← e1] at e2
  have sz : s z ≠ 0 := (_root_.map_ne_zero _).2 z0
  field_simp at e2
  exact e2.symm

end DworkFamily.SolubleExtensionTower
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DworkFamily.SolubleExtensionTower
open PolarisedDeformation

lemma mem_Gal_cyc {N : ℕ} {g : G} (h : ∀ z : Qb, z ^ N = 1 → g z = z) : g ∈ Gal (cyc N) :=
  CharactersWithLocalConditions.mem_Gal.2 ((IntermediateField.forall_mem_adjoin_smul_eq_self_iff ℚ (S := {z : Qb | z ^ N = 1}) g).2 h)

lemma comm_root {N : ℕ} (hN : N.Prime) (a b : G) {z : Qb} (hz : z ^ N = 1) : a (b z) = b (a z) := by
  obtain ⟨i, hi⟩ := exists_actsOnRootsOfUnityByPow_of_prime hN a
  obtain ⟨j, hj⟩ := exists_actsOnRootsOfUnityByPow_of_prime hN b
  rw [hi z hz, hj z hz, map_pow, map_pow, hi z hz, hj z hz, ← pow_mul, ← pow_mul, mul_comm]

lemma comm_cyc {N : ℕ} (hN : N.Prime) (a b : G) : (b * a)⁻¹ * (a * b) ∈ Gal (cyc N) :=
  mem_Gal_cyc fun z hz => by
    rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, comm_root hN a b hz, ← AlgEquiv.mul_apply b a,
      ← AlgEquiv.mul_apply, inv_mul_cancel]
    rfl

lemma norm_cyc {N : ℕ} (hN : N.Prime) {M : Fld} (hM : M ≤ cyc N) (a : G) {g : G} (hg : g ∈ Gal M) :
    a * g * a⁻¹ ∈ Gal M := by
  have := comm_cyc hN a (g * a⁻¹)
  have e : (g * a⁻¹ * a)⁻¹ * (a * (g * a⁻¹)) = g⁻¹ * (a * g * a⁻¹) := by group
  rw [e] at this
  have h2 := mul_mem hg (Gal_anti hM this)
  simpa using h2

lemma conj_sq {c : G} (hc : GreenbergWilesCohomology.Conj c) (x : Qb) : c (c x) = x := by
  obtain ⟨φ, hφ⟩ := hc
  apply φ.injective
  rw [hφ, hφ, Complex.conj_conj]

lemma conj_cyc {N : ℕ} (hN : N.Prime) {c c' : G} (hc : GreenbergWilesCohomology.Conj c) (hc' : GreenbergWilesCohomology.Conj c') :
    c'⁻¹ * c ∈ Gal (cyc N) :=
  mem_Gal_cyc fun z hz => by
    rw [AlgEquiv.mul_apply, conj_root hc hN.pos hz, ← conj_root hc' hN.pos hz,
      ← AlgEquiv.mul_apply, inv_mul_cancel]
    rfl

section
variable {L M : Fld} {N : ℕ}

lemma agree (hL : Fd L) (hN : N.Prime) (hM : M ≤ cyc N) {c c' : G} (hc : GreenbergWilesCohomology.Conj c) (hc' : GreenbergWilesCohomology.Conj c')
    {x : Qb} (hx : x ∈ L ⊔ M) : c x = c' x := by
  have n' : c'⁻¹ ∉ Gal L := fun h => hL.1.cx c' hc' (by simpa using inv_mem h)
  have t : c'⁻¹ * c ∈ Gal (L ⊔ M) := mem_Gal_sup.2
    ⟨hL.1.two _ (inv_mem (hu.conj_mem hc')) _ (hu.conj_mem hc) n' (hL.1.cx c hc),
      Gal_anti hM (conj_cyc hN hc hc')⟩
  have := CharactersWithLocalConditions.mem_Gal.1 t x hx
  rw [AlgEquiv.mul_apply] at this
  have h2 : c' (c'⁻¹ (c x)) = c x := by
    rw [← AlgEquiv.mul_apply, mul_inv_cancel]
    rfl
  rw [← h2, this]

lemma stable (hL : Fd L) (hN : N.Prime) (hM : M ≤ cyc N) (fE : FiniteDimensional ℚ (L ⊔ M : Fld))
    {c : G} (hc : GreenbergWilesCohomology.Conj c) {x : Qb} (hx : x ∈ L ⊔ M) : c x ∈ L ⊔ M := by
  refine mem_of_fixed fun g hg => ?_
  obtain ⟨g1, g2⟩ := mem_Gal_sup.1 hg
  have hs : c⁻¹ ∈ Gal (kp L) := inv_mem (hu.conj_mem hc)
  have ns : c⁻¹ ∉ Gal L := fun h => hL.1.cx c hc (by simpa using inv_mem h)
  have gk := Gal_anti hL.1.le g1
  have h1 : c⁻¹ * g * c⁻¹⁻¹ ∈ Gal L := hL.1.two _ (mul_mem hs gk) _ (inv_mem hs)
    (fun h => ns (by simpa using mul_mem h (inv_mem g1)))
    (fun h => ns (by simpa using inv_mem h))
  have h2 := norm_cyc hN hM c⁻¹ g2
  have h3 := CharactersWithLocalConditions.mem_Gal.1 (mem_Gal_sup.2 ⟨h1, h2⟩) x hx
  have h4 : c⁻¹ (g (c x)) = x := by simpa [AlgEquiv.mul_apply] using h3
  have h5 := congrArg c h4
  simpa [← AlgEquiv.mul_apply] using h5

lemma apply_eq_self_or_eq_conj (hL : Fd L) (hN : N.Prime) (hM : M ≤ cyc N) (fE : FiniteDimensional ℚ (L ⊔ M : Fld))
    {c : G} (hc : GreenbergWilesCohomology.Conj c) {g : G} (hg : g ∈ Gal (kp (L ⊔ M))) {x : Qb} (hx : x ∈ L ⊔ M) :
    g x = x ∨ g x = c x := by
  have cx := stable hL hN hM fE hc hx
  have s1 : x + c x ∈ kp (L ⊔ M) := hf.mem_maximalRealSubfield_iff₂.2 ⟨add_mem hx cx, fun c' hc' => by
    rw [map_add, agree hL hN hM hc' hc hx, agree hL hN hM hc' hc cx, conj_sq hc, add_comm]⟩
  have s2 : x * c x ∈ kp (L ⊔ M) := hf.mem_maximalRealSubfield_iff₂.2 ⟨mul_mem hx cx, fun c' hc' => by
    rw [map_mul, agree hL hN hM hc' hc hx, agree hL hN hM hc' hc cx, conj_sq hc, mul_comm]⟩
  have e1 := CharactersWithLocalConditions.mem_Gal.1 hg _ s1
  have e2 := CharactersWithLocalConditions.mem_Gal.1 hg _ s2
  rw [map_add] at e1
  rw [map_mul] at e2
  have : (g x - x) * (g x - c x) = 0 := by
    linear_combination (g x) * e1 - e2
  rcases mul_eq_zero.1 this with h | h
  · exact Or.inl (sub_eq_zero.1 h)
  · exact Or.inr (sub_eq_zero.1 h)

lemma acts_conj (hL : Fd L) (hN : N.Prime) (hM : M ≤ cyc N) (fE : FiniteDimensional ℚ (L ⊔ M : Fld))
    {c : G} (hc : GreenbergWilesCohomology.Conj c) {g : G} (hg : g ∈ Gal (kp (L ⊔ M))) (gn : g ∉ Gal (L ⊔ M)) {x : Qb}
    (hx : x ∈ L ⊔ M) : g x = c x := by
  obtain ⟨y, hy, gy⟩ : ∃ y ∈ L ⊔ M, g y ≠ y := by
    by_contra h
    push Not at h
    exact gn (CharactersWithLocalConditions.mem_Gal.2 h)
  have d : ∀ {w : Qb}, w ∈ L ⊔ M → g w = w ∨ g w = c w := fun h => apply_eq_self_or_eq_conj hL hN hM fE hc hg h
  have y1 : g y = c y := (d hy).resolve_left gy
  rcases d hx with h | h
  · rcases d (add_mem hy hx) with h' | h'
    · rw [map_add, h, add_left_inj] at h'
      exact absurd h' gy
    · rw [map_add, map_add, y1, h, add_right_inj] at h'
      exact h.trans h'
  · exact h

theorem fd_sup_of_le_cyclotomic₂ (hL : Fd L) (hN : N.Prime) (hM : M ≤ cyc N)
    (hs : ∀ P : Ideal Zb, P.IsMaximal → (N : Zb) ∈ P → Spl L P) : Fd (L ⊔ M) := by
  have f1 := fd_cyc hN.pos
  have fL := hL.1.fd
  have fM : FiniteDimensional ℚ M := FiniteDimensional.of_injective
    (IntermediateField.inclusion hM).toLinearMap (IntermediateField.inclusion_injective hM)
  have fE : FiniteDimensional ℚ (L ⊔ M : Fld) := inferInstance
  obtain ⟨c, hc⟩ := hu.conj_ex
  have cxE : ∀ c', GreenbergWilesCohomology.Conj c' → c' ∉ Gal (L ⊔ M) := fun c' hc' m =>
    hL.1.cx c' hc' (Gal_anti le_sup_left m)
  have two : ∀ g ∈ Gal (kp (L ⊔ M)), ∀ h ∈ Gal (kp (L ⊔ M)), g ∉ Gal (L ⊔ M) → h ∉ Gal (L ⊔ M) →
      g * h ∈ Gal (L ⊔ M) := fun g hg h hh gn hn => CharactersWithLocalConditions.mem_Gal.2 fun x hx => by
    rw [AlgEquiv.mul_apply, acts_conj hL hN hM fE hc hh hn hx,
      acts_conj hL hN hM fE hc hg gn (stable hL hN hM fE hc hx), conj_sq hc]
  have key : ∀ g ∈ Gal (kp (L ⊔ M)), g ∈ Gal L → g ∈ Gal (L ⊔ M) := fun g hg gL => by
    by_contra gn
    have := two g hg c (hu.conj_mem hc) gn (cxE c hc)
    exact hL.1.cx c hc (by simpa using mul_mem (inv_mem gL) (Gal_anti le_sup_left this))
  have kL : Gal (kp (L ⊔ M)) ≤ Gal (kp L) := Gal_anti (hu.totally_real_subfield_mono le_sup_left)
  refine ⟨⟨hf.totallyReal_maximalRealSubfield₂ _, inf_le_left, fE, two, cxE, fun P hP g hg => ?_⟩, ?_, ?_⟩
  · refine key g hg.2 ?_
    by_cases hNP : (N : Zb) ∈ P
    · exact hs P hP hNP ⟨Ine_le_Dec P hg.1, kL hg.2⟩
    · exact hL.1.unr P hP ⟨hg.1, kL hg.2⟩
  · obtain ⟨E, a, b, d⟩ := hL.2.1
    exact ⟨E, a, b.trans le_sup_left, d⟩
  · obtain ⟨m, x, a, b, d⟩ := hL.2.2
    exact ⟨m, x, a, le_sup_left (b := M) b, d⟩

end

end DworkFamily.SolubleExtensionTower
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Hecke IsGaloisCharacterOfHecke)

noncomputable section
namespace DworkFamily
open PolarisedDeformation
namespace PolarisedCharConj
set_option linter.unusedSectionVars false
variable {l : ℕ} [Fact l.Prime] {K : Fld} [NumberField K]

theorem prime_eq {P : Ideal Zb} (hP : P.IsMaximal) {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (h1 : (p : Zb) ∈ P) (h2 : (q : Zb) ∈ P) : p = q := by
  by_contra ne
  obtain ⟨a, b, h⟩ := Nat.isCoprime_iff_coprime.2 ((Nat.coprime_primes hp hq).2 ne)
  have e : (a : Zb) * (p : Zb) + (b : Zb) * (q : Zb) = 1 := by
    simpa using congrArg (Int.castRingHom Zb) h
  exact hP.ne_top ((Ideal.eq_top_iff_one _).2 (e ▸ P.add_mem (P.mul_mem_left _ h1) (P.mul_mem_left _ h2)))

theorem pol_tr (hF : Fd K) {l' : ℕ} [Fact l'.Prime] {ι : Ql l ≃+* ℂ} {ι' : Ql l' ≃+* ℂ} {χ : Hecke K}
    {μ : G → Ql l} {μ' : G → Ql l'} (hc : IsGaloisCharacterOfHecke ι χ μ) (hc' : IsGaloisCharacterOfHecke ι' χ μ')
    (hp : ∀ c, AutomorphicRepresentationsGL.IsCx c → ∀ g ∈ Gal K, μ g * μ (c * g * c⁻¹) = 1) {c : G} (hx : AutomorphicRepresentationsGL.IsCx c) {g : G}
    (hg : g ∈ Gal K) : μ' g * μ' (c * g * c⁻¹) = 1 := by
  obtain ⟨cm, -⟩ := PolarisedDeformation.fd_cm K hF
  have e : AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers.hcj χ (IsCMField.complexConj K).toRingEquiv = χ.pow (-1) :=
    LocalCoefficients.Lift.rc_inj (LocalCoefficients.Lift.isRC_conj hc (AutomorphicRepresentationsGL.La.cc_eq hx) fun g hg => PolarisedDeformation.quotientKrullDim.conj_mem_gal_of_isCx hx hg) (LocalCoefficients.Lift.rc_inv hc)
      fun g hg => eq_inv_of_mul_eq_one_right (hp c hx g hg)
  have r1 := LocalCoefficients.Lift.isRC_conj (σ := (IsCMField.complexConj K).toRingEquiv) hc' (AutomorphicRepresentationsGL.La.cc_eq hx) fun g hg => PolarisedDeformation.quotientKrullDim.conj_mem_gal_of_isCx hx hg
  rw [e] at r1
  have h := LocalCoefficients.Gal.rc_uniq r1 (LocalCoefficients.Lift.rc_inv hc') g hg
  rw [h]
  exact mul_inv_cancel₀ (LocalCoefficients.Lift.chr_ne hc'.1 hg)

theorem character_conj_eq {l' : ℕ} [Fact l'.Prime] {ν : G → (Ol l')ˣ} (h : TensorProductLifting.IsCh (Gal K) ν) {t x : G} (ht : t ∈ Gal K)
    (hx : x ∈ Gal K) : ν (t * x * t⁻¹) = ν x := by
  have h1 := h.1 _ ((Gal K).mul_mem ht hx) _ ((Gal K).inv_mem ht)
  have h2 := h.1 _ ht _ hx
  have h3 := h.1 _ ht _ ((Gal K).inv_mem ht)
  have h4 := h.1 _ (Gal K).one_mem _ (Gal K).one_mem
  rw [mul_one] at h4
  have h5 : ν 1 = 1 := left_eq_mul.1 h4
  rw [mul_inv_cancel, h5] at h3
  rw [h1, h2, mul_comm (ν t), mul_assoc, ← h3, mul_one]

theorem one_of_c1 {θ : G → (Ol l)ˣ} {g : G} (h : c1 θ g = 1) : ((θ g : Ol l) : Ql l) = 1 := by
  have := PolarisedDeformation.quotientKrullDim.c1_val θ g
  unfold AutomorphyLiftingStatement.gen at this
  rw [h] at this
  simpa using this.symm

end PolarisedCharConj
namespace Z
open PolarisedCharConj

theorem chW : ChW := by
  intro l _ K _ ι e θ w hF hr polarization_condition hdR
  obtain ⟨η, a, ν, hc, hw, hν, he⟩ := PolarisedDeformation.quotientKrullDim.setup ι θ hr fun P hP hl => ⟨_, hdR P hP hl⟩
  have hA : ∀ φ : Qb →+* ℂ, a (φ.comp (algebraMap K Qb)) = w φ := fun φ => by
    have h := PolarisedDeformation.quotientKrullDim.ht_eq (w := fun j => w (ι.toRingHom.comp j)) hν he hdR (ι.symm.toRingHom.comp φ)
    have e1 : ι.toRingHom.comp (ι.symm.toRingHom.comp φ) = φ := by ext x; simp
    calc a (φ.comp (algebraMap K Qb))
        = a (ι.toRingHom.comp ((ι.symm.toRingHom.comp φ).comp (algebraMap K Qb))) := by
          rw [← RingHom.comp_assoc, e1]
      _ = w (ι.toRingHom.comp (ι.symm.toRingHom.comp φ)) := h
      _ = w φ := by rw [e1]
  obtain ⟨B, hB⟩ := AutomorphicRepresentationsGL.GaloisRepresentationBasics.cof_ae inferInstance (LocalCoefficients.BaseChangeRankOne.unr_ae η)
  have hm : IsGaloisCharacterOfHecke ι (η.mul (AutomorphicRepresentationsGL.Hecke.abs K (e : ℂ))) (fun g => ((θ g : Ol l) : Ql l) * eps l g ^ (e : ℤ)) :=
    LocalCoefficients.Lift.rc_mul hc (LocalCoefficients.Gal.rc_abs (e : ℤ))
  have hp0 : ∀ c, AutomorphicRepresentationsGL.IsCx c → ∀ g ∈ Gal K, (((θ g : Ol l) : Ql l) * eps l g ^ (e : ℤ)) *
      (((θ (c * g * c⁻¹) : Ol l) : Ql l) * eps l (c * g * c⁻¹) ^ (e : ℤ)) = 1 := fun c hc' g hg => by
    obtain ⟨cm, -⟩ := PolarisedDeformation.fd_cm K hF
    have h := polarization_condition c (PolarisedDeformation.kb.conj_mem hc') (PolarisedDeformation.quotientKrullDim.complexConj_not_mem_gal₄ hc') g hg
    rw [PolarisedDeformation.quotientKrullDim.eps_conj, ← h, two_mul, pow_add, zpow_natCast]; ring
  refine ⟨B, fun l' _ ι' => ?_⟩
  obtain ⟨ν', hν'⟩ := LocalCoefficients.rChar η a (LocalCoefficients.alg_of_wt hw) ι'
  have hm' : IsGaloisCharacterOfHecke ι' (η.mul (AutomorphicRepresentationsGL.Hecke.abs K (e : ℂ))) (fun g => ((ν' g : Ol l') : Ql l') * eps l' g ^ (e : ℤ)) :=
    LocalCoefficients.Lift.rc_mul hν'.rc (LocalCoefficients.Gal.rc_abs (e : ℤ))
  have one' : ∀ {g : G}, ((ν' g : Ol l') : Ql l') = 1 → ν' g = 1 := fun h => Units.ext (Subtype.ext (by simpa using h))
  have one0 : ∀ {g : G}, ((θ g : Ol l) : Ql l) = 1 → θ g = 1 := fun h => Units.ext (Subtype.ext (by simpa using h))
  refine ⟨ν', WeilDeligneTheory.A.isRep_rankOne_iff_isWeilCharacter.2 hν'.ch, fun s hs hs' g hg => ?_, ⟨B, fun P hP o hl hl' => ?_⟩, fun P hP hl hl' hU => ?_,
    fun hlB P hP hl => ?_⟩
  · obtain ⟨cm, -⟩ := PolarisedDeformation.fd_cm K hF
    obtain ⟨c, hx⟩ := AutomorphicRepresentationsGL.La.exists_complexConjugation₂
    have hcK : c ∉ Gal K := PolarisedDeformation.quotientKrullDim.complexConj_not_mem_gal₄ hx
    have ht : s * c⁻¹ ∈ Gal K := hF.1.two _ hs _ ((Gal (kp K)).inv_mem (PolarisedDeformation.kb.conj_mem hx)) hs'
      fun h => hcK (by simpa using (Gal K).inv_mem h)
    have hcg := PolarisedDeformation.quotientKrullDim.conj_mem_gal_of_isCx hx hg
    have e1 : s * g * s⁻¹ = (s * c⁻¹) * (c * g * c⁻¹) * (s * c⁻¹)⁻¹ := by group
    have e2 : ν' (s * g * s⁻¹) = ν' (c * g * c⁻¹) := by rw [e1]; exact character_conj_eq hν'.ch ht hcg
    have h := pol_tr hF hm hm' hp0 hx hg
    simp only [PolarisedDeformation.quotientKrullDim.eps_conj] at h
    rw [e2, two_mul, pow_add, ← h, ← zpow_natCast]; ring
  · have u := hB P hP o hP
    refine ⟨fun g hg => PolarisedDeformation.quotientKrullDim.c1_one θ (one0 (PolarisedDeformation.quotientKrullDim.reciprocityChar_eq_one_on_inertia hc hP hl u hg)),
      fun g hg => PolarisedDeformation.quotientKrullDim.c1_one ν' (one' (PolarisedDeformation.quotientKrullDim.reciprocityChar_eq_one_on_inertia hν'.rc hP hl' u hg)), fun φ hφ => ?_⟩
    have m : φ⁻¹ ∈ (AutomorphicRepresentationsGL.ptk K P hP).W := inv_mem (Subgroup.subset_closure hφ)
    exact (hc.2 P hP hl ⟨_, m⟩).trans (hν'.rc.2 P hP hl' ⟨_, m⟩).symm
  · intro g hg
    have m : g ∈ (AutomorphicRepresentationsGL.ptk K P hP).W := (WeilDeligneTheory.weil.le _).1 hg
    have h1 := (hν'.rc.2 P hP hl' ⟨_, m⟩).trans (hc.2 P hP hl ⟨_, m⟩).symm
    simp only at h1
    rw [one_of_c1 (hU g hg), map_one] at h1
    exact PolarisedDeformation.quotientKrullDim.c1_one ν' (one' (ι'.injective (h1.trans (map_one ι').symm)))
  · have o : Off B P := fun p hpB hp hpP => hlB (prime_eq hP hp Fact.out hpP hl ▸ hpB)
    have u := hB P hP o hP
    have h := LocalCoefficients.rChar_at_l hν' P hP hl
    have e3 : (fun j : Qb →+* Ql l' => ({a (ι'.toRingHom.comp (j.comp (algebraMap K Qb)))} : Multiset ℤ)) =
        fun j => {w (ι'.toRingHom.comp j)} := funext fun j => by
      rw [← RingHom.comp_assoc, hA]
    refine ⟨(h.2.2 fun x hx => u x ?_).2, e3 ▸ h.1⟩
    have v := SymplecticTransfer.norm_of_val _ (WeilDeligneTheory.F.completion_valued_eq_exp_neg_ord₂ x)
    rw [show WeilDeligneTheory.F.od x = 0 from hx] at v
    simp only [neg_zero, zpow_zero] at v
    exact v

end Z
end DworkFamily
end
end
