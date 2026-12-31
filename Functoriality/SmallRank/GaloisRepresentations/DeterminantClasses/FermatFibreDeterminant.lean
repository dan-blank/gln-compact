import Functoriality.SmallRank.EtaleCohomology.DworkFamily.PowerSums
import Functoriality.SmallRank.GaloisRepresentations.FontaineMazurPrimeRank.BigResidualImageStatement
import Functoriality.SmallRank.GaloisRepresentations.FontaineMazurPrimeRank.CyclotomicTower
import Functoriality.SmallRank.AutomorphicForms.DworkAutomorphy.InducedCharacter
import Functoriality.SmallRank.GaloisRepresentations.FontaineMazurPrimeRank.CyclotomicSubgroups
import Functoriality.SmallRank.GaloisRepresentations.DworkMonodromy.MonodromyElements
import Functoriality.SmallRank.EtaleCohomology.DworkFamily.SymmetrisedLatticeAction
import Functoriality.SmallRank.GaloisRepresentations.FontaineMazurCompatibleSystems.Hypotheses
import Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.IntermediateStatements
import Functoriality.SmallRank.AutomorphicForms.DworkAutomorphy.CharactersOverTowers
import Functoriality.SmallRank.GaloisRepresentations.FontaineMazurCompatibleSystems.ChoiceOfFields
import Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.SupercuspidalBaseChange
import Functoriality.SmallRank.EtaleCohomology.DworkFamily.FibreRepresentation
import Functoriality.SmallRank.GaloisRepresentations.FontaineMazurPrimeRank.QuadraticStep
import Functoriality.SmallRank.AutomorphicForms.BrauerDescent.Statement
section

open scoped Classical Pointwise Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement PolarisedDeformation
noncomputable section
namespace DworkFamily.Q.FermatFibreDeterminant
open DworkFamily

variable {N n u p : ℕ} [Fact p.Prime] {j : Qb →+* Ql p} {J : Jac p j}

lemma k0_le (N n u : ℕ) : K0 N n u ≤ cyc N := by
  refine IntermediateField.adjoin_le_iff.2 ?_
  rintro y ⟨z, hz, rfl⟩
  refine sum_mem fun i _ => IntermediateField.subset_adjoin _ _ ?_
  show (z ^ u ^ i) ^ N = 1
  rw [← pow_mul, mul_comm, pow_mul, hz, one_pow]

lemma conj_cyc {s h : G} (hh : h ∈ Gal (cyc N)) : s⁻¹ * h * s ∈ Gal (cyc N) := by
  refine DworkFamily.F.Fr.gal_cyc_of fun z hz => ?_
  have h1 : (s z) ^ N = 1 := by rw [← map_pow, hz, map_one]
  have h2 := DworkFamily.F.Fr.gal_cyc_root hh h1
  show s⁻¹ (h (s z)) = z
  rw [h2]
  exact s.symm_apply_apply z

lemma det_tr {m : ℕ} (A B : Matrix (Fin m) (Fin m) (Ql p)) (h : ∀ k, 0 < k → (A ^ k).trace = (B ^ k).trace) :
    A.det = B.det := by
  obtain ⟨ι⟩ : Nonempty (Ql p ≃+* ℂ) := CellEstimates.HeckeCongruences.exists_iota p
  apply ι.injective
  have tr : ∀ (C : Matrix (Fin m) (Fin m) (Ql p)) k, (((ι : Ql p →+* ℂ).mapMatrix C) ^ k).trace = ι (C ^ k).trace := fun C k => by
    rw [← map_pow]
    simp [Matrix.trace, map_sum]
  have := DworkFamily.CyclotomicEmbeddingExponent.det_of_tr ((ι : Ql p →+* ℂ).mapMatrix A) ((ι : Ql p →+* ℂ).mapMatrix B) fun k hk => by
    rw [tr, tr, h k hk]
  have e : ∀ C : Matrix (Fin m) (Fin m) (Ql p), ((ι : Ql p →+* ℂ).mapMatrix C).det = ι C.det := fun C =>
    (RingHom.map_det (ι : Ql p →+* ℂ) C).symm
  rwa [e, e] at this

end DworkFamily.Q.FermatFibreDeterminant
end
end
section

open scoped Classical Pointwise Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement PolarisedDeformation
noncomputable section
namespace DworkFamily.Q.FermatFibreDeterminant
open DworkFamily DworkFamily.G.TeichmullerCharacterLift

variable {N n u p : ℕ} [Fact p.Prime] {j : Qb →+* Ql p} {J : Jac p j}

lemma map_integral_mem_padicIntegers (j : Qb →+* Ql p) (z : Zb) : j (algebraMap Zb Qb z) ∈ Ol p := by
  have h1 : IsIntegral ℤ (algebraMap Zb Qb z) := z.2
  have h2 : IsIntegral ℤ (j (algebraMap Zb Qb z)) := h1.map j.toIntAlgHom
  have h3 : IsIntegral (Ol p) (j (algebraMap Zb Qb z)) := h2.tower_top
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 h3
  rw [← hy]
  exact y.2

def integralClosureToPadicIntegers (j : Qb →+* Ql p) : Zb →+* Ol p where
  toFun z := ⟨j (algebraMap Zb Qb z), map_integral_mem_padicIntegers j z⟩
  map_one' := Subtype.ext (by simp)
  map_mul' x y := Subtype.ext (by simp)
  map_zero' := Subtype.ext (by simp)
  map_add' x y := Subtype.ext (by simp)

lemma coe_jz_eq_algebraMap (j : Qb →+* Ql p) (z : Zb) : ((integralClosureToPadicIntegers j z : Ol p) : Ql p) = j (algebraMap Zb Qb z) := rfl

instance char_k : CharP (kl p) p :=
  (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).2 (by
    have := DworkFamily.G.DworkRationalTraces.res_l p
    simpa using this)

lemma cop_ne {R : Type} [Field R] {a b : ℕ} (h : a.Coprime b) (ha : (a : R) = 0) : (b : R) ≠ 0 := fun hb => by
  obtain ⟨x, y, e⟩ := Nat.isCoprime_iff_coprime.2 h
  have := congrArg (Int.cast : ℤ → R) e
  push_cast at this
  rw [ha, hb] at this
  simp at this

lemma red_det {m : ℕ} (r : Rep m (Ol p)) (g : G) :
    (red r g).val.det = IsLocalRing.residue (Ol p) (r g).val.det :=
  (RingHom.map_det (IsLocalRing.residue (Ol p)) (r g).val).symm

end DworkFamily.Q.FermatFibreDeterminant
end
end
section

open scoped Classical Pointwise Matrix commutatorElement
open CharactersWithLocalConditions AutomorphyLiftingStatement PolarisedDeformation
noncomputable section
namespace DworkFamily.Q.FermatFibreDeterminant
open DworkFamily

variable {N n u p : ℕ} [Fact p.Prime] {j : Qb →+* Ql p} {J : Jac p j}

lemma exists_integral_eps_residue_eq_natCast (g : G) : ∃ (e : Ol p) (c : ℕ), ((e : Ol p) : Ql p) = eps p g ∧ IsLocalRing.residue (Ol p) e = c :=
  ⟨DworkFamily.G.DworkGenericSpecialisation.zO p _, _, rfl, DworkFamily.G.DworkGenericSpecialisation.res_z p _⟩

lemma gen_det {m : ℕ} (r : Rep m (Ol p)) (g : G) : (gen r g).val.det = (((r g).val.det : Ol p) : Ql p) :=
  (RingHom.map_det (algebraMap (Ol p) (Ql p)) (r g).val).symm

lemma eps_pow (g : G) (k : ℕ) : eps p (g ^ k) = eps p g ^ k := by
  induction k with
  | zero => simp [DworkFamily.G.DworkFibrePairingTrace.eps_one]
  | succ k ih => rw [pow_succ, pow_succ, LocalLiftingRing.B.eps_mul, ih]

theorem pol_det {m c : ℕ} {F' L : Fld} {r : Rep m (Ol p)} (polarization_condition : PolarisedDeformation.IsPolarisedOnTraces₂ c F' L (eps p) (gen r)) (hr : IsHom (Gal L) r)
    {s g : G} (hs : s ∈ Gal F') (hs' : s ∉ Gal L) (hg : g ∈ Gal L) (hc : s * g * s⁻¹ ∈ Gal L) :
    eps p g ^ (c * m) * (((r (s * g * s⁻¹)).val.det : Ol p) : Ql p) * (((r g).val.det : Ol p) : Ql p) = 1 := by
  have hgen : IsHom (Gal L) (gen r) := fun a ha b hb => by simp only [gen, hr a ha b hb, map_mul]
  have r1 : gen r 1 = 1 := by
    have h1 := hgen 1 (one_mem _) 1 (one_mem _)
    simpa using h1
  have pw : ∀ {x : G}, x ∈ Gal L → ∀ k, gen r (x ^ k) = gen r x ^ k := fun {x} hx k => by
    induction k with
    | zero => simpa using r1
    | succ k ih => rw [pow_succ, hgen _ (pow_mem hx k) _ hx, ih, pow_succ]
  set A := (gen r (s * g * s⁻¹)).val with hA
  set Bi := (gen r g⁻¹).val with hBi
  have hk : ∀ k, 0 < k → (((eps p g ^ c) • A) ^ k).trace = (Bi ^ k).trace := fun k _ => by
    have := polarization_condition s hs hs' (g ^ k) (pow_mem hg k)
    have e1 : s * g ^ k * s⁻¹ = (s * g * s⁻¹) ^ k := (conj_pow).symm
    have e2 : (g ^ k)⁻¹ = g⁻¹ ^ k := (inv_pow _ _).symm
    rw [e1, e2, pw hc, pw (inv_mem hg), eps_pow, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val] at this
    rw [smul_pow, Matrix.trace_smul, smul_eq_mul, ← pow_mul, mul_comm c k, pow_mul, ← hA, ← hBi] at *
    rw [← this]
  have hd := det_tr _ _ hk
  rw [Matrix.det_smul, Fintype.card_fin, ← pow_mul] at hd
  have hB : Bi.det * (gen r g).val.det = 1 := by
    rw [← Matrix.det_mul, hBi, ← Units.val_mul, ← hgen _ (inv_mem hg) _ hg, inv_mul_cancel, r1]
    simp
  rw [← gen_det, ← gen_det, ← hA, hd, hB]

end DworkFamily.Q.FermatFibreDeterminant

end
end
