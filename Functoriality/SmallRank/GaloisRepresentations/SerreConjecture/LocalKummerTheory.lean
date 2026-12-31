import Functoriality.SmallRank.GaloisRepresentations.SerreConjecture.TeichmullerLift
import Functoriality.SmallRank.GaloisRepresentations.SerreConjecture.LocalNorms
import Functoriality.SmallRank.ClassFieldTheory.Reciprocity.Statement
import Functoriality.SmallRank.ClassFieldTheory.Reciprocity.LocalHerbrandQuotients
section
open scoped Matrix Pointwise Classical Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Filter
open WeilDeligneTheory WeilDeligneTheory.F ClassFieldsTheory ClassFieldsTheory.LT
open TotallyRealModularity.P.H TotallyRealModularity.H.r TotallyRealModularity.Q
open TotallyRealModularity.G (ek)
noncomputable section
namespace TotallyRealModularity.H.qb
variable {l : ℕ} [hl : Fact l.Prime] {x y : Pt} {j : Qb →+* Ql l} {e : x.K →+* Ql l} {e' : y.K →+* Ql l} {ζ : Qb}
def zeta (j : Qb →+* Ql l) (ζ : Qb) (a : ZMod l) : Ql l := j (zp ζ a)
variable (z : IsPrimitiveRoot ζ l) (h : T.Emb x j e) {f f' : G → ZMod l} {a a' : x.Kˣ}
include z h
end TotallyRealModularity.H.qb
end
end
section
open scoped Matrix Pointwise Classical Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Filter
open WeilDeligneTheory WeilDeligneTheory.F ClassFieldsTheory ClassFieldsTheory.LT
open TotallyRealModularity.P.H TotallyRealModularity.H.r TotallyRealModularity.Q
open TotallyRealModularity.G (ek)
noncomputable section
namespace TotallyRealModularity.H.qb
variable {l : ℕ} [hl : Fact l.Prime] {x : Pt} {j : Qb →+* Ql l} {e : x.K →+* Ql l} {ζ : Qb}
def IsHomToZMod {A : Type} [CommGroup A] (ω : A → ZMod l) : Prop := ∀ a b, ω (a * b) = ω a + ω b
section grp
variable {A : Type} [CommGroup A] {ω : A → ZMod l}
lemma card_eq_pow_finrank_zmod (V : Type) [AddCommGroup V] [Module (ZMod l) V] [Finite V] : Nat.card V = l ^ Module.finrank (ZMod l) V := by
  have : Module.Finite (ZMod l) V := Module.Finite.of_finite
  rw [Module.natCard_eq_pow_finrank (K := ZMod l), Nat.card_zmod]
lemma exists_additive_injective_of_card_le_pow (V : Type) [AddCommGroup V] [Module (ZMod l) V] [Finite V] {m : ℕ} (h : Nat.card V ≤ l ^ m) :
    ∃ f : V → Fin m → ZMod l, (∀ a b, f (a + b) = f a + f b) ∧ Function.Injective f := by
  have : Module.Finite (ZMod l) V := Module.Finite.of_finite
  rw [card_eq_pow_finrank_zmod (l := l), Nat.pow_le_pow_iff_right hl.out.one_lt] at h
  obtain ⟨f, hf⟩ := (finrank_le_iff_exists_linearMap (R := ZMod l) (M := V) (M' := Fin m → ZMod l)).1
    (by rw [Module.finrank_fin_fun]; exact h)
  exact ⟨f, map_add f, hf⟩
lemma dual (H : Subgroup A) (hH : ∀ a, a ^ l ∈ H) {m : ℕ} (h0 : H.index ≠ 0) (hm : H.index ≤ l ^ m) :
    ∃ ω : Fin m → A → ZMod l, (∀ k, IsHomToZMod (ω k)) ∧ ∀ a, (∀ k, ω k a = 0) ↔ a ∈ H := by
  have tor : ∀ v : Additive (A ⧸ H), l • v = 0 := fun v => by
    obtain ⟨a, e⟩ := QuotientGroup.mk_surjective v.toMul
    change v.toMul ^ l = 1
    rw [← e, ← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]; exact hH a
  have : NeZero l := ⟨hl.out.ne_zero⟩
  let _ : Module (ZMod l) (Additive (A ⧸ H)) := AddCommMonoid.zmodModule tor
  have : Finite (A ⧸ H) := Nat.finite_of_card_ne_zero h0
  have : Finite (Additive (A ⧸ H)) := ‹Finite (A ⧸ H)›
  obtain ⟨f, fa, hf⟩ := exists_additive_injective_of_card_le_pow (l := l) (Additive (A ⧸ H)) (m := m) hm
  refine ⟨fun k a => f (Additive.ofMul (a : A ⧸ H)) k, fun k a b => ?_, fun a => ?_⟩
  · show f (Additive.ofMul ((a * b : A) : A ⧸ H)) k = _
    rw [QuotientGroup.mk_mul, ofMul_mul, fa]; rfl
  have f0 : f 0 = 0 := by simpa using fa 0 0
  rw [← QuotientGroup.eq_one_iff, ← ofMul_eq_zero]
  conv_rhs => rw [← hf.eq_iff, f0, funext_iff]
  rfl
end grp
lemma ord_pos_of_mem (m : (l : Zb) ∈ x.P) : 0 < od (K.nu hl.out.pos x.v) := by
  have : (l : 𝓞 x.k) ∈ x.v.asIdeal := by rw [← x.ov, Ideal.mem_under, map_natCast]; exact m
  have h := (x.v.valuation_lt_one_iff_mem (K := x.k) _).2 this
  have e : Valued.v (algebraMap x.k (FinitePlaceCompletion x.v) ((l : 𝓞 x.k) : x.k)) = Valued.v (K.nu hl.out.pos x.v : FinitePlaceCompletion x.v) := by
    rw [K.nu_val]; congr 1; simp
  rw [← val_alg, e, completion_valued_eq_exp_neg_ord₂, ← WithZero.exp_zero, WithZero.exp_lt_exp] at h
  omega
lemma q_deg (m : (l : Zb) ∈ x.P) :
    Ideal.absNorm x.v.asIdeal ^ (od (K.nu hl.out.pos x.v)).toNat ≤ l ^ PerfectRingCohomology.deg l x.k x.P := by
  have := x.fd
  have := x.max
  let o := ptP ⊥ inferInstance x.P x.max
  have le : o.IsLocalExtension x := ⟨bot_le, rfl⟩
  obtain ⟨f, f0, hf⟩ := exists_residueCard_eq_pow₃ (k := ⊥) (k' := x.k) bot_le x.P
  obtain ⟨g, hg⟩ := (liesOver_inclusion_of_le le).ex
  have a1 := L.ex_val hg (L.val_e le) (K.nu hl.out.pos o.v : o.K)
  rw [K.nu_val, map_natCast, ← K.nu_val hl.out.pos, ← K.nu_val hl.out.pos, completion_valued_eq_exp_neg_ord₂, completion_valued_eq_exp_neg_ord₂, ← WithZero.exp_nsmul,
    WithZero.exp_inj] at a1
  have a2 := L.relIndex_eq_inertia_relIndex_mul le f0 hf
  have a3 := K.prod_norm hl.out.pos {o.v}
  rw [Finset.prod_singleton, ← (weil.phi o).2.2.2, show Module.finrank ℚ o.k = 1 from IntermediateField.finrank_bot,
    pow_one] at a3
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (ord_pos_of_mem (x := o) m).le
  generalize (LocalInertiaGroup x.k o.P).relIndex (LocalInertiaGroup o.k o.P) = E at a1 a2
  have a4 : od (K.nu hl.out.pos x.v) = (E * n : ℕ) := by
    rw [hn] at a1; simpa using a1
  rw [hn, Int.toNat_natCast] at a3
  obtain ⟨j, hj⟩ := (PadicHodge.trans l).ex x.P x.max m
  have : Finite (x.k →+* Ql l) := Finite.of_equiv _ (RingHom.equivRatAlgHom (R := x.k) (S := Ql l)).symm
  have a5 : x.D.relIndex o.D ≤ PerfectRingCohomology.deg l x.k x.P := by
    rw [PerfectRingCohomology.deg, ← Nat.card_coe_set_eq]
    refine Nat.card_le_card_of_injective (fun t : o.D ⧸ x.D.subgroupOf o.D => (⟨(j.comp (ot t : Qb →+* Qb)).comp (algebraMap x.k Qb),
      _, PadicHodge.Ind.smul (by rw [show ot t • x.P = x.P from mem_Dec.1 (Subgroup.mem_inf.1 (cosetRep_mem t)).1]; exact hj), fun _ => rfl⟩ : PerfectRingCohomology.Emb l x.k x.P)) fun t t' H => ?_
    rw [← t.out_eq', ← t'.out_eq']
    refine QuotientGroup.eq.2 ⟨(Dec x.P).mul_mem ((Dec x.P).inv_mem (Subgroup.mem_inf.1 (cosetRep_mem t)).1)
      (Subgroup.mem_inf.1 (cosetRep_mem t')).1, mem_Gal.2 fun a ha => ?_⟩
    have : ot t a = ot t' a := j.injective (DFunLike.congr_fun (congrArg Subtype.val H) ⟨a, ha⟩)
    change (ot t)⁻¹ (ot t' a) = a
    rw [← this]; exact (ot t).symm_apply_apply a
  rw [a4, Int.toNat_natCast, ← (weil.phi x).2.2.2, Pt.q, show GaloisComparison.qq x.k x.P = o.q ^ f from hf, ← pow_mul,
    show f * (E * n) = n * (E * f) by ring, pow_mul]
  exact (Nat.pow_le_pow_left a3 _).trans (Nat.pow_le_pow_right hl.out.pos (a2 ▸ a5))
end TotallyRealModularity.H.qb
end
end
section
open scoped Matrix Pointwise Classical Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Filter
open WeilDeligneTheory WeilDeligneTheory.F ClassFieldsTheory ClassFieldsTheory.LT
open TotallyRealModularity.P.H TotallyRealModularity.H.r TotallyRealModularity.Q
open TotallyRealModularity.G (ek)
open Module
noncomputable section
namespace TotallyRealModularity.H.qb
variable {l : ℕ} [hl : Fact l.Prime] {x : Pt} {j : Qb →+* Ql l} {e : x.K →+* Ql l} {ζ : Qb}
abbrev algKl (l : ℕ) [Fact l.Prime] : Algebra (ZMod l) (kl l) := ZMod.algebra (kl l) l
attribute [local instance] algKl
lemma val_alg (r : ZMod l) : ((r.val : ℕ) : kl l) = algebraMap (ZMod l) (kl l) r := ZMod.natCast_val _
end TotallyRealModularity.H.qb
end
end
