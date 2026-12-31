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
lemma modCyclotomic_mul (g h : G) : eb l (g * h) = eb l g * eb l h := by simp only [eb, padicCyclotomic_mul, map_mul, Units.val_mul]
lemma modCyclotomic_one : eb l 1 = 1 := by
  have := modCyclotomic_mul (l := l) 1 1
  rw [mul_one] at this
  exact (mul_eq_left₀ (Units.ne_zero _)).1 this.symm
def gmSec (j : Qb →+* Ql l) (g : G) : PadicHodge.Γ l := Function.invFun (PadicHodge.res j) g
lemma gm_res (h : T.Emb x j e) {g : G} (hg : g ∈ x.D) : PadicHodge.res j (gmSec j g) = g :=
  Function.invFun_eq (LarsenPink.res_surj x.max h.1 hg.1)
lemma gm_mul (h : T.Emb x j e) {g g' : G} (a : g ∈ x.D) (a' : g' ∈ x.D) (u) : gmSec j (g * g') u = gmSec j g (gmSec j g' u) := by
  rw [← AlgEquiv.mul_apply]; congr 2
  exact ((PadicHodge.trans l).inj j).1 (by rw [map_mul, gm_res h a, gm_res h a', gm_res h (mul_mem a a')])
lemma gm_j (h : T.Emb x j e) {g : G} (a : g ∈ x.D) (u) : gmSec j g (j u) = j (g u) := by rw [← PadicHodge.res_spec, gm_res h a]
lemma gm_e (h : T.Emb x j e) {g : G} (a : g ∈ x.D) (u) : gmSec j g (e u) = e u :=
  (mem_decompositionSubgroup_iff_fixes h).1 (by rw [PadicHodge.localGaloisComap, Subgroup.mem_comap, gm_res h a]; exact a) u
lemma gm_fix (h : T.Emb x j e) {s : Ql l} (H : ∀ g ∈ x.D, gmSec j g s = s) : ∃ a, e a = s :=
  mem_of_fix h.2.1 e.fieldRange (fun a => ⟨a, rfl⟩) fun δ m => by
    have := H _ ((mem_decompositionSubgroup_iff_fixes h).2 fun a => m _ ⟨a, rfl⟩)
    rwa [gmSec, Function.leftInverse_invFun ((PadicHodge.trans l).inj j).1] at this
def zeta (j : Qb →+* Ql l) (ζ : Qb) (a : ZMod l) : Ql l := j (zp ζ a)
lemma zeta_add₂ (z : IsPrimitiveRoot ζ l) (a b : ZMod l) : zeta j ζ (a + b) = zeta j ζ a * zeta j ζ b := by
  rw [zeta, zmodPow_add z.pow_eq_one, map_mul]; rfl
lemma zeta_ne_zero₂ (z : IsPrimitiveRoot ζ l) (a : ZMod l) : zeta j ζ a ≠ 0 := (map_ne_zero _).2 (zmodPow_ne_zero z.pow_eq_one a)
lemma zeta_pow₂ (z : IsPrimitiveRoot ζ l) (a : ZMod l) : zeta j ζ a ^ l = 1 := by rw [zeta, ← map_pow, zmodPow_pow_eq_one z.pow_eq_one, map_one]
lemma galois_zeta (z : IsPrimitiveRoot ζ l) (h : T.Emb x j e) {g : G} (m : g ∈ x.D) (a : ZMod l) :
    gmSec j g (zeta j ζ a) = zeta j ζ (eb l g * a) := by rw [zeta, gm_j h m, galois_zmodPow_eq_modCyclotomic_mul g z.pow_eq_one]; rfl
def IsModLCocycle (D : Subgroup G) (f : G → ZMod l) : Prop := Coc D (eb l) f ∧ IsOpenSubgroupInvariant D f
def IsKummerCocycleOf (j : Qb →+* Ql l) (ζ : Qb) (e : x.K →+* Ql l) (f : G → ZMod l) (a : x.Kˣ) : Prop :=
  ∃ β : Ql l, β ^ l = e a ∧ ∀ g ∈ x.D, gmSec j g β = zeta j ζ (f g) * β
lemma ne_zero_of_pow_eq_unit {β : Ql l} {a : x.Kˣ} (h : β ^ l = e a) : β ≠ 0 := by
  rintro rfl; exact (map_ne_zero e).2 a.ne_zero (by rw [← h, zero_pow hl.out.ne_zero])
variable (z : IsPrimitiveRoot ζ l) (h : T.Emb x j e) {f f' : G → ZMod l} {a a' : x.Kˣ}
include z h
lemma exists_isKummerCocycleOf_of_cocycle (hf : IsModLCocycle x.D f) : ∃ a, IsKummerCocycleOf j ζ e f a := by
  obtain ⟨hf, N, fN, hN⟩ := hf
  have f1 : f 1 = 0 := by simpa [modCyclotomic_one] using hf 1 (one_mem _) 1 (one_mem _)
  obtain ⟨X, X0, hX⟩ := h90 (H := x.D) (c := fun g => zp ζ (f g)) fN (fun _ _ => zmodPow_ne_zero z.pow_eq_one _)
    (fun g hg g' hh => by rw [galois_zmodPow_eq_modCyclotomic_mul g z.pow_eq_one, ← zmodPow_add z.pow_eq_one, hf g hg g' hh]) fun g hg => by
      rw [← one_mul g, hN 1 (one_mem _) g hg, f1, zmodPow_zero]
  have H : ∀ g ∈ x.D, gmSec j g (j X) = zeta j ζ (f g) * j X := fun g hg => by rw [gm_j h hg, hX g hg, map_mul]; rfl
  obtain ⟨a, ha⟩ := gm_fix h (s := j X ^ l) fun g hg => by rw [map_pow, H g hg, mul_pow, zeta_pow₂ z, one_mul]
  exact ⟨Units.mk0 a (by rintro rfl; exact pow_ne_zero l ((map_ne_zero j).2 X0) (by rw [← ha, map_zero])), _, ha.symm, H⟩
def homAdd {D : Subgroup G} {η : G → ZMod l} (t : IsAdditiveCharacterModL D η) : D →* Multiplicative (ZMod l) :=
  MonoidHom.mk' (fun g => .ofAdd (η g)) fun a b => congrArg Multiplicative.ofAdd (t.1 _ a.2 _ b.2)
theorem core {η c : G → ZMod l} (t : IsAdditiveCharacterModL x.D η) (n : ∃ g ∈ x.D, η g ≠ 0) (k : IsKummerCocycleOf j ζ e f a) (lc : IsOpenSubgroupInvariant x.D c)
    (hc : ∀ g ∈ x.D, ∀ g' ∈ x.D, c (g * g') = c g + eb l g * c g' + eb l g * η g * f g') :
    ∃ b, (a / b) ^ l = 1 ∧ ∀ g : x.D, localArtinMap₂ x b = toAb g → η g = 0 := by
  obtain ⟨g₀, m₀, n⟩ := n
  have su : Function.Surjective (homAdd t) := fun u => ⟨⟨g₀, m₀⟩ ^ (u.toAdd / η g₀).val, by
    rw [map_pow]
    change (u.toAdd / η g₀).val • η g₀ = u.toAdd
    rw [nsmul_eq_mul, ZMod.natCast_zmod_val, div_mul_cancel₀ _ n]⟩
  obtain ⟨s, hs⟩ := su (.ofAdd 1)
  replace hs : η s = 1 := hs
  have η1 : η 1 = 0 := map_one (homAdd t)
  obtain ⟨N, fN, hN⟩ := t.2
  obtain ⟨y, xy, hy⟩ := exists_pt x (V := (homAdd t).ker.map x.D.subtype) (N := N) (Subgroup.map_subtype_le _)
    fun g hg => ⟨⟨g, hg.1⟩, show η g = 0 by rw [← one_mul g, hN 1 (one_mem _) g hg, η1], rfl⟩
  have hD : ∀ g : x.D, g ∈ (homAdd t).ker ↔ (g : G) ∈ y.D := fun g => by
    rw [hy]; exact ⟨fun m => ⟨g, m, rfl⟩, fun ⟨g', m, e⟩ => by rwa [← show g' = g from Subtype.ext e]⟩
  have le : y.D ≤ x.D := hy ▸ Subgroup.map_subtype_le _
  have η0 : ∀ g ∈ y.D, η g = 0 := fun g m => (hD ⟨g, le m⟩).2 m
  have η2 : ∀ g ∈ x.D, η g = 0 → g ∈ y.D := fun g m a => (hD ⟨g, m⟩).1 a
  have ηi : ∀ g ∈ x.D, η g⁻¹ = -η g := fun g m => map_inv (homAdd t) ⟨g, m⟩
  obtain ⟨e', h'⟩ := exists_emb (y := y) (xy.2 ▸ h.1)
  obtain ⟨M, fM, hM⟩ := lc
  obtain ⟨b, Y, hb, hY⟩ := exists_isKummerCocycleOf_of_cocycle z h' (f := c) ⟨fun g m g' m' => by rw [hc g (le m) g' (le m'), η0 g m]; ring,
    M, fM, fun g m g' m' => hM g (le m) g' ⟨le m'.1, m'.2⟩⟩
  obtain ⟨β, hβ, H⟩ := k
  have Y0 := ne_zero_of_pow_eq_unit hb
  have b0 := (map_ne_zero e').2 b.ne_zero
  obtain ⟨u, hu⟩ := gm_fix h' (s := gmSec j s (Y * β) / (Y * zeta j ζ (c s))) fun g m => by
    obtain ⟨d, m', e1⟩ : ∃ d ∈ y.D, g * s = s * d := ⟨(s : G)⁻¹ * g * s, η2 _ (mul_mem (mul_mem
      (inv_mem s.2) (le m)) s.2) (by
        rw [t.1 _ (mul_mem (inv_mem s.2) (le m)) _ s.2, t.1 _ (inv_mem s.2) _ (le m), ηi _ s.2, η0 g m]; ring), by group⟩
    have e2 := hc g (le m) s s.2
    rw [e1, hc s s.2 _ (le m'), η0 g m, hs] at e2
    have e3 := congrArg (zeta j ζ) (show eb l s * c d + eb l s * f d + c s = c g + eb l g * c s by linear_combination e2)
    rw [zeta_add₂ z, zeta_add₂ z, zeta_add₂ z] at e3
    have := zeta_ne_zero₂ (j := j) z
    rw [map_div₀, ← gm_mul h (le m) s.2, e1, gm_mul h s.2 (le m'), map_mul, hY _ m', H _ (le m'), map_mul (gmSec j g), hY g m,
      galois_zeta z h (le m), div_eq_div_iff (by simp [this, Y0]) (by simp [this, Y0])]
    simp only [map_mul, galois_zeta z h s.2]
    linear_combination (gmSec j s Y * gmSec j s β * Y) * e3
  have u1 : e' u ^ l * e' b = gmSec j s (e' b) * e a := by
    rw [hu, div_pow, mul_pow, zeta_pow₂ z, mul_one, hb, div_mul_cancel₀ _ b0, ← map_pow, mul_pow, hb, hβ, map_mul, gm_e h s.2]
  have u0 : u ≠ 0 := by
    rintro rfl
    simp [hl.out.ne_zero] at u1
  let q := QuotientGroup.quotientKerEquivOfSurjective _ su
  have := Fintype.ofEquiv _ q.symm.toEquiv
  have cd : Fintype.card (x.D ⧸ (homAdd t).ker) = l := by rw [Fintype.card_congr q.toEquiv]; simp
  obtain ⟨nm, hn⟩ := exists_localNorm_hom xy
  have N := norm_eq_prod_cosetRep h h' xy hD (γ := gmSec j) (fun g hg => gm_res h hg) u
  have p : ∏ r : x.D ⧸ (homAdd t).ker, gmSec j (ot r) (gmSec j s (e' b)) = ∏ r : x.D ⧸ (homAdd t).ker, gmSec j (ot r) (e' b) := by
    rw [← Equiv.prod_comp (Equiv.mulRight (s : x.D ⧸ (homAdd t).ker)) fun r => gmSec j (ot r) (e' b)]
    refine Finset.prod_congr rfl fun r _ => ?_
    obtain ⟨d, hd⟩ := QuotientGroup.mk_out_eq_mul (homAdd t).ker (r.out * s)
    rw [QuotientGroup.mk_mul, QuotientGroup.out_eq'] at hd
    rw [Equiv.coe_mulRight, ot, ot, hd, Subgroup.coe_mul, Subgroup.coe_mul, gm_mul h (mul_mem r.out.2 s.2) (d : x.D).2,
      gm_e h' ((hD _).1 d.2), gm_mul h r.out.2 s.2]
  refine ⟨nm (Units.mk0 u u0), ?_, fun g e1 => η0 _ ((((phi_spec ClassFieldsTheory.classFieldTheory_of_reciprocity.lr x).2 y ⟨xy, fun g m g' m' =>
    η2 _ (mul_mem (mul_mem (mul_mem m m') (inv_mem m)) (inv_mem m')) ?_⟩).1 _ g e1).2 ⟨_, hn _⟩)⟩
  · rw [div_pow, div_eq_one]
    refine Units.ext (e.injective ?_)
    have := Finset.prod_congr (s₁ := Finset.univ) rfl fun (r : x.D ⧸ (homAdd t).ker) _ => congrArg (gmSec j (ot r)) u1
    simp only [map_mul, map_pow, Finset.prod_mul_distrib, p, gm_e h (cosetRep_mem _), Finset.prod_const, Finset.card_univ, cd,
      Finset.prod_pow, ← N] at this
    rw [mul_comm] at this
    simp only [Units.val_pow_eq_pow_val, map_pow, hn, Units.val_mk0]
    exact (mul_left_cancel₀ (Finset.prod_ne_zero_iff.2 fun _ _ => (map_ne_zero _).2 b0) this).symm
  · rw [t.1 _ (mul_mem (mul_mem m m') (inv_mem m)) _ (inv_mem m'), t.1 _ (mul_mem m m') _ (inv_mem m), t.1 _ m _ m',
      ηi _ m, ηi _ m']; ring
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
