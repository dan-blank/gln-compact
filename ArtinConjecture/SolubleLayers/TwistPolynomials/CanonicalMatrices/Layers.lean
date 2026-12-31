import ArtinConjecture.SolubleLayers.TwistPolynomials.CanonicalMatrices.Defs
import ArtinConjecture.SolubleLayers.TwistPolynomials.Descent.Lemmas
import ArtinConjecture.SolubleLayers.TwistPolynomials.ArtinFormalism
import ArtinConjecture.SolubleLayers.TwistPolynomials.GroundField.ReducedPolynomials
import ArtinConjecture.SolubleLayers.TwistPolynomials.GroundField.TwistedPoints
import ArtinConjecture.SolubleLayers.TwistPolynomials.GroundField.DualNumbers
import ArtinConjecture.SolubleLayers.TwistPolynomials.SkewPairs
import ArtinConjecture.SolubleLayers.TwistPolynomials.GroundField.UnitMeasures

noncomputable section

namespace ArtinSoluble.G.Can
open R Charts PlaceDescent Setting

variable {p : ℕ} [Fact p.Prime] {D : Setting p} {C : Ctx D} {Q : Finset D.Probe} {χ χ₀ : C.UnitValuedFunctions} {v : Place p}

variable (D) in
@[ext] structure BundledLayer where
  U : LimitField p
  is : IsLayer D U

namespace BundledLayer
variable (L : BundledLayer D)

theorem le_K : L.U ≤ D.K := L.is.isFld.reached.le_K

theorem gal : IsGaloisExt D.K.toSubgroup L.U := ⟨L.le_K, fun g hg => L.is.conj_mem g (D.setting_le_conjugationFixedField hg)⟩

abbrev sub : Subgroup D.GK := (L.U : Subgroup (𝔾 p)).subgroupOf D.K

instance : L.sub.Normal := ⟨fun x hx g => L.gal.conj_mem g g.2 x hx⟩

def Gal : Type := D.GK ⧸ L.sub

instance : Group L.Gal := inferInstanceAs (Group (D.GK ⧸ L.sub))
instance : Finite L.Gal := inferInstanceAs (Finite (D.GK ⧸ L.sub))
instance : Fintype L.Gal := .ofFinite _
instance : DecidableEq L.Gal := Classical.decEq _

def toGal : D.GK →* L.Gal := QuotientGroup.mk' L.sub

theorem toGal_surjective : Function.Surjective L.toGal := QuotientGroup.mk_surjective

theorem toGal_eq_one {g : D.GK} : L.toGal g = 1 ↔ (g : 𝔾 p) ∈ L.U := QuotientGroup.eq_one_iff g

def lift (g : L.Gal) : D.GK := Function.surjInv L.toGal_surjective g

@[simp] theorem toGal_lift (g : L.Gal) : L.toGal (L.lift g) = g := Function.surjInv_eq _ _

def cGal : L.Gal →* L.Gal :=
  QuotientGroup.map L.sub L.sub D.cK.toMonoidHom fun x hx => L.is.conj_mem _ D.conjugation_mem_conjugationFixedField x hx

@[simp] theorem toGal_conj (g : D.GK) : L.toGal (D.cK g) = L.cGal (L.toGal g) := rfl

variable (Q) in
def pl (z : Q × L.Gal) : Place p := (L.lift z.2 : 𝔾 p) • z.1.1.w

theorem place_mem_primesUnderProbes (z) : L.pl Q z ∈ primesUnderProbes Q := ⟨_, z.1.2, smul_mem_prime (L.lift z.2).2 _⟩

variable (Q) in
structure Splits : Prop where
  distinct : ∀ q ∈ Q, ∀ q' ∈ Q, q'.w ∈ q.w.prime D.K → q = q'
  split : ∀ q ∈ Q, q.w.Split D.K L.U

variable (χ Q) in
abbrev poly : Bool → Finset (Q × L.Gal) → C.Ω := C.P L.U C.inc χ (L.pl Q)

variable (D) in
abbrev K : BundledLayer D := ⟨D.K, .inl rfl⟩

instance : Unique (K D).Gal := ⟨⟨1⟩, (K D).toGal_surjective.forall.2 fun g => (K D).toGal_eq_one.2 g.2⟩

variable {L} {B : BundledLayer D}

def res (h : L.U ≤ B.U) : L.Gal →* B.Gal := QuotientGroup.map L.sub B.sub (.id _) fun _ hx => h hx

@[simp] theorem res_toGal (h : L.U ≤ B.U) (g : D.GK) : res h (L.toGal g) = B.toGal g := rfl

theorem res_surjective (h : L.U ≤ B.U) : Function.Surjective (res h) := .of_comp (g := L.toGal) B.toGal_surjective

theorem card_ker (h : L.U ≤ B.U) : Nat.card (res h).ker = L.U.toSubgroup.relIndex B.U := by
  refine Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := B.Gal)) (Eq.trans (b := Nat.card L.Gal) ?_
    (Subgroup.relIndex_mul_relIndex L.U.toSubgroup B.U D.K h B.le_K).symm)
  rw [← (res h).ker.card_mul_index, Subgroup.index_ker, MonoidHom.range_eq_top.2 (res_surjective h), Subgroup.card_top]

variable (L) in
theorem finite_ge : {B : BundledLayer D | L.U ≤ B.U}.Finite := by
  have le (A B : {B : BundledLayer D // L.U ≤ B.U}) (e : (res A.2).ker ≤ (res B.2).ker) : A.1.U ≤ B.1.U := fun g hg =>
    B.1.toGal_eq_one.1 (@e (L.toGal ⟨g, A.1.le_K hg⟩) (A.1.toGal_eq_one.2 hg))
  exact Finite.of_injective (fun B : {B : BundledLayer D // L.U ≤ B.U} => (res B.2).ker) fun A B e =>
    Subtype.ext (BundledLayer.ext (le_antisymm (le _ _ e.le) (le _ _ e.ge)))

namespace Splits
variable (h : L.Splits Q)
include h

theorem mono (le : L.U ≤ B.U) : B.Splits Q := ⟨h.distinct, fun q hq _ hg => le (h.split q hq hg)⟩

theorem split' (hv : v ∈ primesUnderProbes Q) : v.Split D.K L.U := let ⟨q, hq, k⟩ := hv; split_prime L.gal k (h.split q hq)

theorem I_le (hv : v ∈ primesUnderProbes Q) : v.I ≤ L.U := let ⟨q, hq, k⟩ := hv
  I_le_prime L.gal k (I_le_of_split (h.split q hq) fun g hg => D.K_fixed g (q.isDeep.moving.toAbsoluteGalois_eq_one_of_mem_inertia hg))

theorem mem_prime (x : D.GK) (q : Q) (z) : (x : 𝔾 p) • q.1.w ∈ (L.pl Q z).prime L.U ↔ z = (q, L.toGal x) := by
  constructor
  · obtain ⟨q', y⟩ := z
    rintro ⟨l, hl, e⟩
    have k : ((x⁻¹ * (⟨l, L.le_K hl⟩ * L.lift y) : D.GK) : 𝔾 p) • q'.1.w = q.1.w := by
      simpa [mul_smul, inv_smul_eq_iff, pl] using e
    obtain rfl : q' = q := Subtype.ext (h.distinct _ q'.2 _ q.2 ⟨_, Subtype.prop _, k⟩)
    have := L.toGal_eq_one.2 (h.split _ q'.2 ⟨k, Subtype.prop _⟩)
    rw [map_mul, map_mul, (L.toGal_eq_one (g := ⟨l, _⟩)).2 hl] at this
    simpa [inv_mul_eq_one, eq_comm (a := y)] using this
  · rintro rfl
    exact ⟨_, (L.toGal_eq_one (g := x * (L.lift (L.toGal x))⁻¹)).1 (by simp), by simp [pl, mul_smul]⟩

theorem smul_mem (x : D.GK) (a z) : (x : 𝔾 p) • L.pl Q a ∈ (L.pl Q z).prime L.U ↔ z = (a.1, L.toGal x * a.2) := by
  simpa [mul_smul, pl] using h.mem_prime (x * L.lift a.2) a.1 z

theorem lines : Lines D L.U (L.pl Q) (Prod.map id L.cGal) where
  line z := line_prime le_rfl (smul_mem_prime (L.lift z.2).2 _) (probe_line_and_inert z.1.1 .K).1
  unram z := h.I_le (L.place_mem_primesUnderProbes z)
  distinct a b k := by simpa using (h.mem_prime _ _ _).1 k
  conj := fun ⟨q, y⟩ => by
    refine mem_prime_trans ?_ ((h.mem_prime (D.cK (L.lift y)) q _).2 (by simp))
    have := psmul (L.gal.conj_mem _ (D.cK (L.lift y)).2) (probe_line_and_inert q.1 L.is.isFld.reached).2
    have e : (D.cK (L.lift y) : 𝔾 p) = D.c * L.lift y * D.c⁻¹ := rfl
    simpa only [e, mul_smul, inv_smul_smul, pl] using this

theorem linesK : Lines D D.K (fun q : Q => q.1.w) id :=
  ⟨fun q => (probe_line_and_inert q.1 .K).1, fun q _ hg => L.le_K (h.I_le ⟨_, q.2, Place.mem_prime_self _ _⟩ hg),
    fun a b k => Subtype.ext (h.distinct _ a.2 _ b.2 k), fun q => (probe_line_and_inert q.1 .K).2⟩

theorem exists_mem_prime_of_mem_primesUnderProbes (hv : v ∈ primesUnderProbes Q) : ∃ z, v ∈ (L.pl Q z).prime L.U := by
  obtain ⟨q, hq, x, hx, rfl⟩ := hv
  exact ⟨_, (h.mem_prime ⟨x, hx⟩ ⟨q, hq⟩ _).2 rfl⟩

theorem above (le : L.U ≤ B.U) : Over B.U L.U (B.pl Q) (L.pl Q) (Prod.map id (res le)) where
  lower := (h.mono le).lines.distinct
  upper := h.lines.distinct
  mem := fun ⟨q, y⟩ => ((h.mono le).mem_prime _ _ _).2 (by rw [← res_toGal le, toGal_lift]; rfl)
  surj z _ hv := h.exists_mem_prime_of_mem_primesUnderProbes ⟨_, z.1.2, mem_prime_trans (mem_prime_of_le B.le_K hv) (smul_mem_prime (B.lift z.2).2 _)⟩

end Splits

variable {ι : Type} [Fintype ι] [DecidableEq ι] {w : ι → Place p} {c : ι → ι} {M : BundledLayer D}

variable (M χ) in
structure Up : Prop where
  nice : C.Nice D.K χ fun q : D.Probe => q.w
  om : C.Reg D.K (χ * C.om)
  moves : ∀ v : Place p, ¬ v.Unram D.K M.U → C.Moves D.K χ v

end BundledLayer
end ArtinSoluble.G.Can
